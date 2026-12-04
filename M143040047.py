# $LAN=PYTHON$
# -*- coding: utf-8 -*-
# Copyright © 吳少棠 (Wu Shao-Tang), M143040047
# Python 3.13.5 x64 / Windows 11 / PyInstaller 6.16.0；原始碼支援 Python 3.9+。
"""Shamos–Hoey Voronoi 分治演示。僅使用 Python 標準函式庫。"""

from __future__ import annotations

import math
import queue
import threading
import time
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path
from typing import Optional
import tkinter as tk
from tkinter import filedialog, messagebox, ttk


SIZE = 600
EDGE_TOL = 1e-8
Point = tuple[float, float]
Site = tuple[int, int]
SitePair = tuple[Site, Site]
# 缺少下界／上界時分別代表負無窮／正無窮。
Interval = tuple[Optional[Fraction], Optional[Fraction]]


@dataclass(frozen=True)
class Edge:
    sites: tuple[Point, Point]
    start: Point
    end: Point


@dataclass(frozen=True)
class Layer:
    sites: tuple[Point, ...]
    hull: tuple[Point, ...]
    edges: tuple[Edge, ...] = ()


@dataclass(frozen=True)
class Frame:
    phase: str
    detail: str
    depth: int
    left: Layer
    right: Layer | None = None
    merged_hull: tuple[Point, ...] = ()
    seam: tuple[Edge, ...] = ()
    tangents: tuple[tuple[Point, Point], ...] = ()


@dataclass(frozen=True)
class Diagram:
    layer: Layer
    frames: tuple[Frame, ...]
    child_hulls: tuple[tuple[Point, ...], ...] = ()


def orientation(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def hull_chain(points, *, keep_collinear=False):
    chain = []
    for point in points:
        while len(chain) >= 2:
            turn = orientation(chain[-2], chain[-1], point)
            if turn > 0 or (turn == 0 and keep_collinear):
                break
            chain.pop()
        chain.append(point)
    return chain


def hull_of_sorted(sites):
    if len(sites) <= 2:
        return tuple(sites)
    return tuple(hull_chain(sites)[:-1] + hull_chain(reversed(sites))[:-1])


def convex_hull(sites):
    """單調鏈凸包，整組共線時保留兩個端點。"""
    return hull_of_sorted(sorted(set(sites)))


def exact_sites(sites):
    """以共同的二進位分母轉成整數，保留原輸入所表示的精確座標。"""
    ratios = [(x.as_integer_ratio(), y.as_integer_ratio()) for x, y in sites]
    scale = max(den for pair in ratios for _, den in pair)
    scaled = tuple((x * (scale // dx), y * (scale // dy)) for (x, dx), (y, dy) in ratios)
    return scaled, scale


@dataclass(frozen=True)
class Bisector:
    origin: Site
    direction: Site

    @classmethod
    def between(cls, pair):
        (ax, ay), (bx, by) = pair
        # 線上座標是 (origin + t * direction) / 2。
        return cls((ax + bx, ay + by), (ay - by, bx - ax))

    def constraint(self, site, other):
        """離 site 至少和離 other 一樣近，寫成 offset + slope * t <= 0。"""
        dx, dy = other[0] - site[0], other[1] - site[1]
        x, y = self.origin
        vx, vy = self.direction
        return dx * (x - site[0] - other[0]) + dy * (y - site[1] - other[1]), dx * vx + dy * vy

    def project(self, t, scale):
        den = 2 * scale * t.denominator
        return tuple(
            (x * t.denominator + v * t.numerator) / den
            for x, v in zip(self.origin, self.direction)
        )


def restrict_edge(line, interval, owner, neighbors):
    """求共享邊仍位於 owner Voronoi 區域內的參數範圍。"""
    lower, upper = interval
    for other in neighbors:
        offset, slope = line.constraint(owner, other)
        if slope > 0:
            # 先比整數，只有縮小範圍時才建立並約分 Fraction。
            if upper is None or -offset * upper.denominator < slope * upper.numerator:
                upper = Fraction(-offset, slope)
        elif slope < 0:
            if lower is None or -offset * lower.denominator < slope * lower.numerator:
                lower = Fraction(-offset, slope)
        elif offset > 0:
            return None
        if lower is not None and upper is not None and lower >= upper:
            return None
    return lower, upper


@dataclass
class Subdiagram:
    edges: dict[SitePair, Interval]
    neighbors: dict[Site, list[Site]]

    @classmethod
    def build(cls, sites, edges):
        neighbors = {site: [] for site in sites}
        for a, b in edges:
            neighbors[a].append(b)
            neighbors[b].append(a)
        return cls(edges, neighbors)


def base_diagram(sites):
    edges = {}
    for a, b in combinations(sites, 2):
        pair = a, b
        interval = restrict_edge(Bisector.between(pair), (None, None), a, sites)
        if interval is not None:
            edges[pair] = interval
    return Subdiagram.build(sites, edges)


def bridge(chain, split):
    """從依 X、Y 遞增的凸包鏈找唯一一條跨越分割位置的相鄰邊。"""
    return next((a, b) for a, b in zip(chain, chain[1:]) if a <= split < b)


def common_tangents(sites, split):
    # 保留凸包邊上的共線站點，切點必須是分界兩側相鄰的站點。
    lower = hull_chain(sites, keep_collinear=True)
    upper = hull_chain(reversed(sites), keep_collinear=True)[::-1]
    return bridge(lower, split), bridge(upper, split)


def incident_sites(graph, site, line, t):
    """沿子圖的相鄰區域收集事件點上的等距站點，處理多點共圓。"""
    tied = {site}
    stack = [site]
    seen = {site}
    while stack:
        for other in graph.neighbors[stack.pop()]:
            if other in seen:
                continue
            seen.add(other)
            offset, slope = line.constraint(site, other)
            if offset * t.denominator + slope * t.numerator == 0:
                tied.add(other)
                stack.append(other)
    return tied


def trace_merge_chain(left, right, start, finish, split):
    """沿 Shamos–Hoey 分界折線走訪兩個子圖，保留無界射線直到繪圖。"""
    chain = {}
    pair = start
    while pair not in chain:
        a, b = pair
        line = Bisector.between(pair)
        interval = restrict_edge(line, (None, None), a, left.neighbors[a])
        if interval is not None:
            interval = restrict_edge(line, interval, b, right.neighbors[b])
        if interval is None:
            raise ValueError("Shamos–Hoey 合併線與目前的左右區域沒有共用邊。")
        chain[pair] = interval
        _, upper = interval
        if upper is None:
            if pair != finish:
                raise ValueError("Shamos–Hoey 合併線未到達另一條共同切線。")
            return chain

        # 在碰撞點沿 +t 離開時，下一組站點是這批等距站點的上凸包橋。
        # 一般碰撞只換一側，共圓時可同時換兩側。
        contacts = incident_sites(left, a, line, upper) | incident_sites(right, b, line, upper)
        outgoing = hull_chain(sorted(contacts, reverse=True), keep_collinear=True)
        pair = bridge(outgoing[::-1], split)
    raise ValueError("Shamos–Hoey 合併線重複走訪同一對站點。")


def trim_subdiagram(subdiagram, across):
    edges = {}
    for pair, interval in subdiagram.edges.items():
        # 同一條舊邊可由兩個相鄰區域裁切。只需其中一個區域上由
        # 合併線導入的新邊限制，因為這些就是對側新增且非冗餘的限制。
        a, b = pair
        a_neighbors, b_neighbors = across.get(a, ()), across.get(b, ())
        if len(a_neighbors) <= len(b_neighbors):
            owner, neighbors = a, a_neighbors
        else:
            owner, neighbors = b, b_neighbors
        if neighbors:
            interval = restrict_edge(Bisector.between(pair), interval, owner, neighbors)
        if interval is not None:
            edges[pair] = interval
    return edges


def visible_edges(edges, scale):
    """將無界的幾何結果裁至作業畫布，再轉成顯示座標。"""
    visible = []
    upper_limit = 2 * SIZE * scale
    for pair, (lo, hi) in edges.items():
        line = Bisector.between(pair)
        for x, v in zip(line.origin, line.direction):
            if v == 0:
                if 0 <= x <= upper_limit:
                    continue
                break
            low, high = Fraction(-x, v), Fraction(upper_limit - x, v)
            if v < 0:
                low, high = high, low
            lo = low if lo is None else max(lo, low)
            hi = high if hi is None else min(hi, high)
            if lo >= hi:
                break
        else:
            start, end = line.project(lo, scale), line.project(hi, scale)
            if math.dist(start, end) > EDGE_TOL:
                visible.append(Edge(tuple(screen_site(p, scale) for p in pair), *sorted((start, end))))
    return tuple(visible)


def screen_site(site, scale):
    return site[0] / scale, site[1] / scale


def input_layer(sites, scale):
    hull = hull_of_sorted(sites)
    return Layer(tuple(screen_site(p, scale) for p in sites), tuple(screen_site(p, scale) for p in hull))


def with_edges(layer, edges, scale):
    return Layer(layer.sites, layer.hull, visible_edges(edges, scale))


@cache
def step_count(site_count):
    if site_count <= 3:
        return int(site_count > 0)
    mid = site_count // 2
    # 每個非葉節點有分割、合併前、合併分界、裁切完成四幀。
    return 4 + step_count(mid) + step_count(site_count - mid)


def solve_node(sites, scale, frames, depth):
    if len(sites) <= 3:
        diagram = base_diagram(sites)
        if frames is not None and sites:
            detail = {
                1: "只有一個站點，畫布內沒有分界。",
                2: "兩個站點的中垂線，把平面分成兩個區域。",
                3: "保留三個站點間有效的中垂線。共線時留下相鄰站點的分界。",
            }[len(sites)]
            frames.append(Frame("基本情況", detail, depth, with_edges(input_layer(sites, scale), diagram.edges, scale)))
            if depth:
                yield
        return diagram

    mid = len(sites) // 2
    left_sites, right_sites = sites[:mid], sites[mid:]
    split = left_sites[-1]
    if frames is not None:
        left_input, right_input = input_layer(left_sites, scale), input_layer(right_sites, scale)
        hull = tuple(screen_site(p, scale) for p in hull_of_sorted(sites))
        frames.append(Frame(
            "分割", "以 X 座標排序後從中間分成左右兩組。X 相同時依 Y 座標排序。",
            depth, left_input, right_input, hull,
        ))
        yield
    left = yield from solve_node(left_sites, scale, frames, depth + 1)
    right = yield from solve_node(right_sites, scale, frames, depth + 1)
    start, finish = common_tangents(sites, split)
    if frames is not None:
        left_before = with_edges(left_input, left.edges, scale)
        right_before = with_edges(right_input, right.edges, scale)
        bridges = tuple(
            tuple(screen_site(p, scale) for p in pair) for pair in dict.fromkeys((start, finish))
        )
        detail = (
            "這組站點共線。跨組相鄰站點的中垂線就是整條合併分界。"
            if start == finish else
            "金色虛線連接兩組凸包的切點。分界從第一條切線的中垂線進入，從另一條離開。"
        )
        frames.append(Frame(
            "合併前", detail, depth, left_before, right_before, hull, tangents=bridges,
        ))
        # 兩張子圖已完成。保留遞迴堆疊，等下一次 Step by step 或 Run 才合併。
        yield

    chain = trace_merge_chain(left, right, start, finish, split)
    if frames is not None:
        seam = visible_edges(chain, scale)
        frames.append(Frame(
            "合併分界", "沿中垂線走到下一條子圖邊，換成相鄰站點後繼續。紅線是走訪得到的分界。",
            depth, left_before, right_before, hull, seam,
        ))
        yield

    across = Subdiagram.build(sites, chain).neighbors
    left_trimmed = trim_subdiagram(left, across)
    right_trimmed = trim_subdiagram(right, across)
    if frames is not None:
        frames.append(Frame(
            "裁切完成", "沿合併分界裁去子圖跨進對側區域的邊，留下這一層的 Voronoi 圖。",
            depth, with_edges(left_input, left_trimmed, scale), with_edges(right_input, right_trimmed, scale), hull, seam,
        ))
        if depth:
            yield
    return Subdiagram.build(sites, left_trimmed | right_trimmed | chain)


class Calculation:
    """同一個分治程序可以逐幀暫停，或接續執行到結束。"""

    def __init__(self, points, record_steps):
        # 重複座標共用一個區域，GUI 仍保留原始資料供檢視及匯出。
        sites = tuple(sorted(set(points)))
        self.sites, self.scale = exact_sites(sites) if sites else ((), 1)
        self.frames = [] if record_steps else None
        self.work = solve_node(self.sites, self.scale, self.frames, 0)

    def advance(self, pause_at_frame):
        while True:
            try:
                next(self.work)
            except StopIteration as complete:
                sites, scale = self.sites, self.scale
                mid = len(sites) // 2
                child_hulls = ()
                if len(sites) > 3:
                    child_hulls = tuple(
                        tuple(screen_site(p, scale) for p in hull_of_sorted(half))
                        for half in (sites[:mid], sites[mid:])
                    )
                layer = with_edges(input_layer(sites, scale), complete.value.edges, scale)
                return Diagram(layer, tuple(self.frames or ()), child_hulls)
            if pause_at_frame:
                return None


def solve_voronoi(points, record_steps=False):
    return Calculation(points, record_steps).advance(pause_at_frame=False)


def voronoi_vertices(edges):
    """在顯示精度內找出畫布內至少三條邊交會的位置。"""
    counts = {}
    for edge in edges:
        for x, y in edge.start, edge.end:
            p = round(x, 7), round(y, 7)
            if 0 < p[0] < SIZE and 0 < p[1] < SIZE:
                counts[p] = counts.get(p, 0) + 1
    return tuple(p for p, count in counts.items() if count >= 3)


def records(text):
    for line_number, line in enumerate(text.splitlines(), 1):
        fields = line.partition("#")[0].split()
        if fields:
            yield line_number, fields


def coordinates(fields, count, line):
    if len(fields) != count:
        raise ValueError(f"第 {line} 行需要 {count} 個座標數值。")
    try:
        values = tuple(float(value) for value in fields)
    except ValueError:
        raise ValueError(f"第 {line} 行有無法辨識的座標。") from None
    if not all(math.isfinite(value) for value in values):
        raise ValueError(f"第 {line} 行的座標必須是有限數值。")
    return values


def parse_point_file(text):
    groups = []
    stopped = False
    lines = iter(records(text))
    for line, fields in lines:
        try:
            count, = fields
            count = int(count)
            if count < 0:
                raise ValueError
        except ValueError:
            raise ValueError(f"第 {line} 行應為非負整數點數。") from None
        if count == 0:
            stopped = True
            break
        group = []
        for _ in range(count):
            row = next(lines, None)
            if row is None:
                raise ValueError(f"第 {line} 行宣告 {count} 個點，實際只讀到 {len(group)} 個。")
            point_line, values = row
            group.append(coordinates(values, 2, point_line))
        groups.append(group)
    if not groups and not stopped:
        raise ValueError("檔案裡沒有可讀取的點集。")
    return groups, stopped


def parse_groups(text):
    return parse_point_file(text)[0]


def parse_result(text):
    points, edges = [], []
    for line, (kind, *fields) in records(text):
        if kind == "P":
            points.append(coordinates(fields, 2, line))
        elif kind == "E":
            x1, y1, x2, y2 = coordinates(fields, 4, line)
            if (x1, y1) != (x2, y2):
                edges.append(Edge((), *sorted(((x1, y1), (x2, y2)))))
        else:
            raise ValueError(f"第 {line} 行應以 P（點）或 E（線段）開頭。")
    if not points and not edges:
        raise ValueError("檔案裡沒有 P／E 資料。")
    return points, tuple(edges)


def result_text(points, edges):
    """維持作業指定的 P／E 整數格式與字典序。"""
    output = [f"P {x} {y}" for x, y in sorted((round(x), round(y)) for x, y in points)]
    segments = set()
    for edge in edges:
        clipped = clip_segment(edge.start, edge.end)
        if clipped is None:
            continue
        start, end = sorted((round(x), round(y)) for x, y in clipped)
        if start != end:
            segments.add((*start, *end))
    output.extend(f"E {x1} {y1} {x2} {y2}" for x1, y1, x2, y2 in sorted(segments))
    return "\n".join(output) + "\n"


def clip_segment(start, end):
    """把匯入的線段或凸包裁到 0–600 畫布內。"""
    x, y = start
    dx, dy = end[0] - x, end[1] - y
    lo, hi = 0., 1.
    for origin, direction in ((x, dx), (y, dy)):
        if direction == 0:
            if not 0 <= origin <= SIZE:
                return None
            continue
        lower, upper = sorted((-origin / direction, (SIZE - origin) / direction))
        lo, hi = max(lo, lower), min(hi, upper)
        if lo > hi:
            return None
    return (x + lo * dx, y + lo * dy), (x + hi * dx, y + hi * dy)


# Tkinter 視窗只負責資料、顯示及操作。計算執行緒不接觸 Tk 元件。
BG = "#172320"
PANEL = "#202e2a"
RULE = "#3a4942"
WHITE = "#f2f4eb"
MUTED = "#b4c2b7"
ACCENT = "#d6ed9d"
PAPER = "#fbfaf4"
GRID = "#e8ebe0"
INK = "#26382f"
SOLO = "#24594d"
LEFT = "#19736a"
RIGHT = "#8d571a"
SEAM = "#b83d31"
TANGENT = "#916200"
HULL = "#53598e"
MERGED_HULL = "#894778"
BODY = "Microsoft JhengHei UI"
MONO = "Consolas"
TEXT_FILES = [("文字檔案", "*.txt"), ("所有檔案", "*.*")]
POINT_FILES = [("測試輸入", ("*.in", "*.txt")), ("所有檔案", "*.*")]
END_OF_POINTS = "讀入點數為零，檔案測試停止"


class VoronoiGUI:
    def __init__(self, root):
        self.root = root
        root.title("Voronoi｜Shamos–Hoey 幾何工作台")
        root.configure(bg=BG)
        root.geometry("1110x905")

        self.points = []
        self.groups = []
        self.group_index = -1
        self.has_terminator = False
        self.reached_terminator = False
        self.source = "手動取點"
        self.diagram = None
        self.calculation = None
        self.frames = ()
        self.coordinate_snapshot = ()
        self.mode = "edit"
        self.frame_index = 0
        self.pending = False
        self.result_queue = queue.SimpleQueue()
        self.redraw_job = None
        self.compute_poll = None
        self.timeline_position = tk.DoubleVar(value=1)
        self.plot = (0., 0., 1.)
        self.show_hull = tk.BooleanVar(value=False)
        self.show_merged_hull = tk.BooleanVar(value=False)
        self.show_vertices = tk.BooleanVar(value=False)

        self.configure_styles()
        self.build_layout()
        self.bind_keys()
        self.root.bind("<Destroy>", self.cancel_callbacks, add="+")
        self.refresh()

    def configure_styles(self):
        style = ttk.Style(self.root)
        style.theme_use("clam")
        style.configure("Workbench.TButton", background=PANEL, foreground=WHITE, bordercolor=RULE,
                        lightcolor=PANEL, darkcolor=PANEL, focuscolor=ACCENT, focusthickness=1,
                        padding=(10, 6), font=(BODY, 10))
        style.map("Workbench.TButton",
                  background=[("pressed", "#40564a"), ("active", "#30443a")],
                  foreground=[("disabled", "#829087")])
        style.configure("Run.Workbench.TButton", background=ACCENT, foreground=BG,
                        bordercolor=ACCENT, lightcolor=ACCENT, darkcolor=ACCENT,
                        focuscolor=BG, font=(BODY, 10, "bold"))
        style.map("Run.Workbench.TButton",
                  background=[("disabled", "#344238"), ("pressed", "#b3cf78"), ("active", "#e5f5bb")],
                  foreground=[("disabled", "#a5b1a0")])
        style.configure("Workbench.TCheckbutton", background=PANEL, foreground=WHITE,
                        focuscolor=ACCENT, padding=(1, 3), font=(BODY, 10),
                        indicatorbackground=BG, indicatorforeground=ACCENT)
        style.map("Workbench.TCheckbutton", background=[("active", "#2a3b33")],
                  foreground=[("disabled", "#87958b")],
                  indicatorbackground=[("selected", ACCENT)])
        style.configure("Workbench.Horizontal.TScale", background=ACCENT, troughcolor=RULE,
                        bordercolor=RULE, lightcolor=ACCENT, darkcolor=ACCENT, sliderlength=15)

    def label(self, parent, text="", *, bg=PANEL, fg=WHITE, face=BODY, size=10, bold=False, **kw):
        return tk.Label(parent, text=text, background=bg, foreground=fg,
                        font=(face, size, "bold" if bold else "normal"), **kw)

    def button(self, parent, text, command, primary=False, width=None):
        return ttk.Button(parent, text=text, command=command, width=width,
                          style="Run.Workbench.TButton" if primary else "Workbench.TButton")

    def section(self, parent, title):
        panel = tk.Frame(parent, bg=PANEL)
        panel.pack(fill=tk.X)
        self.label(panel, title, bold=True, anchor="w").pack(fill=tk.X, pady=(0, 6))
        return panel

    def rule(self, parent):
        tk.Frame(parent, bg=RULE, height=1).pack(fill=tk.X, pady=9)

    def build_layout(self):
        header = tk.Frame(self.root, bg=BG)
        header.pack(fill=tk.X, padx=22, pady=(13, 11))
        self.label(header, "VORONOI", bg=BG, fg=ACCENT, size=23, face="Bahnschrift", bold=True).pack(side=tk.LEFT)
        self.label(header, "幾何工作台", bg=BG, size=16, bold=True).pack(side=tk.LEFT, padx=14)
        self.source_label = self.label(header, bg=BG, fg=MUTED, size=10, anchor="e")
        self.source_label.pack(side=tk.RIGHT)

        work = tk.Frame(self.root, bg=BG)
        work.pack(fill=tk.BOTH, expand=True, padx=22)
        work.grid_columnconfigure(0, weight=1)
        work.grid_rowconfigure(0, weight=1)

        stage = tk.Frame(work, bg=PAPER, highlightthickness=1, highlightbackground=RULE)
        stage.grid(row=0, column=0, sticky="nsew", padx=(0, 15))
        top = tk.Frame(stage, bg="#eef0e6")
        top.pack(fill=tk.X)
        self.label(top, "座標畫布", bg="#eef0e6", fg=INK, bold=True).pack(side=tk.LEFT, padx=14, pady=8)
        self.mode_label = self.label(top, bg="#eef0e6", fg=SOLO, size=10, bold=True)
        self.mode_label.pack(side=tk.LEFT)
        self.coord_label = self.label(top, "x   —    y   —", bg="#eef0e6", fg=INK, face=MONO)
        self.coord_label.pack(side=tk.RIGHT, padx=14)

        viewport = tk.Frame(stage, bg=PAPER)
        viewport.pack(fill=tk.BOTH, expand=True)
        viewport.grid_columnconfigure(0, weight=1)
        viewport.grid_rowconfigure(0, weight=1)
        self.canvas = tk.Canvas(viewport, bg=PAPER, highlightthickness=0, cursor="crosshair", width=480, height=420)
        self.canvas.grid(row=0, column=0, sticky="nsew")
        vertical = ttk.Scrollbar(viewport, command=self.canvas.yview)
        vertical.grid(row=0, column=1, sticky="ns")
        horizontal = ttk.Scrollbar(viewport, orient=tk.HORIZONTAL, command=self.canvas.xview)
        horizontal.grid(row=1, column=0, sticky="ew")
        self.canvas.configure(xscrollcommand=horizontal.set, yscrollcommand=vertical.set)
        self.canvas.bind("<Configure>", self.schedule_redraw)
        self.canvas.bind("<Button-1>", self.add_point)
        self.canvas.bind("<Motion>", self.update_cursor)
        self.canvas.bind("<Leave>", lambda _: self.coord_label.configure(text="x   —    y   —"))

        self.legend = tk.Frame(stage, bg="#eef0e6")
        self.legend.pack(fill=tk.X)

        playback = tk.Frame(work, bg=PANEL, padx=12, pady=7)
        playback.grid(row=1, column=0, sticky="ew", padx=(0, 15), pady=(9, 0))
        self.back_step_button = self.button(playback, "上一步", lambda: self.move_frame(-1))
        self.back_step_button.pack(side=tk.LEFT)
        self.next_step_button = self.button(playback, "下一步", lambda: self.move_frame(1))
        self.next_step_button.pack(side=tk.LEFT, padx=(5, 9))
        self.frame_count = self.label(playback, "— / —", face=MONO, fg=MUTED, width=11)
        self.frame_count.pack(side=tk.RIGHT)
        self.timeline = ttk.Scale(playback, from_=1, to=2,
                                  variable=self.timeline_position, command=self.seek_frame,
                                  style="Workbench.Horizontal.TScale")
        self.timeline.pack(side=tk.LEFT, fill=tk.X, expand=True)

        side = tk.Frame(work, bg=PANEL, padx=15, pady=12, width=281,
                        highlightthickness=1, highlightbackground=RULE)
        side.grid(row=0, column=1, rowspan=2, sticky="ns")

        data = self.section(side, "資料")
        self.load_button = self.button(data, "載入點集", self.load_points)
        self.load_button.pack(fill=tk.X)
        group = tk.Frame(data, bg=PANEL)
        group.pack(fill=tk.X, pady=(5, 0))
        self.prev_group_button = self.button(group, "‹ 上一組", lambda: self.change_group(-1))
        self.prev_group_button.pack(side=tk.LEFT)
        self.next_group_button = self.button(group, "下一組 ›", lambda: self.change_group(1))
        self.next_group_button.pack(side=tk.RIGHT)
        self.group_label = self.label(group, "—", fg=MUTED, face=MONO, width=7)
        self.group_label.pack(expand=True)

        self.rule(side)
        compute = self.section(side, "計算")
        self.run_button = self.button(compute, "Run", lambda: self.start_compute(False), primary=True)
        self.run_button.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 5))
        self.step_button = self.button(compute, "Step by step", lambda: self.start_compute(True))
        self.step_button.pack(side=tk.LEFT, fill=tk.X, expand=True)

        self.phase_label = self.label(side, "準備點集", fg=ACCENT, bold=True, anchor="w")
        self.phase_label.pack(fill=tk.X, pady=(8, 1))
        self.detail_label = self.label(side, fg=MUTED, wraplength=242, justify=tk.LEFT, anchor="nw", height=3)
        self.detail_label.pack(fill=tk.X)

        self.rule(side)
        view = self.section(side, "圖層")
        for text, variable in (("凸包", self.show_hull), ("合併凸包", self.show_merged_hull), ("Voronoi 頂點", self.show_vertices)):
            toggle = ttk.Checkbutton(view, text=text, variable=variable,
                                     command=self.refresh, style="Workbench.TCheckbutton")
            toggle.pack(side=tk.LEFT, padx=(0, 5))

        self.rule(side)
        actions = self.section(side, "檔案與畫布")
        files = tk.Frame(actions, bg=PANEL)
        files.pack(fill=tk.X)
        self.import_button = self.button(files, "匯入結果", self.load_result)
        self.import_button.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 5))
        self.export_button = self.button(files, "匯出結果", self.export_result)
        self.export_button.pack(side=tk.LEFT, fill=tk.X, expand=True)
        tools = tk.Frame(actions, bg=PANEL)
        tools.pack(fill=tk.X, pady=(5, 0))
        self.coords_button = self.button(tools, "查看座標", self.show_coordinates)
        self.coords_button.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 5))
        self.clear_button = self.button(tools, "清空畫布", self.clear_points)
        self.clear_button.pack(side=tk.LEFT, fill=tk.X, expand=True)

        self.rule(side)
        coordinates = tk.Frame(side, bg=PANEL)
        coordinates.pack(fill=tk.BOTH, expand=True)
        self.label(coordinates, "輸入座標", bold=True, anchor="w").pack(fill=tk.X, pady=(0, 4))
        position_scroll = ttk.Scrollbar(coordinates)
        position_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.position_list = tk.Listbox(coordinates, height=3, bg=BG, fg=WHITE,
                                       font=(MONO, 9), relief=tk.FLAT, highlightthickness=0,
                                       yscrollcommand=position_scroll.set, exportselection=False)
        self.position_list.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        position_scroll.configure(command=self.position_list.yview)

        footer = tk.Frame(self.root, bg=BG)
        footer.pack(fill=tk.X, padx=22, pady=(8, 10))
        self.metrics = self.label(footer, bg=BG, fg=ACCENT, anchor="w")
        self.metrics.pack(side=tk.LEFT)
        self.label(footer, "V Run   S Step by step   ← 上一步   → 下一步   Esc 返回點集",
                   bg=BG, fg=MUTED, anchor="e", size=9).pack(side=tk.RIGHT)

        # 依目前字體與 DPI 量出按鈕所需寬度，避免高縮放時控制項被截斷。
        self.root.update_idletasks()
        side_width = max(281, side.winfo_reqwidth())
        min_width = side_width + playback.winfo_reqwidth() + 59
        min_height = side.winfo_reqheight() + header.winfo_reqheight() + footer.winfo_reqheight() + 42
        side.pack_propagate(False)
        side.configure(width=side_width)
        self.detail_label.configure(wraplength=side_width - 32)
        self.root.minsize(max(790, min_width), max(675, min_height))

    def bind_keys(self):
        self.root.bind("<Key>", self.on_key)

    def on_key(self, event):
        actions = {
            "v": lambda: self.start_compute(False),
            "s": lambda: self.start_compute(True),
            "left": lambda: self.move_frame(-1),
            "right": lambda: self.move_frame(1),
            "home": lambda: self.set_frame(0),
            "end": lambda: self.set_frame(len(self.frames) - 1),
            "escape": self.exit_steps,
            "e": self.export_result,
            "i": self.load_result,
            "c": self.clear_points,
        }
        action = actions.get(event.keysym.lower())
        if action:
            action()
            return "break"

    def replace_points(self, points, source):
        self.points = list(points)
        self.source = source
        self.diagram = None
        self.calculation = None
        self.frames = ()
        self.mode = "edit"
        self.frame_index = 0
        self.reached_terminator = not self.points and self.has_terminator
        self.canvas.xview_moveto(0)
        self.canvas.yview_moveto(0)
        self.refresh()

    def load_points(self):
        if self.pending:
            return
        path = filedialog.askopenfilename(parent=self.root, title="載入點集", filetypes=POINT_FILES)
        if not path:
            return
        try:
            groups, stopped = parse_point_file(Path(path).read_text(encoding="utf-8-sig"))
        except (OSError, ValueError) as error:
            messagebox.showerror("無法載入點集", str(error), parent=self.root)
            return
        self.groups, self.group_index = groups, 0 if groups else -1
        self.has_terminator = stopped
        self.replace_points(groups[0] if groups else [], Path(path).name)

    def load_result(self):
        if self.pending:
            return
        path = filedialog.askopenfilename(parent=self.root, title="匯入 P／E 結果", filetypes=TEXT_FILES)
        if not path:
            return
        try:
            points, edges = parse_result(Path(path).read_text(encoding="utf-8-sig"))
        except (OSError, ValueError) as error:
            messagebox.showerror("無法匯入結果", str(error), parent=self.root)
            return
        self.groups, self.group_index = [], -1
        self.has_terminator = False
        self.replace_points(points, Path(path).name)
        self.diagram = Diagram(Layer(tuple(sorted(set(points))), convex_hull(points), edges), ())
        self.mode = "imported"
        self.refresh()

    def change_group(self, delta):
        if self.pending:
            return
        target = self.group_index + delta
        if 0 <= target < len(self.groups):
            self.group_index = target
            self.replace_points(self.groups[target], self.source)
        elif delta > 0 and self.groups and target == len(self.groups) and self.has_terminator:
            self.reached_terminator = True
            self.refresh()

    def export_result(self):
        if self.pending or self.diagram is None:
            return
        path = filedialog.asksaveasfilename(parent=self.root, title="匯出 P／E 結果",
                                            defaultextension=".txt", filetypes=TEXT_FILES,
                                            initialfile="output.txt")
        if not path:
            return
        try:
            Path(path).write_text(result_text(self.points, self.diagram.layer.edges), encoding="utf-8")
        except OSError as error:
            messagebox.showerror("無法匯出結果", str(error), parent=self.root)
            return
        self.detail_label.configure(text=f"已匯出 {Path(path).name}")

    def clear_points(self):
        if not self.pending:
            self.groups, self.group_index = [], -1
            self.has_terminator = False
            self.replace_points([], "手動取點")

    def show_coordinates(self):
        if not self.points:
            return
        window = tk.Toplevel(self.root)
        window.title(f"點集座標｜{len(self.points):,} 點")
        window.geometry("515x480")
        window.transient(self.root)
        window.configure(bg=PANEL)
        frame = tk.Frame(window, bg=PANEL, padx=15, pady=15)
        frame.pack(fill=tk.BOTH, expand=True)
        self.label(frame, f"{'序號':<8}{'X':>20}{'Y':>21}", face=MONO, anchor="w").pack(fill=tk.X, pady=(0, 8))
        scrollbar = ttk.Scrollbar(frame)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        content = tk.Text(frame, bg=PAPER, fg=INK, font=(MONO, 11), padx=8, pady=6,
                          wrap="none", relief="flat", yscrollcommand=scrollbar.set)
        content.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        content.insert("1.0", "\n".join(
            f"{i:>4}    {str(x):>20} {str(y):>20}" for i, (x, y) in enumerate(self.points, 1)
        ))
        content.configure(state="disabled")
        scrollbar.configure(command=content.yview)
        window.bind("<Escape>", lambda _: window.destroy())

    def local_point(self, event):
        left, top, scale = self.plot
        x = (self.canvas.canvasx(event.x) - left) / scale
        y = (self.canvas.canvasy(event.y) - top) / scale
        return (x, y) if 0 <= x <= SIZE and 0 <= y <= SIZE else None

    def update_cursor(self, event):
        point = self.local_point(event)
        self.coord_label.configure(text=f"x {point[0]:5.1f}    y {point[1]:5.1f}" if point else "x   —    y   —")

    def add_point(self, event):
        point = self.local_point(event)
        if self.pending or point is None:
            return
        if self.mode == "step":
            self.detail_label.configure(text="按 Esc 返回點集，即可繼續取點。")
            return
        self.points.append(tuple(round(value) for value in point))
        self.diagram = None
        self.calculation = None
        self.frames = ()
        self.mode = "edit"
        self.refresh()

    def start_compute(self, step):
        if self.pending or not self.points:
            return
        if step and self.calculation is not None and self.frame_index + 1 < len(self.frames):
            self.set_frame(self.frame_index + 1)
            return
        if not step and self.calculation is None and self.diagram is not None and self.mode != "imported":
            self.mode = "result"
            self.refresh()
            return

        if self.calculation is None:
            self.diagram = None
            self.frames = ()
            self.mode = "edit"
        self.pending = True
        self.refresh()
        points = tuple(self.points)
        threading.Thread(target=self.compute, args=(points, self.calculation, step), daemon=True).start()
        self.compute_poll = self.root.after(35, self.finish_compute)

    def compute(self, points, calculation, step):
        start = time.perf_counter()
        try:
            if calculation is None:
                calculation = Calculation(points, record_steps=step)
            result = calculation.advance(pause_at_frame=step)
        except Exception as error:
            self.result_queue.put((None, None, step, 0, error))
        else:
            self.result_queue.put((calculation, result, step, time.perf_counter() - start, None))

    def finish_compute(self):
        self.compute_poll = None
        try:
            calculation, result, step, duration, error = self.result_queue.get_nowait()
        except queue.Empty:
            self.compute_poll = self.root.after(35, self.finish_compute)
            return
        self.pending = False
        if error is not None:
            self.calculation = None
            self.frames = ()
            self.mode = "edit"
            self.refresh()
            messagebox.showerror("計算失敗", str(error), parent=self.root)
            return
        self.diagram = result
        self.calculation = calculation if result is None else None
        self.frames = tuple(calculation.frames or ())
        self.frame_index = max(0, len(self.frames) - 1)
        self.mode = "step" if step else "result"
        self.refresh()
        if not step and not self.reached_terminator:
            self.detail_label.configure(text=f"計算完成 · {duration:.3f} 秒\n可開啟圖層或匯出結果。")

    def move_frame(self, delta):
        # 先回放現有畫面。在最新停點往前時，讓同一個計算程序繼續。
        if delta > 0 and self.can_resume_step():
            self.start_compute(True)
            return
        self.set_frame(self.frame_index + delta)

    def can_resume_step(self):
        return (
            self.mode == "step" and self.calculation is not None
            and self.frame_index + 1 == len(self.frames)
        )

    def seek_frame(self, value):
        if not self.pending and self.mode == "step":
            self.set_frame(round(float(value)) - 1)
            # 拖到尚未產生的畫面時，停在目前可回看的最後一步。
            # 透過變數同步滑桿，不會再次觸發拖曳事件。
            self.timeline_position.set(self.frame_index + 1)

    def set_frame(self, index):
        if self.pending or self.mode != "step":
            return
        index = max(0, min(index, len(self.frames) - 1))
        if index != self.frame_index:
            self.frame_index = index
            self.refresh()

    def exit_steps(self):
        if not self.pending and self.mode == "step":
            self.calculation = None
            self.frames = ()
            self.mode = "edit"
            self.refresh()


    def refresh(self):
        diagram = self.diagram
        working = self.pending
        stepping = self.mode == "step"
        resume_step = self.can_resume_step()
        frame = self.frames[self.frame_index] if stepping else None
        showing_result = self.mode in ("result", "imported")
        result_edges = diagram.layer.edges if showing_result else ()
        phase = "準備點集"
        detail = "點擊畫布取點，或載入文字檔。Run 執行到最後，Step by step 從第一步開始。"
        if working:
            phase, detail = "計算中…", f"正在處理 {len(self.points):,} 個輸入點。"
        elif frame:
            phase = f"{frame.phase}  ·  深度 {frame.depth}"
            detail = frame.detail
            if resume_step and frame.phase == "合併前":
                phase = f"合併前暫停  ·  深度 {frame.depth}"
            elif self.calculation is None and self.frame_index + 1 == len(self.frames):
                phase = f"{frame.phase}  ·  完成"
        elif self.mode == "result":
            phase, detail = "結果就緒", "可切換圖層、匯出結果，或直接點擊畫布繼續取點。"
        elif self.mode == "imported":
            phase, detail = "已匯入結果", "目前顯示檔案中的 P／E 資料。也可以用原始站點重新計算。"
        elif self.points:
            detail = "點集已就緒。Run 顯示結果，Step by step 從分割點集開始。"

        if self.reached_terminator and not working:
            detail = END_OF_POINTS

        points = tuple(self.points)
        if points != self.coordinate_snapshot:
            self.position_list.delete(0, tk.END)
            for index, (x, y) in enumerate(points, 1):
                self.position_list.insert(tk.END, f"{index:>4}  ({x:g}, {y:g})")
            self.coordinate_snapshot = points
        duplicates = len(points) - len(set(points))
        self.phase_label.configure(text=phase)
        self.detail_label.configure(text=detail)
        self.canvas.configure(cursor="watch" if working else "arrow" if stepping else "crosshair")
        mode = {"edit": "點集", "step": "逐步執行", "result": "完整結果", "imported": "匯入結果"}[self.mode]
        self.mode_label.configure(text=mode)
        finished_steps = stepping and self.calculation is None
        self.step_button.configure(text="重新逐步" if finished_steps else "Step by step")
        self.next_step_button.configure(style="Run.Workbench.TButton" if resume_step else "Workbench.TButton")
        source = self.source
        if len(source) > 35:
            source = source[:22] + "…" + source[-10:]
        self.source_label.configure(text=source)
        self.group_label.configure(text=f"{self.group_index + 1}/{len(self.groups)}" if self.groups else "—")
        if frame:
            visible_edges = len(frame.left.edges) + (len(frame.right.edges) if frame.right else 0) + len(frame.seam)
            edge_summary = f"此步 {visible_edges:,} 條線段"
        elif showing_result:
            edge_summary = f"{len(result_edges):,} 條邊 · {len(voronoi_vertices(result_edges)):,} 個頂點"
        else:
            edge_summary = ""
        metrics = [f"{len(self.points):,} 點"]
        if duplicates:
            metrics.append(f"{duplicates:,} 重複")
        if edge_summary:
            metrics.append(edge_summary)
        self.metrics.configure(text="   ·   ".join(metrics))

        available_steps = len(self.frames) if stepping else 0
        total = step_count(len(points) - duplicates) if stepping else 0
        # 使用總步數作為滑桿刻度，避免每次產生新畫面就改變比例。
        scale_end = max(2, total)
        if float(self.timeline.cget("to")) != scale_end:
            self.timeline.configure(to=scale_end)
        self.timeline_position.set(self.frame_index + 1 if stepping else 1)
        self.frame_count.configure(text=f"{self.frame_index + 1:,}/{total:,}" if stepping else "— / —")
        for widget, enabled in (
            (self.load_button, True), (self.import_button, True),
            (self.prev_group_button, self.group_index > 0),
            (self.next_group_button, self.group_index + 1 < len(self.groups)
             or bool(self.groups and self.has_terminator and not self.reached_terminator)),
            (self.run_button, bool(self.points)), (self.step_button, bool(self.points)),
            (self.clear_button, bool(self.points) or diagram is not None),
            (self.coords_button, bool(self.points)), (self.export_button, diagram is not None),
            (self.back_step_button, stepping and self.frame_index > 0),
            (self.next_step_button, stepping and (self.frame_index + 1 < available_steps or resume_step)),
            (self.timeline, available_steps > 1),
        ):
            widget.state(["!disabled"] if enabled and not working else ["disabled"])
        self.update_legend(frame, showing_result)
        self.schedule_redraw()

    def update_legend(self, frame, showing_result):
        if frame and frame.right:
            items = [(LEFT, "子集 A"), (RIGHT, "子集 B")]
            if frame.tangents:
                items.append((TANGENT, "共同切線"))
            if frame.seam:
                items.append((SEAM, "合併分界"))
        elif showing_result or frame:
            items = [(SOLO, "站點"), (INK, "Voronoi 邊")]
        else:
            items = [(SOLO, "站點")]
        if self.show_hull.get():
            items.append((HULL, "凸包"))
        if self.show_merged_hull.get() and (frame or self.mode == "result"):
            items.append((MERGED_HULL, "合併凸包"))
        if self.show_vertices.get() and (showing_result or frame):
            items.append((RIGHT, "頂點"))
        if items == getattr(self, "legend_items", None):
            return
        self.legend_items = items
        for widget in self.legend.winfo_children():
            widget.destroy()
        for color, text in items:
            self.label(self.legend, "●", bg="#eef0e6", fg=color, size=8).pack(side=tk.LEFT, padx=(10, 1), pady=5)
            self.label(self.legend, text, bg="#eef0e6", fg=INK, size=9).pack(side=tk.LEFT, pady=5)

    def schedule_redraw(self, _event=None):
        if self.redraw_job is None:
            self.redraw_job = self.root.after_idle(self.draw)

    def cancel_callbacks(self, event):
        if event.widget is self.root:
            for job in (self.redraw_job, self.compute_poll):
                if job is not None:
                    self.root.after_cancel(job)

    def screen_point(self, point):
        left, top, scale = self.plot
        return left + point[0] * scale, top + point[1] * scale

    def draw(self):
        self.redraw_job = None
        canvas = self.canvas
        canvas.delete("all")
        width, height = canvas.winfo_width(), canvas.winfo_height()
        width, height = max(width, SIZE + 74), max(height, SIZE + 62)
        canvas.configure(scrollregion=(0, 0, width, height))
        size = min(width - 74, height - 62)
        x0, y0 = (width - size) / 2 + 6, (height - size) / 2 - 3
        self.plot = x0, y0, size / SIZE
        x1, y1 = self.screen_point((SIZE, SIZE))
        canvas.create_rectangle(x0, y0, x1, y1, fill="#fffffb", outline="")
        for tick in range(0, SIZE + 1, 100):
            x, y = self.screen_point((tick, tick))
            canvas.create_line(x, y0, x, y1, fill=GRID)
            canvas.create_line(x0, y, x1, y, fill=GRID)
            canvas.create_text(x, y1 + 12, text=str(tick), fill="#4b6255", font=(MONO, 9))
            canvas.create_text(x0 - 8, y, text=str(tick), anchor="e", fill="#4b6255", font=(MONO, 9))
        canvas.create_rectangle(x0, y0, x1, y1, outline="#9aa99d")
        canvas.create_text(x1 + 17, y1 + 12, text="X", fill=INK, font=(MONO, 10, "bold"))
        canvas.create_text(x0 - 8, y0 - 13, text="Y", fill=INK, font=(MONO, 10, "bold"))

        if self.mode == "step":
            frame = self.frames[self.frame_index]
            layers = [(frame.left, LEFT if frame.right else SOLO)]
            if frame.right:
                layers.append((frame.right, RIGHT))
            active = {point for layer, _ in layers for point in layer.sites}
            for point in set(self.points) - active:
                self.draw_point(point, "#c8d1c5", 2)
            for layer, color in layers:
                self.draw_edges(layer.edges, color if frame.right else INK, 1.2)
            for tangent in frame.tangents:
                self.draw_hull(tangent, TANGENT, (7, 4))
            self.draw_edges(frame.seam, SEAM, 2.6)
            if self.show_merged_hull.get():
                self.draw_hull(frame.merged_hull or frame.left.hull, MERGED_HULL, (4, 4))
            for layer, color in layers:
                self.draw_sites(layer, color)
            if self.show_vertices.get():
                if frame.phase == "裁切完成":
                    edges = frame.left.edges + frame.right.edges + frame.seam
                    self.draw_vertices(edges)
                else:
                    for layer, _ in layers:
                        self.draw_vertices(layer.edges)
        elif self.mode in ("result", "imported"):
            layer = self.diagram.layer
            self.draw_edges(layer.edges, INK, 1.15)
            if self.show_merged_hull.get() and self.mode == "result":
                self.draw_hull(layer.hull, MERGED_HULL, (4, 4))
            child_hulls = self.diagram.child_hulls
            if self.show_hull.get() and child_hulls:
                for hull in child_hulls:
                    self.draw_hull(hull, HULL, (7, 4))
            self.draw_sites(layer, SOLO, show_hull=not child_hulls)
            if self.show_vertices.get():
                self.draw_vertices(layer.edges)
        elif self.points:
            layer = Layer(tuple(dict.fromkeys(self.points)), convex_hull(self.points) if self.show_hull.get() else ())
            self.draw_sites(layer, SOLO)
        else:
            canvas.create_text((x0 + x1) / 2, (y0 + y1) / 2 - 12, text="在網格上點擊取點",
                               fill=INK, font=(BODY, 16, "bold"))
            canvas.create_text((x0 + x1) / 2, (y0 + y1) / 2 + 19, text="或從右側載入作業測資",
                               fill="#4b6255", font=(BODY, 10))

    def draw_edges(self, edges, color, width):
        for edge in edges:
            segment = (edge.start, edge.end) if edge.sites else clip_segment(edge.start, edge.end)
            if segment is not None:
                self.canvas.create_line(*(self.screen_point(p) for p in segment), fill=color, width=width)

    def draw_hull(self, points, color, dash):
        if len(points) < 2:
            return
        ends = points[1:] + points[:1] if len(points) > 2 else points[1:]
        for start, end in zip(points, ends):
            segment = clip_segment(start, end)
            if segment:
                self.canvas.create_line(*(self.screen_point(p) for p in segment), fill=color, dash=dash, width=1.6)

    def draw_sites(self, layer, color, *, show_hull=True):
        if show_hull and self.show_hull.get():
            self.draw_hull(layer.hull, HULL, (7, 4))
        radius = 3 if len(self.points) <= 250 else 1.8
        for point in layer.sites:
            self.draw_point(point, color, radius)

    def draw_point(self, point, color, radius):
        if 0 <= point[0] <= SIZE and 0 <= point[1] <= SIZE:
            x, y = self.screen_point(point)
            self.canvas.create_oval(x - radius, y - radius, x + radius, y + radius, fill=color, outline="")

    def draw_vertices(self, edges):
        for point in voronoi_vertices(edges):
            x, y = self.screen_point(point)
            self.canvas.create_rectangle(x - 2, y - 2, x + 2, y + 2, fill="#fff8dc", outline=RIGHT)


if __name__ == "__main__":
    root = tk.Tk()
    app = VoronoiGUI(root)
    root.mainloop()
