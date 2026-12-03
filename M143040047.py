# -*- coding: utf-8 -*-
# $LAN=PYTHON$
# M143040047 吳少棠
"""Voronoi 分治演示。僅使用 Python 標準函式庫。"""

from __future__ import annotations

import math
import queue
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Optional
import tkinter as tk
from tkinter import filedialog, messagebox, ttk


SIZE = 600
EDGE_TOL = 1e-8
CORNERS = ((0., 0.), (SIZE, 0.), (SIZE, SIZE), (0., SIZE))

Point = tuple[float, float]
# 多邊形依序儲存頂點及該頂點的入邊來源。None 代表畫布邊界。
Polygon = list[tuple[Point, Optional[Point]]]
Cells = dict[Point, Polygon]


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


@dataclass(frozen=True)
class Diagram:
    layer: Layer
    frames: tuple[Frame, ...]
    child_hulls: tuple[tuple[Point, ...], ...] = ()


@dataclass(frozen=True)
class Partition:
    sites: tuple[Point, ...]
    bounds: tuple[float, float, float, float]
    axis: int
    left: 'Partition | None' = None
    right: 'Partition | None' = None

    @classmethod
    def split(cls, sites):
        x, y = zip(*sites)
        bounds = min(x), min(y), max(x), max(y)
        axis = int(bounds[3] - bounds[1] > bounds[2] - bounds[0])
        if len(sites) <= 3:
            return cls(sites, bounds, axis)
        ordered = tuple(sorted(sites, key=lambda p: (p[axis], p[1 - axis])))
        mid = len(ordered) // 2
        return cls(ordered, bounds, axis, cls.split(ordered[:mid]), cls.split(ordered[mid:]))


def convex_hull(sites):
    """單調鏈凸包，整組共線時保留兩個端點。"""
    ordered = sorted(set(sites))
    if len(ordered) <= 2:
        return tuple(ordered)

    def chain(points):
        result = []
        for p in points:
            while len(result) >= 2:
                (ax, ay), (bx, by) = result[-2:]
                cross = (bx - ax) * (p[1] - ay) - (by - ay) * (p[0] - ax)
                if cross > 0:
                    break
                result.pop()
            result.append(p)
        return result

    return tuple(chain(ordered)[:-1] + chain(reversed(ordered))[:-1])


def clip_cell(polygon, site, other):
    """裁切至 site 的半平面：保留離 site 比 other 近的那一側。"""
    px, py = site
    dx, dy = other[0] - px, other[1] - py
    length = math.hypot(dx, dy)
    nx, ny = dx / length, dy / length
    mx, my = px + dx / 2, py + dy / 2
    distances = [((x - mx) * nx + (y - my) * ny) for (x, y), _ in polygon]
    if all(d <= 0 for d in distances):
        return polygon
    if all(d >= 0 for d in distances):
        return []

    result = []
    previous, _ = polygon[-1]
    before = distances[-1]
    for (current, source), after in zip(polygon, distances):
        if (before <= 0) != (after <= 0):
            ratio = before / (before - after)
            intersection = (
                previous[0] + ratio * (current[0] - previous[0]),
                previous[1] + ratio * (current[1] - previous[1]),
            )
            # 從外入內時，交點的入邊是剛新增的中垂線。
            result.append((intersection, source if before <= 0 else other))
        if after <= 0:
            result.append((current, source))
        previous, before = current, after
    return result


def box_distance2(point, bounds):
    x, y = point
    x0, y0, x1, y1 = bounds
    dx = max(x0 - x, 0., x - x1)
    dy = max(y0 - y, 0., y - y1)
    return dx * dx + dy * dy


def trim_against(polygon, site, opponents):
    if not polygon:
        return polygon
    if opponents.left is None:
        for other in opponents.sites:
            polygon = clip_cell(polygon, site, other)
            if not polygon:
                break
        return polygon

    # 對任何固定對手，平方距離差是一次式。若所有頂點都比對方整個
    # 包圍盒更靠近本站點，則對方子樹不可能切到此多邊形。
    px, py = site
    if all(
        box_distance2(p, opponents.bounds) >
        (p[0] - px) ** 2 + (p[1] - py) ** 2 + 1e-7
        for p, _ in polygon
    ):
        return polygon

    near, far = opponents.left, opponents.right
    if box_distance2(site, near.bounds) > box_distance2(site, far.bounds):
        near, far = far, near
    polygon = trim_against(polygon, site, near)
    return trim_against(polygon, site, far)


def cell_edges(cells):
    """依站點對合併相鄰區域的共用邊，捨去畫布框線及零長度邊。"""
    edges = {}
    for site, polygon in cells.items():
        if not polygon:
            continue
        start, _ = polygon[-1]
        for end, other in polygon:
            if other is not None and math.dist(start, end) > EDGE_TOL:
                pair = tuple(sorted((site, other)))
                # 優先採用字典序較小的站點所算出的端點。
                if pair not in edges or site == pair[0]:
                    edges[pair] = Edge(pair, *sorted((start, end)))
            start = end
    return tuple(edges.values())


def make_layer(node, cells=None):
    return Layer(node.sites, convex_hull(node.sites), cell_edges(cells) if cells is not None else ())


def solve_node(node, frames, depth):
    if node.left is None:
        cells = {}
        for site in node.sites:
            polygon = [(corner, None) for corner in CORNERS]
            for other in node.sites:
                if other != site:
                    polygon = clip_cell(polygon, site, other)
            cells[site] = polygon
        if frames is not None:
            count = len(node.sites)
            detail = {
                1: "只有一個站點，畫布內沒有分界。",
                2: "兩個站點的中垂線，把畫布分成兩個區域。",
                3: "用三組站點對的中垂線裁切區域。共線時只留下相鄰站點的分界。",
            }[count]
            frames.append(Frame("基本情況", detail, depth, make_layer(node, cells)))
        return cells

    left, right = node.left, node.right
    if frames is not None:
        left_input, right_input = make_layer(left), make_layer(right)
        hull = convex_hull(node.sites)
        axis = "Y" if node.axis else "X"
        frames.append(Frame(
            "分割", f"沿 {axis} 座標排序，由中間分成兩個子集，先處理綠色子集。",
            depth, left_input, right_input, hull,
        ))
    left_cells = solve_node(left, frames, depth + 1)
    right_cells = solve_node(right, frames, depth + 1)
    if frames is not None:
        left_before = Layer(left.sites, left_input.hull, cell_edges(left_cells))
        right_before = Layer(right.sites, right_input.hull, cell_edges(right_cells))
        frames.append(Frame(
            "子圖就緒", "兩組各自算好。此時的邊界只考慮同組站點，還需要裁切。",
            depth, left_before, right_before, hull,
        ))

    for site in left.sites:
        left_cells[site] = trim_against(left_cells[site], site, right)
    for site in right.sites:
        right_cells[site] = trim_against(right_cells[site], site, left)
    left_cells.update(right_cells)

    if frames is not None:
        left_set = set(left.sites)
        first, second, seam = [], [], []
        for edge in cell_edges(left_cells):
            a, b = edge.sites
            if (a in left_set) != (b in left_set):
                seam.append(edge)
            elif a in left_set:
                first.append(edge)
            else:
                second.append(edge)
        seam = tuple(seam)
        frames.append(Frame(
            "合併分界", "粗紅線標出兩組等距的分界。沿著分界裁掉原本落在另一組區域內的邊。",
            depth, left_before, right_before, hull, seam,
        ))
        frames.append(Frame(
            "裁切完成", "保留裁切後的子圖邊與合併分界，形成這一層的 Voronoi 圖。",
            depth, Layer(left.sites, left_input.hull, tuple(first)),
            Layer(right.sites, right_input.hull, tuple(second)), hull, seam,
        ))
    return left_cells


def solve_voronoi(points, record_steps=False):
    # 重複座標共用同一個區域；檔案輸出仍保留原來的點資料。
    sites = tuple(sorted(set(points)))
    if not sites:
        return Diagram(Layer((), ()), ())
    root = Partition.split(sites)
    frames = [] if record_steps else None
    cells = solve_node(root, frames, 0)
    child_hulls = (convex_hull(root.left.sites), convex_hull(root.right.sites)) if root.left else ()
    return Diagram(make_layer(root, cells), tuple(frames) if frames is not None else (), child_hulls)


def voronoi_vertices(edges):
    """合併浮點裁切造成的微小端點差，找出畫布內至少三條邊交會的位置。"""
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


def parse_groups(text):
    groups = []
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
            break
        group = []
        for _ in range(count):
            row = next(lines, None)
            if row is None:
                raise ValueError(f"第 {line} 行宣告 {count} 個點，實際只讀到 {len(group)} 個。")
            point_line, values = row
            group.append(coordinates(values, 2, point_line))
        groups.append(group)
    if not groups:
        raise ValueError("檔案裡沒有可讀取的點集。")
    return groups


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
HULL = "#53598e"
MERGED_HULL = "#894778"
BODY = "Microsoft JhengHei UI"
MONO = "Consolas"
TEXT_FILES = [("文字檔案", "*.txt"), ("所有檔案", "*.*")]


class VoronoiGUI:
    def __init__(self, root):
        self.root = root
        root.title("Voronoi｜幾何工作台")
        root.configure(bg=BG)
        root.geometry("1110x828")
        root.minsize(790, 675)

        self.points = []
        self.groups = []
        self.group_index = -1
        self.source = "手動取點"
        self.diagram = None
        self.mode = "edit"
        self.frame_index = 0
        self.pending = False
        self.result_queue = queue.SimpleQueue()
        self.redraw_job = None
        self.updating_slider = False
        self.plot = (0., 0., 1.)
        self.show_hull = tk.BooleanVar(value=False)
        self.show_merged_hull = tk.BooleanVar(value=False)
        self.show_vertices = tk.BooleanVar(value=False)

        self.configure_styles()
        self.build_layout()
        self.bind_keys()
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

        self.canvas = tk.Canvas(stage, bg=PAPER, highlightthickness=0, cursor="crosshair", width=480, height=420)
        self.canvas.pack(fill=tk.BOTH, expand=True)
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
        self.timeline = ttk.Scale(playback, from_=1, to=1, command=self.seek_frame,
                                  style="Workbench.Horizontal.TScale")
        self.timeline.pack(side=tk.LEFT, fill=tk.X, expand=True)

        side = tk.Frame(work, bg=PANEL, padx=15, pady=12, width=281,
                        highlightthickness=1, highlightbackground=RULE)
        side.grid(row=0, column=1, rowspan=2, sticky="ns")
        side.pack_propagate(False)

        data = self.section(side, "資料")
        self.load_button = self.button(data, "載入點集", self.load_points)
        self.load_button.pack(fill=tk.X)
        group = tk.Frame(data, bg=PANEL)
        group.pack(fill=tk.X, pady=(5, 0))
        self.prev_group_button = self.button(group, "‹ 上一組", lambda: self.change_group(-1))
        self.prev_group_button.pack(side=tk.LEFT)
        self.next_group_button = self.button(group, "下一組 ›", lambda: self.change_group(1))
        self.next_group_button.pack(side=tk.RIGHT)
        self.group_label = self.label(group, "—", fg=MUTED, face=MONO)
        self.group_label.pack(expand=True)

        self.rule(side)
        compute = self.section(side, "計算")
        self.run_button = self.button(compute, "直接完成", lambda: self.start_compute(False), primary=True)
        self.run_button.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 5))
        self.step_button = self.button(compute, "逐步執行", lambda: self.start_compute(True))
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

        footer = tk.Frame(self.root, bg=BG)
        footer.pack(fill=tk.X, padx=22, pady=(8, 10))
        self.metrics = self.label(footer, bg=BG, fg=ACCENT, anchor="w")
        self.metrics.pack(side=tk.LEFT)
        self.label(footer, "V 直接完成   S 逐步執行   ← → 切換步驟",
                   bg=BG, fg=MUTED, anchor="e", size=9).pack(side=tk.RIGHT)

    def bind_keys(self):
        self.root.bind("<Key>", self.on_key)

    def on_key(self, event):
        actions = {
            "v": lambda: self.start_compute(False),
            "s": lambda: self.move_frame(1) if self.mode == "step" else self.start_compute(True),
            "left": lambda: self.move_frame(-1),
            "right": lambda: self.move_frame(1),
            "home": lambda: self.set_frame(0),
            "end": lambda: self.set_frame(len(self.diagram.frames) - 1) if self.mode == "step" else None,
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
        self.mode = "edit"
        self.frame_index = 0
        self.refresh()

    def load_points(self):
        if self.pending:
            return
        path = filedialog.askopenfilename(parent=self.root, title="載入點集", filetypes=TEXT_FILES)
        if not path:
            return
        try:
            groups = parse_groups(Path(path).read_text(encoding="utf-8-sig"))
        except (OSError, ValueError) as error:
            messagebox.showerror("無法載入點集", str(error), parent=self.root)
            return
        self.groups, self.group_index = groups, 0
        self.replace_points(groups[0], Path(path).name)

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
        self.points, self.source = points, Path(path).name
        self.diagram = Diagram(Layer(tuple(sorted(set(points))), convex_hull(points), edges), ())
        self.mode = "imported"
        self.refresh()

    def change_group(self, delta):
        target = self.group_index + delta
        if not self.pending and 0 <= target < len(self.groups):
            self.group_index = target
            self.replace_points(self.groups[target], self.source)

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
        x, y = (event.x - left) / scale, (event.y - top) / scale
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
        self.mode = "edit"
        self.refresh()

    def start_compute(self, step):
        if self.pending or not self.points:
            return
        if self.diagram is not None and self.mode != "imported" and (not step or self.diagram.frames):
            if step and self.mode != "step":
                self.frame_index = 0
            self.mode = "step" if step else "result"
            self.refresh()
            return

        self.pending = True
        self.refresh()
        points = tuple(self.points)
        threading.Thread(target=self.compute, args=(points, step), daemon=True).start()
        self.root.after(35, self.finish_compute)

    def compute(self, points, step):
        start = time.perf_counter()
        try:
            result = solve_voronoi(points, record_steps=step)
        except Exception as error:
            self.result_queue.put((None, step, 0, error))
        else:
            self.result_queue.put((result, step, time.perf_counter() - start, None))

    def finish_compute(self):
        try:
            result, step, duration, error = self.result_queue.get_nowait()
        except queue.Empty:
            self.root.after(35, self.finish_compute)
            return
        self.pending = False
        if error is not None:
            self.refresh()
            messagebox.showerror("計算失敗", str(error), parent=self.root)
            return
        self.diagram = result
        self.frame_index = 0
        self.mode = "step" if step else "result"
        self.refresh()
        if not step:
            self.detail_label.configure(text=f"計算完成 · {duration:.3f} 秒\n可開啟圖層或匯出結果。")

    def move_frame(self, delta):
        self.set_frame(self.frame_index + delta)

    def seek_frame(self, value):
        if not self.updating_slider:
            self.set_frame(round(float(value)) - 1)

    def set_frame(self, index):
        if self.pending or self.mode != "step":
            return
        index = max(0, min(index, len(self.diagram.frames) - 1))
        if index != self.frame_index:
            self.frame_index = index
            self.refresh()

    def exit_steps(self):
        if not self.pending and self.mode == "step":
            self.mode = "edit"
            self.refresh()


    def refresh(self):
        diagram = self.diagram
        working = self.pending
        stepping = self.mode == "step"
        frame = diagram.frames[self.frame_index] if stepping else None
        showing_result = self.mode in ("result", "imported")
        result_edges = diagram.layer.edges if showing_result else ()
        phase = "準備點集"
        detail = "點擊畫布取點，或載入文字檔。接著選擇直接完成或逐步執行。"
        if working:
            phase, detail = "計算中…", f"正在處理 {len(self.points):,} 個輸入點。"
        elif frame:
            phase = f"{frame.phase}  ·  深度 {frame.depth}"
            detail = frame.detail
        elif self.mode == "result":
            phase, detail = "結果就緒", "可切換圖層、匯出結果，或直接點擊畫布繼續取點。"
        elif self.mode == "imported":
            phase, detail = "已匯入結果", "目前顯示檔案中的 P／E 資料。也可以用原始站點重新計算。"
        elif self.points:
            detail = "點集已就緒。直接完成可查看結果，逐步執行可觀察每次分割與合併。"

        duplicates = len(self.points) - len(set(self.points))
        self.phase_label.configure(text=phase)
        self.detail_label.configure(text=detail)
        self.canvas.configure(cursor="watch" if working else "arrow" if stepping else "crosshair")
        mode = {"edit": "點集", "step": "逐步執行", "result": "完整結果", "imported": "匯入結果"}[self.mode]
        self.mode_label.configure(text=mode)
        source = self.source
        if len(source) > 35:
            source = source[:22] + "…" + source[-10:]
        self.source_label.configure(text=source)
        self.group_label.configure(text=f"{self.group_index + 1}/{len(self.groups)}" if self.groups else "—")
        self.step_button.configure(text="返回點集" if stepping else "逐步執行",
                                   command=self.exit_steps if stepping else lambda: self.start_compute(True))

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

        step_total = len(diagram.frames) if stepping else 0
        self.updating_slider = True
        self.timeline.configure(to=max(2, step_total))
        self.timeline.set(self.frame_index + 1 if stepping else 1)
        self.updating_slider = False
        self.frame_count.configure(text=f"{self.frame_index + 1:,}/{step_total:,}" if stepping else "— / —")
        for widget, enabled in (
            (self.load_button, True), (self.import_button, True),
            (self.prev_group_button, self.group_index > 0),
            (self.next_group_button, self.group_index + 1 < len(self.groups)),
            (self.run_button, bool(self.points)), (self.step_button, bool(self.points)),
            (self.clear_button, bool(self.points) or diagram is not None),
            (self.coords_button, bool(self.points)), (self.export_button, diagram is not None),
            (self.back_step_button, stepping and self.frame_index > 0),
            (self.next_step_button, stepping and self.frame_index + 1 < step_total),
            (self.timeline, step_total > 1),
        ):
            widget.state(["!disabled"] if enabled and not working else ["disabled"])
        self.update_legend(frame, showing_result)
        self.schedule_redraw()

    def update_legend(self, frame, showing_result):
        if frame and frame.right:
            items = [(LEFT, "子集 A"), (RIGHT, "子集 B")]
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

    def screen_point(self, point):
        left, top, scale = self.plot
        return left + point[0] * scale, top + point[1] * scale

    def draw(self):
        self.redraw_job = None
        canvas = self.canvas
        canvas.delete("all")
        width, height = canvas.winfo_width(), canvas.winfo_height()
        size = max(1, min(width - 74, height - 62))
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
            frame = self.diagram.frames[self.frame_index]
            layers = [(frame.left, LEFT if frame.right else SOLO)]
            if frame.right:
                layers.append((frame.right, RIGHT))
            active = {point for layer, _ in layers for point in layer.sites}
            for point in set(self.points) - active:
                self.draw_point(point, "#c8d1c5", 2)
            for layer, color in layers:
                self.draw_edges(layer.edges, color if frame.right else INK, 1.2)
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
