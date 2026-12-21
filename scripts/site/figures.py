"""The figures of the comparison page, drawn as SVG from the JSON files in figures/.

A figure has panels side by side and a legend under them. A panel has a title, nodes and edges. A node sits at
`at` = [x, row] in its panel, with a title and optional lines under it; its `style` is `stage` (a step of a
pipeline), `ours` (a CertiLean claim), `plain` (an unverified result) or `note` (green text without a box). An edge
goes from one node to another in one of the styles of `STYLES`, with an optional label (`**bold**` marks bold
words, a newline starts a line) at the side `side` (left or right) of its middle. `curve` draws it as a curve that
leaves and enters the boxes at the sides `sides` = [from, to].

    python3 figures.py figures/rocq-vs-lean.json > rocq-vs-lean.svg
"""

import json
import re
import sys
from html import escape

FONT = "CL Sans, Noto Sans, Helvetica, Arial, sans-serif"
INK, MUTED, RULE = "#1d2730", "#59646f", "#c9d1d8"
STYLES = {
    "proved": {"stroke": "#2e9b4f", "width": 2.2, "dash": None, "arrow": True},
    "checked": {"stroke": "#2f6f5e", "width": 2.2, "dash": "7 5", "arrow": True},
    "unverified": {"stroke": "#9aa5b1", "width": 2.2, "dash": None, "arrow": True},
    "note": {"stroke": "#2e9b4f", "width": 2.2, "dash": "2 5", "arrow": False},
}
NODES = {
    "stage": {"fill": "#f5f6f8", "stroke": INK},
    "ours": {"fill": "#dff1e5", "stroke": "#2f6f5e"},
    "plain": {"fill": "#ffffff", "stroke": "#9aa5b1"},
}
PANEL_W, GAP, MARGIN, TOP, ROW = 520, 20, 10, 92, 90
TITLE, SUB, LABEL = 15, 12.5, 12.5


def width(text, size, bold=False):
    """An estimate of the width of a line of text, enough to size the boxes."""
    narrow, wide = set("il.,:;'|!()[] Ifjrt/"), set("mwMW@")
    units = sum(0.3 if c in narrow else 0.85 if c in wide else 0.56 for c in text)
    return units * size * (1.06 if bold else 1)


def runs(line):
    """The tspans of a line with **bold** parts."""
    out = []
    for i, part in enumerate(re.split(r"\*\*(.+?)\*\*", line)):
        if part:
            out.append(f'<tspan font-weight="700">{escape(part)}</tspan>' if i % 2 else escape(part))
    return "".join(out)


def plain(line):
    return line.replace("**", "")


class Box:
    def __init__(self, node, x0):
        self.node = node
        self.style = node.get("style", "stage")
        self.lines = node.get("lines", [])
        self.x = x0 + node["at"][0]
        self.y = TOP + node["at"][1] * ROW
        title_size = TITLE if self.style != "note" else LABEL
        texts = [width(plain(node["title"]), title_size, self.style == "ours")]
        texts += [width(plain(l), SUB if self.style != "note" else LABEL) for l in self.lines]
        self.w = max(texts) + (26 if self.style != "note" else 0)
        self.h = 20 + 19 * (1 + len(self.lines)) - (4 if self.lines else 0)

    def side(self, name, shift=0.0):
        """The middle of a side of the box, moved along the side by `shift` (a fraction of its length)."""
        x, y, w, h = self.x, self.y, self.w / 2, self.h / 2
        return {"top": (x + shift * 2 * w, y - h), "bottom": (x + shift * 2 * w, y + h),
                "left": (x - w, y + shift * 2 * h), "right": (x + w, y + shift * 2 * h)}[name]

    def svg(self):
        top = self.y - self.h / 2
        out = []
        if self.style != "note":
            s = NODES[self.style]
            out.append(f'<rect x="{self.x - self.w / 2:.1f}" y="{top:.1f}" width="{self.w:.1f}" height="{self.h:.1f}" '
                       f'rx="12" fill="{s["fill"]}" stroke="{s["stroke"]}" stroke-width="1.5"/>')
        colour = "#2e9b4f" if self.style == "note" else INK
        size = LABEL if self.style == "note" else TITLE
        weight = ' font-weight="700"' if self.style == "ours" else ""
        y = top + 10 + size
        out.append(f'<text x="{self.x:.1f}" y="{y:.1f}" font-size="{size}"{weight} fill="{colour}" '
                   f'text-anchor="middle">{runs(self.node["title"])}</text>')
        for line in self.lines:
            y += 15
            out.append(f'<text x="{self.x:.1f}" y="{y:.1f}" font-size="{SUB if self.style != "note" else LABEL}" '
                       f'fill="{colour if self.style == "note" else MUTED}" text-anchor="middle">{runs(line)}</text>')
        return "".join(out)


def edge_svg(edge, boxes, figure):
    a, b = boxes[edge["from"]], boxes[edge["to"]]
    style = STYLES[edge.get("style", "unverified")]
    shift = edge.get("shift", [0, 0])
    if edge.get("curve"):
        sa, sb = edge["sides"]
        p0, p3 = a.side(sa, shift[0]), b.side(sb, shift[1])
        normal = {"top": (0, -1), "bottom": (0, 1), "left": (-1, 0), "right": (1, 0)}
        d = edge.get("bend", 0.45 * ((p3[0] - p0[0]) ** 2 + (p3[1] - p0[1]) ** 2) ** 0.5)
        c1 = (p0[0] + d * normal[sa][0], p0[1] + d * normal[sa][1])
        c2 = (p3[0] + d * normal[sb][0], p3[1] + d * normal[sb][1])
        path = f"M{p0[0]:.1f} {p0[1]:.1f} C{c1[0]:.1f} {c1[1]:.1f} {c2[0]:.1f} {c2[1]:.1f} {p3[0]:.1f} {p3[1]:.1f}"
        points = [tuple((1 - t) ** 3 * p0[k] + 3 * t * (1 - t) ** 2 * c1[k] + 3 * t * t * (1 - t) * c2[k] + t ** 3 * p3[k]
                        for k in (0, 1)) for t in (i / 40 for i in range(41))]
    else:
        sa, sb = edge.get("sides", ["bottom", "top"] if b.y > a.y + 1 else ["right", "left"])
        p0, p3 = a.side(sa, shift[0]), b.side(sb, shift[1])
        path = f"M{p0[0]:.1f} {p0[1]:.1f} L{p3[0]:.1f} {p3[1]:.1f}"
        points = [(p0[0] + (p3[0] - p0[0]) * i / 40, p0[1] + (p3[1] - p0[1]) * i / 40) for i in range(41)]
    mid = points[20]
    dash = f' stroke-dasharray="{style["dash"]}"' if style["dash"] else ""
    arrow = f' marker-end="url(#{figure}-{edge.get("style", "unverified")})"' if style["arrow"] else ""
    out = [f'<path d="{path}" fill="none" stroke="{style["stroke"]}" stroke-width="{style["width"]}"{dash}{arrow}/>']
    label, rects = edge.get("label"), []
    if label:
        lines = label.split("\n")
        left = edge.get("side", "right") == "left"
        y = mid[1] + edge.get("dy", 0) - 7.5 * (len(lines) - 1) + 4.5
        # Beside the edge over the label's whole height, so that a slanted edge does not cross it.
        near = [p[0] for p in points if y - 14 <= p[1] <= y + 15 * (len(lines) - 1) + 7] or [mid[0]]
        x = (min(near) - 9 if left else max(near) + 9) + edge.get("dx", 0)
        for i, line in enumerate(lines):
            out.append(f'<text x="{x:.1f}" y="{y + 15 * i:.1f}" font-size="{LABEL}" fill="{INK}" '
                       f'text-anchor="{"end" if left else "start"}">{runs(line)}</text>')
        w = max(width(plain(l), LABEL, "**" in l) for l in lines)
        rects.append((x - w if left else x, y - 11, x if left else x + w, y + 15 * (len(lines) - 1) + 4))
    return "".join(out), points, rects


def overlaps(title, frame, boxes, edges):
    """What collides in a panel, by the estimated text widths: boxes and labels with each other or outside the
    panel, and edges that cross a box or a label other than their own."""
    pad = 3
    rect = lambda b: (b.x - b.w / 2, b.y - b.h / 2, b.x + b.w / 2, b.y + b.h / 2)
    meet = lambda r, s: r[0] < s[2] and s[0] < r[2] and r[1] < s[3] and s[1] < r[3]
    inside = lambda p, r: r[0] - pad < p[0] < r[2] + pad and r[1] - pad < p[1] < r[3] + pad
    things = [(f"box {k}", rect(b)) for k, b in boxes.items()]
    things += [(f"label of {e['from']}->{e['to']}", r) for e, _, _, rs in edges for r in rs]
    problems = []
    for i, (a, r) in enumerate(things):
        if not (frame[0] <= r[0] and r[2] <= frame[2] and frame[1] <= r[1] and r[3] <= frame[3]):
            problems.append(f"{title}: {a} leaves the panel")
        problems += [f"{title}: {a} meets {b}" for b, s in things[i + 1:] if meet(r, s)]
    for e, _, points, _ in edges:
        own = {f"box {e['from']}", f"box {e['to']}"}
        for name, r in things:
            if name not in own and any(inside(p, r) for p in points):
                problems.append(f"{title}: the edge {e['from']}->{e['to']} crosses {name}")
    return problems


def render(spec):
    """The SVG of a figure spec (see the module docstring), and the collisions `overlaps` finds in it."""
    name, panels = spec["name"], spec["panels"]
    total_w = 2 * MARGIN + len(panels) * PANEL_W + (len(panels) - 1) * GAP
    rows = max(n["at"][1] for p in panels for n in p["nodes"])
    panel_h = TOP + rows * ROW + 58
    legend_y = MARGIN + panel_h + 36
    total_h = legend_y + 24
    defs = "".join(
        f'<marker id="{name}-{k}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="5.5" markerHeight="5.5" '
        f'orient="auto-start-reverse"><path d="M0 0 L10 5 L0 10 z" fill="{s["stroke"]}"/></marker>'
        for k, s in STYLES.items() if s["arrow"])
    body, problems = [], []
    for i, panel in enumerate(panels):
        x0 = MARGIN + i * (PANEL_W + GAP)
        border = "#2f6f5e" if panel.get("ours") else "#9aa5b1"
        body.append(f'<rect x="{x0}" y="{MARGIN}" width="{PANEL_W}" height="{panel_h}" rx="16" fill="none" '
                    f'stroke="{border}" stroke-width="1.5"/>')
        body.append(f'<text x="{x0 + PANEL_W / 2}" y="{MARGIN + 34}" font-size="20" font-weight="700" fill="{INK}" '
                    f'text-anchor="middle">{escape(panel["title"])}</text>')
        boxes = {n["id"]: Box(n, x0) for n in panel["nodes"]}
        edges = [(e, *edge_svg(e, boxes, name)) for e in panel["edges"]]
        body += [svg for _, svg, _, _ in edges]
        body += [b.svg() for b in boxes.values()]
        problems += overlaps(panel["title"], (x0, MARGIN, x0 + PANEL_W, MARGIN + panel_h), boxes, edges)
    x = MARGIN + 14
    for item in spec["legend"]:
        s = STYLES[item["style"]]
        dash = f' stroke-dasharray="{s["dash"]}"' if s["dash"] else ""
        body.append(f'<line x1="{x}" y1="{legend_y - 4}" x2="{x + 26}" y2="{legend_y - 4}" stroke="{s["stroke"]}" '
                    f'stroke-width="{s["width"]}"{dash}/>')
        body.append(f'<text x="{x + 34}" y="{legend_y}" font-size="13" fill="{MUTED}">{escape(item["label"])}</text>')
        x += 34 + width(item["label"], 13) + 30
    title, desc = escape(spec["title"]), escape(spec["description"])
    return (f'<svg class="diagram" xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {total_w} {total_h:.0f}" '
            f'role="img" aria-labelledby="{name}-title {name}-desc" font-family="{FONT}">'
            f'<title id="{name}-title">{title}</title><desc id="{name}-desc">{desc}</desc>'
            f'<defs>{defs}</defs>{"".join(body)}</svg>'), problems


def load(path):
    with open(path, encoding="utf-8") as stream:
        return json.load(stream)


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        svg, problems = render(load(arg))
        print("\n".join(problems), file=sys.stderr)
        print(svg)
