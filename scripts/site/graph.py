"""The dependency graph of the module groups, drawn as SVG from the census.

An arrow goes from a group to the (at most two) other groups that its red and conditional entries call most (the
modules of their `otherModuleCalls`), so a group waits on the groups it points to. The groups are laid out in
layers, each above the groups it waits on, with at most `WIDTH` groups a layer. The arrows into one group that pass
several layers share one line down to it, whose width grows with the number of arrows it carries. The order of each
layer is chosen to cross few lines (barycenters). Groups with no arrow are not drawn; `svg` returns them.
"""

from collections import Counter, defaultdict
from html import escape
import math

from model import COLUMNS, COLUMN_TITLES

WIDTH, NODE_H, LAYER_GAP, GAP, TRUNK, MARGIN = 6, 40, 82, 14, 4, 6
COLOURS = {"green": "#2f8a5e", "initializers": "#687ac0", "assumed": "#8cc5a3", "conditional": "#d9a23a", "red": "#c4483c",
           "unmeasured": "#c9d1d8"}
FONT = "CL Sans, Noto Sans, Helvetica, Arial, sans-serif"


def edges(census, top=2):
    """(group, group it waits on, number of calls), at most `top` a group, the most called first."""
    weight = defaultdict(Counter)
    for r in census.rows:
        if r.now in ("red", "conditional"):
            g = census.group_of.get(r.module)
            for m in r.calls:
                h = census.group_of.get(m)
                if g and h and h != g:
                    weight[g][h] += 1
    return [(g, h, n) for g in sorted(weight)
            for h, n in sorted(weight[g].items(), key=lambda kv: (-kv[1], kv[0]))[:top]]


def text_width(text, size, bold=False):
    """An estimate of the width of a line of text, enough to size the boxes."""
    narrow = set("il.,:;'|!()[] Ifjrt/")
    return sum(0.3 if c in narrow else 0.58 for c in text) * size * (1.07 if bold else 1)


def label(census, g):
    f = census.facts
    total = f[f"g:{g}:names"]
    return f"{100 * f[f'g:{g}:green'] / total:.0f}% green of {total:,}"


def layers(nodes, arrows):
    """The layer of each node, counted from the bottom: above every node it waits on, at most WIDTH nodes a layer.
    A cycle is broken at the arrow that closes it in a depth-first search; that arrow is drawn upward."""
    succ = defaultdict(list)
    for g, h, _ in arrows:
        succ[g].append(h)
    back, state = set(), {}

    def visit(u):
        state[u] = 1
        for v in sorted(succ[u]):
            if state.get(v) == 1:
                back.add((u, v))
            elif v not in state:
                visit(v)
        state[u] = 2

    for u in sorted(nodes):
        if u not in state:
            visit(u)
    below = defaultdict(set)
    for g, h, _ in arrows:
        if (g, h) in back:
            below[h].add(g)
        else:
            below[g].add(h)
    layer, count = {}, Counter()
    while len(layer) < len(nodes):
        ready = sorted(u for u in nodes if u not in layer and below[u] <= set(layer))
        for u in ready:
            low = 1 + max((layer[v] for v in below[u]), default=-1)
            while count[low] >= WIDTH:
                low += 1
            layer[u], count[low] = low, count[low] + 1
    return layer, back


def place(row, want, w, right):
    """Positions for the items of a layer in order, as near `want` as keeps the gaps, between 0 and `right`."""
    pos = list(want)
    for i, it in enumerate(row):
        low = w(it) / 2 if i == 0 else pos[i - 1] + (w(row[i - 1]) + w(it)) / 2 + GAP
        pos[i] = max(pos[i], low)
    for i in range(len(row) - 1, -1, -1):
        high = right - w(row[i]) / 2 if i == len(row) - 1 else pos[i + 1] - (w(row[i + 1]) + w(row[i])) / 2 - GAP
        pos[i] = min(pos[i], high)
    return pos


class Layout:
    """Items are ("n", group) for a group and ("d", target, layer) for the point where the shared line to
    `target` crosses a layer; links join items of consecutive layers, the upper one first."""

    def __init__(self, census, arrows):
        self.census, self.arrows = census, arrows
        self.nodes = sorted({g for g, _, _ in arrows} | {h for _, h, _ in arrows})
        layer, self.back = layers(self.nodes, arrows)
        self.top = max(layer.values())
        self.layer = {("n", u): layer[u] for u in self.nodes}
        self.chains = []
        for i, (g, h, _) in enumerate(arrows):
            upward = (g, h) in self.back
            a, b = (("n", h), ("n", g)) if upward else (("n", g), ("n", h))
            # An upward arrow keeps its own points; the downward arrows into a group share theirs.
            key = f"#{i}" if upward else h
            chain = [a] + [("d", key, l) for l in range(self.layer[a] - 1, self.layer[b], -1)] + [b]
            for it in chain[1:-1]:
                self.layer[it] = it[2]
            self.chains.append(chain)
        self.carried = Counter(link for chain in self.chains for link in set(zip(chain, chain[1:])))
        self.up, self.down = defaultdict(list), defaultdict(list)
        for a, b in self.carried:
            self.down[a].append(b)
            self.up[b].append(a)
        self.size = {("n", u): max(text_width(u, 11.5, True), text_width(label(census, u), 10.5)) + 14
                     for u in self.nodes}
        self.order = self._order()
        self.right = max(sum(self.w(it) for it in row) + GAP * (len(row) - 1) for row in self.order.values())
        self.x = self._place()
        self.y = {it: MARGIN + (self.top - l) * LAYER_GAP + NODE_H / 2 for it, l in self.layer.items()}

    def w(self, it):
        return self.size.get(it, TRUNK)

    def crossings(self, order):
        pos = {it: i for row in order.values() for i, it in enumerate(row)}
        total = 0
        by_layer = defaultdict(list)
        for a, b in self.carried:
            by_layer[self.layer[a]].append((pos[a], pos[b]))
        for pairs in by_layer.values():
            total += sum((a - c) * (b - d) < 0 for i, (a, b) in enumerate(pairs) for c, d in pairs[i + 1:])
        return total

    def _order(self):
        order = defaultdict(list)
        for it in sorted(self.layer, key=lambda it: (it[0], str(it[1]), str(it[2:]))):
            order[self.layer[it]].append(it)
        best, least = {l: list(r) for l, r in order.items()}, self.crossings(order)
        for sweep in range(24):
            downward = sweep % 2 == 0
            for l in (range(self.top - 1, -1, -1) if downward else range(1, self.top + 1)):
                ref = {it: i for i, it in enumerate(order[l + 1 if downward else l - 1])}
                near = self.up if downward else self.down
                row = order[l]
                mean = {it: sum(ref[v] for v in near[it]) / len(near[it]) if near[it] else row.index(it)
                        for it in row}
                row.sort(key=lambda it: mean[it])
            count = self.crossings(order)
            if count < least:
                best, least = {l: list(r) for l, r in order.items()}, count
        return best

    def _place(self):
        x = {}
        for row in self.order.values():
            used = sum(self.w(it) for it in row) + GAP * (len(row) - 1)
            cursor = (self.right - used) / 2
            for it in row:
                x[it] = cursor + self.w(it) / 2
                cursor += self.w(it) + GAP
        for sweep in range(16):
            near = (self.up, self.down, None)[sweep % 3]
            rows = sorted(self.order, reverse=near is not self.down)
            for l in rows:
                row = self.order[l]
                want = []
                for it in row:
                    nb = self.up[it] + self.down[it] if near is None else near[it]
                    want.append(sum(x[v] for v in nb) / len(nb) if nb else x[it])
                for it, p in zip(row, place(row, want, self.w, self.right)):
                    x[it] = p
        return {it: p + MARGIN for it, p in x.items()}


def svg(census):
    """The graph as inline SVG, the arrows as TSV, the arrows, and the groups with no arrow."""
    arrows = edges(census)
    rest = sorted(set(census.groups) - {g for a in arrows for g in a[:2]})
    if not arrows:
        return "", "group\twaits on\tcalls\n", arrows, rest
    lay = Layout(census, arrows)
    x, y, w = lay.x, lay.y, lay.w
    # The ends of the lines on the boxes, spread over the side in the order of the other ends.
    ends = defaultdict(list)
    for a, b in lay.carried:
        if a[0] == "n":
            ends[a].append((x[b], b))
        if b[0] == "n":
            ends[b].append((x[a], a))
    at = {}
    for it, others in ends.items():
        others.sort()
        span = 0.6 * w(it)
        for k, (_, other) in enumerate(others):
            dx = (k + 0.5) / len(others) * span - span / 2 if len(others) > 1 else 0
            below = y[other] > y[it]
            at[(it, other)] = (x[it] + dx, y[it] + (NODE_H / 2 if below else -NODE_H / 2))
    point = lambda it, other: at[(it, other)] if it[0] == "n" else (x[it], y[it])
    out = []
    names = {i: f"{g} waits on {h} ({n:,} calls)" for i, (g, h, n) in enumerate(arrows)}
    for (a, b), n in sorted(lay.carried.items(), key=lambda kv: (str(kv[0][0]), str(kv[0][1]))):
        # Straight down through the layers, so that only the curve between two layers turns, where no box is.
        (ax, ay), (bx, by) = point(a, b), point(b, a)
        ay2, by2 = y[a] + NODE_H / 2, y[b] - NODE_H / 2
        m = (by2 - ay2) / 2
        d = (f"M{ax:.1f} {ay:.1f}" + (f" L{ax:.1f} {ay2:.1f}" if ay2 != ay else "")
             + f" C{ax:.1f} {ay2 + m:.1f} {bx:.1f} {by2 - m:.1f} {bx:.1f} {by2:.1f}"
             + (f" L{bx:.1f} {by:.1f}" if by2 != by else ""))
        users = [i for i, chain in enumerate(lay.chains) if (a, b) in zip(chain, chain[1:])]
        title = "; ".join(names[i] for i in users)
        # The head is where a line meets the group an arrow points to: the lower end, or the upper end of an
        # upward arrow.
        upward = [arrows[i][:2] in lay.back for i in users]
        marker = "".join(f' marker-{side}="url(#dep-arrow)"' for side, there in
                         (("start", any(u and lay.chains[i][0] == a for i, u in zip(users, upward))),
                          ("end", any(not u and lay.chains[i][-1] == b for i, u in zip(users, upward)))) if there)
        out.append(f'<path d="{d}" fill="none" stroke="#a9b3bc" stroke-width="{1.1 + 0.55 * math.log2(n):.2f}"'
                   f'{marker}><title>{escape(title)}</title></path>')
    f = census.facts
    for g in lay.nodes:
        it = ("n", g)
        bw, x0, y0 = w(it), x[it] - w(it) / 2, y[it] - NODE_H / 2
        total = f[f"g:{g}:names"]
        said = ", ".join(f"{f[f'g:{g}:{c}']:,} {COLUMN_TITLES[c].lower()}" for c, _ in COLUMNS if f[f"g:{g}:{c}"])
        bar, bx = [], x0 + 1
        for c, _ in COLUMNS:
            part = (bw - 2) * f[f"g:{g}:{c}"] / total
            if part > 0:
                bar.append(f'<rect x="{bx:.1f}" y="{y0 + NODE_H - 7:.1f}" width="{part:.1f}" height="6" '
                           f'fill="{COLOURS[c]}"/>')
                bx += part
        out.append(f'<a href="progress-{escape(g)}.html"><title>{escape(g)}: {total:,} names, {said}</title>'
                   f'<rect x="{x0:.1f}" y="{y0:.1f}" width="{bw:.1f}" height="{NODE_H}" rx="4" fill="#fff" '
                   f'stroke="#c9d1d8"/>{"".join(bar)}'
                   f'<text x="{x0 + 7:.1f}" y="{y0 + 14:.1f}" font-size="11.5" font-weight="700" fill="#1d2730">'
                   f'{escape(g)}</text><text x="{x0 + 7:.1f}" y="{y0 + 27:.1f}" font-size="10.5" fill="#59646f">'
                   f'{escape(label(census, g))}</text></a>')
    width = lay.right + 2 * MARGIN
    height = 2 * MARGIN + lay.top * LAYER_GAP + NODE_H
    title = ("The module groups of Init and Std, each above the groups it waits on: an arrow goes to the (at most "
             "two) groups that its red and conditional entries call most")
    head = (f'<svg class="depgraph" xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width:.0f} {height:.0f}" '
            f'font-family="{FONT}" role="img" aria-labelledby="depgraph-title"><title id="depgraph-title">'
            f'{escape(title)}</title><defs><marker id="dep-arrow" viewBox="0 0 10 10" refX="9" refY="5" '
            f'markerWidth="7" markerHeight="7" markerUnits="userSpaceOnUse" orient="auto-start-reverse">'
            f'<path d="M0 0 L10 5 L0 10 z" fill="#8f9aa5"/></marker></defs>')
    tsv = "group\twaits on\tcalls\n" + "".join(f"{g}\t{h}\t{n}\n" for g, h, n in arrows)
    return head + "".join(out) + "</svg>", tsv, arrows, rest
