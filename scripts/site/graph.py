"""The dependency graph of the module groups, drawn as SVG from the census.

Every distinct pair of groups with a recorded call from an eligible entry has an
arrow. Each arrow is a continuous path from the caller to the callee, even where several
paths share a line between layers. This lets a reader highlight a group's incoming and
outgoing calls independently. Groups with neither appear together below the connected graph.
"""

from collections import Counter, defaultdict
from html import escape
import json
import math

from layout import report_page
from model import COLUMNS, COLUMN_TITLES

WIDTH, NODE_H, LAYER_GAP, GAP, TRUNK, MARGIN = 5, 56, 106, 15, 5, 18
COLOURS = {"green": "#2f8a5e", "initializers": "#687ac0", "assumed": "#8cc5a3", "conditional": "#d9a23a", "red": "#c4483c",
           "unmeasured": "#c9d1d8"}
FONT = "CL Sans, Noto Sans, Helvetica, Arial, sans-serif"


def edges(census, *, open_only=False, modules=False):
    """Count each destination module once per caller, optionally grouping the endpoints."""
    group = ({m: m for m in census.group_of} if modules else census.group_of)
    weight = defaultdict(Counter)
    for r in census.rows:
        if open_only and r.now not in ("red", "conditional"):
            continue
        g = group.get(r.module)
        for m in dict.fromkeys(r.calls):
            h = group.get(m)
            if g and h and h != g:
                weight[g][h] += 1
    return [(g, h, n) for g in sorted(weight)
            for h, n in sorted(weight[g].items(), key=lambda kv: (-kv[1], kv[0]))]


def text_width(text, size, bold=False):
    """An estimate of the width of a line of text, enough to size the boxes."""
    narrow = set("il.,:;'|!()[] Ifjrt/")
    return sum(0.3 if c in narrow else 0.58 for c in text) * size * (1.07 if bold else 1)


def label(census, g):
    f = census.facts
    total = f[f"g:{g}:names"]
    return f"{f[f'g:{g}:green']:,} / {total:,} green"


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
        self.nodes = sorted(census.groups)
        connected = {node for g, h, _ in arrows for node in (g, h)}
        self.rest = sorted(set(self.nodes) - connected)
        layer, self.back = layers(connected, arrows)
        # Append the disconnected groups in alphabetical order, even for an edgeless census.
        extra = math.ceil(len(self.rest) / WIDTH)
        layer = {g: level + extra for g, level in layer.items()}
        layer.update({g: extra - 1 - i // WIDTH for i, g in enumerate(self.rest)})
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
        self.carried = Counter(link for chain in self.chains for link in zip(chain, chain[1:]))
        self.up, self.down = defaultdict(list), defaultdict(list)
        for a, b in self.carried:
            self.down[a].append(b)
            self.up[b].append(a)
        self.size = {("n", u): max(text_width(u, 14, True), text_width(label(census, u), 13)) + 37
                     for u in self.nodes}
        self.order = self._order()
        self.right = max(sum(self.w(it) for it in row) + GAP * (len(row) - 1) for row in self.order.values())
        self.x = self._place()
        # Start on the left so that narrow screens show groups even without JavaScript.
        if self.x[self.order[self.top][0]] > self.right / 2 + MARGIN:
            for level in range(extra, self.top + 1):
                self.order[level].reverse()
        self.x = self._place(anchor=True)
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

    def _place(self, anchor=False):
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
                if anchor:
                    for i, it in enumerate(row):
                        want[i] = 0
                        if it[0] == "n":
                            break
                for it, p in zip(row, place(row, want, self.w, self.right)):
                    x[it] = p
        return {it: p + MARGIN for it, p in x.items()}


def endpoints(lay):
    """Spread the ends of paths over the top and bottom edges of each box."""
    ends = defaultdict(list)
    for a, b in lay.carried:
        if a[0] == "n":
            ends[a, 1].append((lay.x[b], b))
        if b[0] == "n":
            ends[b, -1].append((lay.x[a], a))
    at = {}
    for (node, side), others in ends.items():
        span = 0.78 * lay.w(node)
        for k, (_, other) in enumerate(sorted(others)):
            dx = ((k + 0.5) / len(others) - 0.5) * span
            at[node, other] = (lay.x[node] + dx, lay.y[node] + side * NODE_H / 2)
    return at


def route(lay, at, chain):
    """One path per directed edge. Bend only in the gaps so no line crosses a box."""
    x, y = at[chain[0], chain[1]]
    # Opposite calls between adjacent boxes need distinct strokes even when both are highlighted.
    a, b = chain[0], chain[-1]
    offset = 0
    if len(chain) == 2 and lay.carried[a, b] + lay.carried[b, a] > 1:
        offset = 3 if lay.y[b] > lay.y[a] else -3
    steps = [f"M{x + offset:.1f} {y:.1f}"]
    for a, b in zip(chain, chain[1:]):
        side = 1 if lay.y[b] > lay.y[a] else -1
        ax = at[a, b][0] + offset if a[0] == "n" else lay.x[a]
        bx = at[b, a][0] + offset if b[0] == "n" else lay.x[b]
        mid = (lay.y[a] + lay.y[b]) / 2
        if a[0] != "n":
            steps.append(f"L{ax:.1f} {lay.y[a] + side * NODE_H / 2:.1f}")
        steps.append(f"C{ax:.1f} {mid:.1f} {bx:.1f} {mid:.1f} {bx:.1f} {lay.y[b] - side * NODE_H / 2:.1f}")
    return " ".join(steps)


def node_svg(census, lay, group):
    key = ("n", group)
    width = lay.w(key)
    x, y = lay.x[key] - width / 2, lay.y[key] - NODE_H / 2
    facts = census.facts
    total = facts[f"g:{group}:names"]
    said, bars = [], []
    before = 0
    for c, _ in COLUMNS:
        n = facts[f"g:{group}:{c}"]
        if n:
            said.append(f"{n:,} {COLUMN_TITLES[c].lower()}")
            start = x + 1 + (width - 2) * before / total
            part = (width - 2) * n / total
            bars.append(f'<rect x="{start:.1f}" y="{y + NODE_H - 8:.1f}" width="{part:.1f}" height="6" '
                        f'data-category="{c}" fill="{COLOURS[c]}"/>')
            before += n
    isolated = ' stroke-dasharray="5 3"' if group in lay.rest else ""
    name = escape(group)
    title = f"{name}: {total:,} names, {escape(', '.join(said))}"
    return (f'<a href="{report_page(group)}" data-group="{name}"><title>{title}</title>'
            f'<rect x="{x:.1f}" y="{y:.1f}" width="{width:.1f}" height="{NODE_H}" rx="6" fill="#fff" '
            f'stroke="#92a8b0"{isolated}/>{"".join(bars)}'
            f'<text x="{x + 10:.1f}" y="{y + 20:.1f}" font-size="14" font-weight="700" fill="#183137">'
            f'{name}</text><text x="{x + 10:.1f}" y="{y + 39:.1f}" font-size="13" fill="#415d66">'
            f'{escape(label(census, group))}</text></a>')


def svg(census):
    """The complete graph, its edge list as TSV, those edges, and the disconnected groups."""
    arrows = edges(census)
    unresolved = {(g, h): n for g, h, n in edges(census, open_only=True)}
    tsv = "group\twaits on\tcalls\n" + "".join(f"{g}\t{h}\t{n}\n" for g, h, n in arrows)
    if not census.groups:
        return "", tsv, arrows, []
    lay = Layout(census, arrows)
    at = endpoints(lay)
    width = math.ceil(lay.right + 2 * MARGIN)
    height = 2 * MARGIN + lay.top * LAYER_GAP + NODE_H
    title = f"{len(lay.nodes):,} module groups and {len(arrows):,} connections"
    out = [f'<svg class="depgraph" xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" '
           f'style="width:{width}px" font-family="{FONT}" role="group" aria-labelledby="depgraph-title">'
           f'<title id="depgraph-title">{title}</title><defs>']
    for suffix, color in (("", "#647e88"), ("-from", "#09644e"), ("-to", "#2458a2")):
        out.append(f'<marker id="dep-arrow{suffix}" viewBox="0 0 10 10" refX="9" refY="5" '
                   'markerWidth="9" markerHeight="9" markerUnits="userSpaceOnUse" orient="auto">'
                   f'<path d="M0 0 L10 5 L0 10 z" fill="{color}"/></marker>')
    out.append('</defs><g class="dep-edges">')
    for (g, h, n), chain in zip(arrows, lay.chains):
        if (g, h) in lay.back:
            chain = list(reversed(chain))
        k = unresolved.get((g, h), 0)
        title = f"{g} → {h} ({n:,} total, {k:,} from red or conditional functions)"
        out.append(f'<path d="{route(lay, at, chain)}" fill="none" stroke="#94a9b1" stroke-width="1.5" '
                   f'marker-end="url(#dep-arrow)" data-from="{escape(g)}" data-to="{escape(h)}" '
                   f'data-calls="{n}" data-open="{k}">'
                   f'<title>{escape(title)}</title></path>')
    out.append('</g>')
    out.extend(node_svg(census, lay, group) for group in lay.nodes)
    return "".join(out) + "</svg>", tsv, arrows, lay.rest


def index(census, arrows):
    """An accessible, linked text view for readers who prefer a list to the drawing."""
    by_group = defaultdict(list)
    unresolved = {(g, h): n for g, h, n in edges(census, open_only=True)}
    for g, h, n in arrows:
        by_group[g].append((h, n))

    def link(g):
        return f'<a href="{report_page(g)}">{escape(g)}</a>'

    rows = []
    for g in sorted(census.groups):
        rows.append(f"<strong>{link(g)}</strong>")
        for h, n in by_group[g]:
            rows.append(f"  → {link(h)} ({n:,} total, {unresolved.get((g, h), 0):,} from red or conditional)")
        if not by_group[g]:
            rows.append("  No outgoing calls listed")
    return ('<details class="dep-index" id="call-list"><summary>All groups and calls as text</summary>'
            '<p>Each group lists its destinations, the total calls recorded and how many come from '
            'red or conditional functions. This view always shows both counts.</p>'
            '<pre tabindex="0" aria-label="Calls by group">' + "\n".join(rows) + "</pre></details>")


def module_data(census):
    """An adjacency list in module order. Keep calls within a group and isolated modules."""
    positions = {m: i for i, m in enumerate(sorted(census.group_of))}
    pending = {(m, dest): n for m, dest, n in edges(census, open_only=True, modules=True)}
    calls = defaultdict(list)
    for m, dest, n in edges(census, modules=True):
        calls[m].append([positions[dest], n, pending.get((m, dest), 0)])
    data = [[m, census.group_of[m], calls[m]] for m in positions]
    return escape(json.dumps(data, separators=(",", ":")))


def panel(drawing, *, detail=None):
    """Keep the SVG links and index available without JavaScript. Reveal controls on startup."""
    if not drawing:
        return "<p>This census has no eligible groups.</p>"
    choice = '<label for="dep-search">Find a group</label>'
    if detail:
        choice = (f'<select id="dep-mode" aria-label="Find by" data-modules="{module_data(detail)}">'
                  '<option value="group">Group</option><option value="module">Module</option></select>')
    return f"""<div class="call-map">
<div class="dep-controls" hidden>
<div class="dep-find">
{choice}
<input type="search" id="dep-search" aria-label="Find in graph" list="dep-names" placeholder="Try Init.Data" autocomplete="off"
       spellcheck="false" aria-controls="dep-view" aria-describedby="dep-status">
<datalist id="dep-names"></datalist>
<button type="button" data-action="clear">Clear</button>
</div>
<div class="dep-zoom" role="group" aria-label="Graph zoom">
<button type="button" data-action="out" aria-label="Zoom out">−</button>
<output aria-label="Zoom"></output>
<button type="button" data-action="in" aria-label="Zoom in">+</button>
<button type="button" data-action="width">Fit width</button>
<button type="button" data-action="fit">Fit all</button>
</div>
<div class="dep-options">
<label><input id="dep-filter" type="checkbox"> Only red or conditional callers</label>
<span class="dep-totals" role="status"></span>
</div>
</div>
<p id="dep-status" role="status">Follow a box to its group report. Scroll to see the entire graph.</p>
<div id="dep-view" class="graphwrap" tabindex="0" role="region" aria-label="Module groups and calls">
{drawing}
</div>
<div class="dep-info" id="dep-details" tabindex="-1" hidden></div>
</div>"""
