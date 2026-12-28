"""Static Lean reference, import links and a local search index for the documentation."""

from collections import defaultdict
import hashlib
from html import unescape
import json
import re
from urllib.parse import quote

from layout import esc, module_file, write_page
from model import SHORT

WORD = re.compile(r"(?<![\w.])[\w][\w'!?]*(?:\.[\w][\w'!?]*)*")
KINDS = ("theorem", "def", "inductive", "structure", "constructor", "field", "class",
         "instance", "opaque", "axiom", "quot")
GUIDES = [
    ("Get started with a Lean project", "start.html", "lake import setup"),
    ("#certilean", "start.html#function", "Infoview proof levels axioms blockers"),
    ("certilean", "start.html#function", "certify a Lean function"),
    ("certified_decide", "index.html#applications", "replace native_decide on a closed proposition"),
    ("certified_decide +fast", "index.html#applications", "direct and symbolic evaluation"),
    ("certified_run", "start.html#retry", "apply a return value certificate"),
    ("certilean_everywhere", "start.html#callbacks", "compose callback certificates for higher-order programs"),
    ("Prove a property of C", "start.html#flags", "xor mask bit operations certified_run"),
    ("How it works", "how.html", "compiler impure LCNF Clight"),
    ("Coverage", "progress.html", "census green red conditional assumptions"),
    ("Dependency graph", "graph.html", "calls between Init and Std groups"),
    ("Lean source to C", "source.html", "source proofs"),
    ("Assembly", "assembly.html", "CompCert4Lean x86-64"),
    ("Compare projects", "compare.html", "CertiRocq"),
    ("Contribute", "roadmap.html", "roadmap open problems"),
]


def module_page(name):
    return "api/" + module_file(name)


def anchor(name):
    """Preserve Lean names in fragment links, including escaped identifiers."""
    return "d-" + re.sub(r"[%\s]", lambda m: quote(m[0], safe=""), name)


def href(module, name):
    return module_page(module) + "#" + quote(anchor(name))


def module_link(name, label=None):
    return f'<a href="{esc(module_page(name))}"><code>{esc(label or name)}</code></a>'


def imports(names, internal):
    return "".join("<li>" + (module_link(m) if m in internal else f"<code>{esc(m)}</code>") + "</li>"
                   for m in names)


def family(module):
    parts = module.split(".")
    return ".".join(parts[:2]) if parts[0] == "CertiLean" else parts[0]


def write_json(path, data):
    raw = json.dumps(data, separators=(",", ":"), ensure_ascii=False).encode()
    path.write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


def generated(entry):
    kind, name, _, doc, lo, _ = entry
    return not (lo or doc or kind in ("constructor", "field") or ".certified." in name)


class Reference:
    def __init__(self, modules):
        self.modules = modules
        self.users = defaultdict(set)
        self.target = {}
        self.index = []
        self.families = defaultdict(list)
        for i, (m, data) in enumerate(sorted(modules.items())):
            self.families[family(m)].append(m)
            for target in set(data["imports"]) & modules.keys():
                self.users[target].add(m)
            data["entries"].sort(key=lambda e: (generated(e), e[4] or 10**10, e[1]))
            seen = set()
            for entry in data["entries"]:
                kind, name, sig, doc, lo, hi = entry
                if not sig or kind not in KINDS or name in seen:
                    raise ValueError(f"invalid declaration {name} in {m}")
                seen.add(name)
                path = href(m, name)
                # Different packages can export the same name. A bare reference is
                # unambiguous only if exactly one module owns it.
                self.target[name] = path if name not in self.target else None
                self.index.append([name, kind, i])

    def signature(self, text, decl):
        chunks, start = [], 0
        for match in WORD.finditer(text):
            token = match[0]
            target = self.target.get(token)
            if target and token != decl:
                chunks.extend((esc(text[start:match.start()]), f'<a href="{esc(target)}">{esc(token)}</a>'))
                start = match.end()
        chunks.append(esc(text[start:]))
        return "".join(chunks)

    def inline(self, text):
        """Render code spans and cross-references, treating all other doc text literally."""
        pieces = []
        for token in re.split(r"(\x60[^\x60\n]+\x60)", text):
            if len(token) > 1 and token[0] == token[-1] == chr(96):
                name = token[1:-1]
                code = "<code>" + esc(name) + "</code>"
                target = self.target.get(name)
                if name in self.modules:
                    target = module_page(name)
                pieces.append(f'<a href="{esc(target)}">{code}</a>' if target else code)
            else:
                pieces.append(esc(token))
        return "".join(pieces)

    def doc(self, text):
        paragraphs = []
        for i, part in enumerate(text.strip().split(chr(96) * 3)):
            if i % 2:
                paragraphs.append(f'<pre><code>{esc(part.removeprefix("lean" + chr(10)).strip())}</code></pre>')
            else:
                for p in re.split(r"\n[ \t]*\n", part.strip()):
                    if p.startswith("#"):
                        paragraphs.append(f'<h3>{self.inline(p.lstrip("# "))}</h3>')
                    elif p:
                        paragraphs.append(f'<p>{self.inline(p)}</p>')
        return '<div class="lean-doc">' + "".join(paragraphs) + '</div>'

    def directory(self):
        entries = []
        for label, names in self.families.items():
            links = imports(names, self.modules)
            entries.append(f'<details class="api-family" id="{esc(label)}">'
                           f'<summary><code>{esc(label)}</code> <span><code>{len(names):,}</code></span></summary>'
                           f'<ul>{links}</ul></details>')
        key = (("CertiLean.Tactic.Decide", "Decisions"), ("CertiLean.Tactic.Run", "Return values"),
               ("CertiLeanExamples.Retry", "HTTP example"), ("CertiLean.Tactic.Axioms", "Axiom audit"),
               ("CertiLean.CompCert.V318.Clight", "Clight"), ("CertiLeanCertify.Main", "Command line"))
        links = "".join(f'<a class="btn" href="{module_page(m)}">{label}</a>' for m, label in key
                        if m in self.modules)
        return f"""<h1 class="page-title">Lean API</h1>
<p class="page-sub">Read a declaration, follow the types in its signature or jump to the proof on GitHub.</p>
<p>Lean reported <code>{len(self.index):,}</code> declarations across <code>{len(self.modules):,}</code> modules.
Each module links to its direct imports and to the other modules here that import it.
<a href="imports.tsv">Download the import graph</a>.</p>
<div class="buttons">{links}</div>
<h2>Browse by module</h2>
<label class="api-filter" hidden>Filter modules
<input type="search" spellcheck="false" placeholder="Try Closure, Float or EmitC"></label>
<p class="api-feedback" role="status"></p>
<div class="api-list">{"".join(entries)}</div>"""

    def declaration(self, entry, src):
        kind, name, sig, doc, lo, hi = entry
        line = f"#L{lo}-L{hi}" if lo and hi and hi > lo else (f"#L{lo}" if lo else "")
        key = esc(anchor(name))
        body = self.doc(doc) if doc else ""
        source = "Source" if line else "File"
        title = self.signature(sig, name)
        return (f'<article id="{key}" class="decl" data-kind="{kind}"><h2><span>{kind}</span>'
                f'<a class="decl-name" href="#{quote(anchor(name))}"><code>{esc(name)}</code></a>'
                f'<a class="api-src" href="{esc(src + line)}">{source} ↗</a></h2>{body}'
                f'<pre class="type"><code>{title}</code></pre></article>')

    def page(self, site, name):
        data = self.modules[name]
        entries = data["entries"]
        source = site.blob(data["path"])
        docs = "".join(self.doc(text) for text in data["docs"] if text.strip())
        edges = []
        for label, names in (("Imports", sorted(set(data["imports"]))),
                             ("Imported by", sorted(self.users[name]))):
            if names:
                edges.append(f'<details><summary>{label} <code>{len(names):,}</code></summary>'
                             f'<ul>{imports(names, self.modules)}</ul></details>')
        toc = []
        primary, extra = [], []
        for entry in entries:
            group = extra if generated(entry) else primary
            group.append(self.declaration(entry, source))
            if group is primary:
                label = entry[1].removeprefix("CertiLean.")
                toc.append(f'<li><a href="#{quote(anchor(entry[1]))}">{esc(label)}</a></li>')
        if extra:
            primary.append(f'<details class="api-generated"><summary>Generated declarations '
                           f'<code>{len(extra):,}</code></summary>{"".join(extra)}</details>')
        if not entries:
            primary.append('<p>This module exports its imports without declaring a public name of its own.</p>')
        directory = esc(family(name))
        aside = (f'<details class="api-toc"><summary>On this page</summary><ul>{"".join(toc)}</ul></details>'
                 if toc else "")
        return f"""<div class="api-module">
<p class="crumbs"><a href="api.html">Lean API</a> / <a href="api.html#{directory}">{directory}</a>
<a class="api-src" href="{esc(source)}">Source ↗</a></p>
<h1 class="page-title"><code>{esc(name)}</code></h1>
<div class="api-import"><code>import {esc(name)}</code><button hidden type="button">Copy import</button></div>
{docs}<div class="api-edges">{"".join(edges)}{aside}</div>
{"".join(primary)}</div>"""

    def write(self, site, out):
        """Write one module at a time to avoid holding all the rendered signatures twice."""
        hashes = {}
        def emit(page, title, body):
            html = site.page(page, title, body, True).encode()
            hashes[page] = hashlib.sha256(html).hexdigest()
            write_page(out, page, html)
        emit("api.html", "Lean API", self.directory())
        edges = ["module\timports"]
        for m in sorted(self.modules):
            emit(module_page(m), m, self.page(site, m))
            edges.extend(f"{m}\t{dep}" for dep in sorted(set(self.modules[m]["imports"])))
        (out / "imports.tsv").write_text("\n".join(edges) + "\n")
        return write_json(out / "reference.json", hashes)


def search_page(has_api, letters):
    links = " ".join(f'<a href="names/{esc(l)}.html">{esc(l)}</a>' for l in letters)
    api = '<a href="api.html">Browse all Lean modules</a> or ' if has_api else ""
    return f"""<h1 class="page-title">Search CertiLean</h1>
<p class="page-sub">Find a theorem, a module, a guide or an Init or Std function.</p>
<div class="search-page"></div>
<p>{api}<a href="progress.html">explore coverage</a>. Browse the census by function name.</p>
<p class="letters">{links}</p>"""


def search_data(build, reference):
    names = [[r.name, SHORT.get(r.now, r.now), r.module, unescape(build.name_link(r.name))]
             for r in build.census.all]
    guides = list(GUIDES)
    if reference:
        guides.append(("Lean API", "api.html", "modules declarations theorems definitions"))
    return {"guides": guides, "coverage": names,
            "modules": sorted(reference.modules) if reference else [],
            "declarations": reference.index if reference else []}
