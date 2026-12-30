"""The page shell (header, navigation, footer) and the small HTML pieces every page uses."""

import base64
from functools import lru_cache
import hashlib
from html import escape
from pathlib import Path
import re

from model import COLUMNS, COLUMN_TITLES, fmt, level_percentage

REPO = "https://github.com/Robertboy18/CertiLean"
HERE = Path(__file__).resolve().parent
NAV = (("index.html", "Overview"), ("start.html", "Get started"), ("how.html", "How it works"),
       ("progress.html", "Coverage"), ("assembly.html", "Assembly"), ("compare.html", "Comparison"),
       ("roadmap.html", "Roadmap"))
DESCRIPTION = ("Check the C that Lean emits for your functions, use the resulting theorems in Lean, "
               "and try kernel-checked proofs for goals that use native_decide.")


def module_file(name):
    """Mirror Lean namespaces in the directory tree, retaining explicit file extensions."""
    if not re.fullmatch(r"[\w-]+(?:\.[\w-]+)*", name):
        raise ValueError(f"invalid module path: {name}")
    return name.replace(".", "/") + ".html"


def report_page(group):
    return "coverage/" + module_file(group)


def write_page(out, name, data):
    page = out / name
    page.parent.mkdir(parents=True, exist_ok=True)
    page.write_bytes(data)


def relative_links(page, html):
    """Templates use site-relative paths. Keep local fragments and external URLs intact."""
    if "/" not in page:
        return html
    root = "../" * page.count("/")
    return re.sub(r'(<(?:a|link|script|img)\s[^<>]*?\b(?:href|src)=")(?![a-zA-Z][\w+.-]*:|[/#])',
                  lambda m: m[1] + root, html)


def esc(text):
    return escape(str(text), quote=True)


GRAPH_PAGES = {"progress.html", "graph.html"}


@lru_cache(maxsize=None)
def script_tag(name):
    """Only these local assets may run, and only with the digest of the reviewed file."""
    if name not in ("search", "graph", "moved"):
        raise ValueError(name)
    path = f"assets/{name}.js"
    digest = base64.b64encode(hashlib.sha384((HERE / path).read_bytes()).digest()).decode()
    return f'<script defer src="{path}" integrity="sha384-{digest}"></script>'


def scripts(page):
    if page == "404.html":
        return ("moved",)
    return ("search", "graph") if page in GRAPH_PAGES else ("search",)


class Site:
    """The links into the repository at one commit, and the numbers of the census."""

    def __init__(self, commit, lean, facts, *, interactive=False, api=False):
        self.interactive, self.api = interactive, api
        self.commit, self.lean, self.facts = commit, lean, facts

    def blob(self, path):
        return f"{REPO}/blob/{self.commit}/{path}"

    def tree(self, path):
        return f"{REPO}/tree/{self.commit}/{path}"

    def num(self, key):
        """A number of the census, marked with its key so that check.py can recount it."""
        value = self.facts[key]
        label = "All" if key == "green" and value == self.facts["names"] > 0 else fmt(value)
        return f'<data value="{esc(value)}" data-k="{esc(key)}">{esc(label)}</data>'

    def pct(self, part, whole):
        """Give library levels numeric percentages, including when every body has a proof."""
        a, b = self.facts[part], self.facts[whole]
        if part.startswith("lib:"):
            if not b:
                return "—"
            value = level_percentage(a, b)
            label = f"{value}%"
        else:
            value = f"{100 * a / b:.2f}" if b else "0.00"
            label = "All" if a == b > 0 else f"{value}%"
        return f'<data value="{value}" data-k="{esc(part)}/{esc(whole)}">{label}</data>'

    def bar(self, prefix, big=False):
        """The bar of the counts `prefix:<column>` over `prefix:names`, one segment per column."""
        total = self.facts[f"{prefix}names"]
        parts, said = [], []
        for column, _ in COLUMNS:
            n = self.facts[f"{prefix}{column}"]
            if n:
                parts.append(f'<span class="{column}" style="width:{100 * n / total:.2f}%"></span>')
                share = "All" if n == total else f"{100 * n / total:.0f}%"
                said.append(f"{share} {COLUMN_TITLES[column].lower()}")
        label = esc(", ".join(said))
        return (f'<span class="pbar{" big" if big else ""}" role="img" aria-label="{label}" data-k="{esc(prefix)}">'
                f'{"".join(parts)}</span>')

    def legend(self):
        keys = "".join(f'<span class="key {c}"></span>{esc(COLUMN_TITLES[c].lower())} ' for c, _ in COLUMNS)
        return f'<p class="plegend">{keys.strip()}</p>'

    def page(self, name, title, body, wide=False):
        links = NAV + ((("api.html", "API"),) if self.api else ())
        here = name if name in dict(links) else "progress.html"
        if name.startswith("api/"):
            here = "api.html"
        if name == "search.html":
            here = name
        css = ""
        if name in GRAPH_PAGES:
            css += '<link rel="stylesheet" href="assets/graph.css">'
        if self.interactive or self.api:
            css += '<link rel="stylesheet" href="assets/reference.css">'
        search = js = ""
        if self.interactive:
            js = "\n".join(script_tag(asset) for asset in scripts(name))
            search = ('<a class="open-search" href="search.html" aria-label="Search CertiLean">'
                      '<svg aria-hidden="true" width="18" height="18" viewBox="0 0 20 20" fill="none" '
                      'stroke="currentColor" stroke-width="1.8"><circle cx="8" cy="8" r="6"/>'
                      '<path d="m13 13 5 5"/></svg> Search <kbd>/</kbd></a>')
        mark_here = lambda href: ' class="here" aria-current="page"' if href == here else ""
        nav = "".join(f'<a href="{href}"{mark_here(href)}>{label}</a>'
                      for href, label in links)
        full = "CertiLean" if name == "index.html" else f"{title} · CertiLean"
        mark = (HERE / "assets" / "mark.svg").read_text().split(">", 1)[1].rsplit("</svg>", 1)[0]
        html = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(full)}</title>
<meta name="description" content="{esc(DESCRIPTION)}">
<meta property="og:title" content="{esc(full)}">
<meta property="og:description" content="{esc(DESCRIPTION)}">
<meta property="og:type" content="website">
<link rel="stylesheet" href="assets/site.css">
{css}
{js}
<link rel="icon" href="assets/mark.svg" type="image/svg+xml">
</head>
<body>
<a class="skip" href="#site-main">Skip to content</a>
<header class="site"><div class="bar"><a class="brand" href="index.html"><svg class="mark" viewBox="14.5 25.8 71.0 48.5" aria-hidden="true">{mark}</svg>CertiLean</a><nav class="top">{nav}</nav>{search}</div></header>
<main id="site-main"{' class="wide"' if wide else ""}>
{body}
</main>
<footer class="site"><div class="bar"><span>CertiLean · Robert Joseph George · Caltech<br>
Documentation revision <a href="{REPO}/commit/{self.commit}"><code>{self.commit[:12]}</code></a> ·
<a href="{self.blob("lean-toolchain")}">Lean {esc(self.lean)}</a></span>
<span><a href="{self.blob("LICENSE")}">Apache-2.0</a>, with the exceptions in <a href="{self.blob("NOTICE")}">NOTICE</a></span></div></footer>
</body>
</html>
"""
        return relative_links(name, html)
