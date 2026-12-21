"""The page shell (header, navigation, footer) and the small HTML pieces every page uses."""

from html import escape
from pathlib import Path

from model import COLUMNS, COLUMN_TITLES, fmt

REPO = "https://github.com/Robertboy18/CertiLean"
HERE = Path(__file__).resolve().parent
NAV = (("index.html", "Overview"), ("how.html", "How it works"), ("assembly.html", "Down to assembly"),
       ("compare.html", "Comparison"), ("progress.html", "Progress"), ("roadmap.html", "Roadmap"),
       ("start.html", "Get started"))
DESCRIPTION = ("CertiLean proves in Lean, one function at a time, that the C code Lean's compiler emits matches its "
               "intermediate code and, for some functions, computes the Lean definition, down to x86-64 assembly.")


def esc(text):
    return escape(str(text), quote=True)


class Site:
    """The links into the repository at one commit, and the numbers of the census."""

    def __init__(self, commit, lean, facts):
        self.commit, self.lean, self.facts = commit, lean, facts

    def blob(self, path):
        return f"{REPO}/blob/{self.commit}/{path}"

    def tree(self, path):
        return f"{REPO}/tree/{self.commit}/{path}"

    def num(self, key):
        """A number of the census, marked with its key so that check.py can recount it."""
        value = self.facts[key]
        return f'<data value="{esc(value)}" data-k="{esc(key)}">{esc(fmt(value))}</data>'

    def pct(self, part, whole):
        """The percentage `part` of `whole`, two decimals, marked with both keys."""
        a, b = self.facts[part], self.facts[whole]
        value = f"{100 * a / b:.2f}" if b else "0.00"
        return f'<data value="{value}" data-k="{esc(part)}/{esc(whole)}">{value}%</data>'

    def bar(self, prefix, big=False):
        """The bar of the counts `prefix:<column>` over `prefix:names`, one segment per column."""
        total = self.facts[f"{prefix}names"]
        parts, said = [], []
        for column, _ in COLUMNS:
            n = self.facts[f"{prefix}{column}"]
            if n:
                parts.append(f'<span class="{column}" style="width:{100 * n / total:.2f}%"></span>')
                said.append(f"{100 * n / total:.0f}% {COLUMN_TITLES[column].lower()}")
        label = esc(", ".join(said))
        return (f'<span class="pbar{" big" if big else ""}" role="img" aria-label="{label}" data-k="{esc(prefix)}">'
                f'{"".join(parts)}</span>')

    def legend(self):
        keys = "".join(f'<span class="key {c}"></span>{esc(COLUMN_TITLES[c].lower())} ' for c, _ in COLUMNS)
        return f'<p class="plegend">{keys.strip()}</p>'

    def page(self, name, title, body, wide=False):
        here = name if name in dict(NAV) else ("progress.html" if name != "index.html" else name)
        mark_here = lambda href: ' class="here"' if href == here else ""
        nav = "".join(f'<a href="{href}"{mark_here(href)}>{label}</a>'
                      for href, label in NAV) + f'<a href="{REPO}">GitHub</a>'
        full = "CertiLean" if name == "index.html" else f"{title} · CertiLean"
        mark = (HERE / "assets" / "mark.svg").read_text().split(">", 1)[1].rsplit("</svg>", 1)[0]
        return f"""<!doctype html>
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
<link rel="icon" href="assets/mark.svg" type="image/svg+xml">
</head>
<body>
<header class="site"><div class="bar"><a class="brand" href="index.html"><svg class="mark" viewBox="14.5 25.8 71.0 48.5" aria-hidden="true">{mark}</svg>CertiLean</a><nav class="top">{nav}</nav></div></header>
<main{' class="wide"' if wide else ""}>
{body}
</main>
<footer class="site"><div class="bar"><span>CertiLean · Robert Joseph George · Caltech<br>
Commit <a href="{REPO}/commit/{self.commit}"><code>{self.commit[:12]}</code></a> ·
<a href="{self.blob("lean-toolchain")}">Lean {esc(self.lean)}</a></span>
<span><a href="{REPO}">Code</a> · <a href="{self.blob("LICENSE")}">Apache-2.0</a>, with the exceptions in <a href="{self.blob("NOTICE")}">NOTICE</a></span></div></footer>
</body>
</html>
"""
