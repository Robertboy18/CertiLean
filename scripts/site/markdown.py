"""The Markdown of the repository's documents as HTML: the subset docs/ROADMAP.md, docs/COMPARISON.md and the
README use (headings, paragraphs, lists with continuation lines, tables, fenced code, images, links, code, bold and
italic).

Relative links become links into the repository at the site's commit; links to the site itself become local.
"""

import posixpath
import re
from html import escape

SITE = "https://robertboy18.github.io/CertiLean/"


def slug(text):
    """GitHub's anchor of a heading."""
    text = re.sub(r"<[^>]+>", "", text).lower()
    return re.sub(r"[^\w\- ]", "", text).replace(" ", "-")


class Renderer:
    """Renders the Markdown of `path` (a path in the repository). `site` gives the repository links, `images` maps
    an image's path to the HTML that replaces it, `anchors` maps a link to a heading of the document that the
    page leaves out to the page that has it, `exists(path)` says whether a repository path exists."""

    def __init__(self, site, path, images=None, exists=None, anchors=None):
        self.site, self.dir, self.images = site, posixpath.dirname(path), images or {}
        self.anchors = anchors or {}
        self.exists = exists or (lambda p: True)
        self.missing = []

    def href(self, url):
        if url.startswith(SITE):
            return url[len(SITE):] or "index.html"
        if url in self.anchors:
            return self.anchors[url]
        if re.match(r"[a-z]+:", url) or url.startswith("#"):
            return url
        target, _, anchor = url.partition("#")
        path = posixpath.normpath(posixpath.join(self.dir, target))
        if not self.exists(path):
            self.missing.append(path)
        link = self.site.tree(path) if path.endswith("/") or "." not in posixpath.basename(path) else self.site.blob(path)
        return link + (f"#{anchor}" if anchor else "")

    def inline(self, text):
        """Code spans first, so that nothing inside them is read as Markdown; they stand as placeholders while the
        rest is read, so that bold text and links may hold them."""
        codes = []

        def hold(m):
            codes.append(f"<code>{escape(m[1], quote=False)}</code>")
            return f"\x00{len(codes) - 1}\x00"

        html = escape(re.sub(r"`([^`]+)`", hold, text), quote=False)
        html = re.sub(r"!\[([^\]]*)\]\(([^)\s]+)\)", lambda m: f'<img src="{escape(m[2])}" alt="{m[1]}">', html)
        html = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", html)
        html = re.sub(r"(?<![\w*])\*(?!\s)(.+?)(?<!\s)\*(?![\w*])", r"<em>\1</em>", html)
        html = html.replace("(good first)", '<span class="pill first">good first</span>')
        html = re.sub(r"\[((?:[^\[\]]|\[[^\]]*\])+)\]\(([^)\s]+)\)",
                      lambda m: f'<a href="{escape(self.href(m[2].replace("&amp;", "&")))}">{m[1]}</a>', html)
        return re.sub("\x00(\\d+)\x00", lambda m: codes[int(m[1])], html)

    def figure(self, image, caption):
        """An image alone in its paragraph, with the italic "Figure N." paragraph after it as its caption."""
        alt, src = image
        body = self.images.get(posixpath.normpath(posixpath.join(self.dir, src)))
        if body is None:
            body = f'<img src="{escape(self.href(src))}" alt="{escape(alt)}">'
        cap = ""
        if caption:
            m = re.match(r"\*(Figure \d+\.)\s*(.*)\*$", caption, re.S)
            cap = (f"<figcaption><strong>{m[1]}</strong> {self.inline(m[2])}</figcaption>" if m
                   else f"<figcaption>{self.inline(caption)}</figcaption>")
        return f'<figure class="fig">{body}{cap}</figure>'

    def render(self, text, skip_title=False):
        lines = text.split("\n")
        out, i = [], 0
        title = None
        while i < len(lines):
            line = lines[i]
            if not line.strip():
                i += 1
                continue
            if line.startswith("```"):
                j = i + 1
                while j < len(lines) and not lines[j].startswith("```"):
                    j += 1
                code = escape("\n".join(lines[i + 1:j]), quote=False)
                out.append(f'<div class="code"><pre><code>{code}</code></pre></div>')
                i = j + 1
                continue
            m = re.match(r"(#{1,4}) (.*)", line)
            if m:
                level, words = len(m[1]), m[2].strip()
                if level == 1 and title is None:
                    title = words
                    if skip_title:
                        i += 1
                        continue
                html = self.inline(words)
                out.append(f'<h{level} id="{slug(html)}">{html}</h{level}>')
                i += 1
                continue
            if line.startswith("|"):
                j = i
                while j < len(lines) and lines[j].startswith("|"):
                    j += 1
                out.append(self.table(lines[i:j]))
                i = j
                continue
            m = re.match(r"(\d+)\. |[-*] ", line)
            if m:
                ordered = bool(m[1])
                items, j = [], i
                while j < len(lines):
                    n = re.match(r"(\d+)\. |[-*] ", lines[j])
                    if n and bool(n[1]) == ordered:
                        items.append([lines[j][n.end():]])
                    elif lines[j].startswith("  ") and lines[j].strip() and items:
                        items[-1].append(lines[j].strip())
                    else:
                        break
                    j += 1
                tag = "ol" if ordered else "ul"
                start = f' start="{m[1]}"' if ordered and m[1] != "1" else ""
                body = "".join(f"<li>{self.inline(' '.join(item))}</li>" for item in items)
                out.append(f"<{tag}{start}>{body}</{tag}>")
                i = j
                continue
            j = i
            while (j < len(lines) and lines[j].strip() and not re.match(r"#{1,4} |```|\||(\d+)\. |[-*] ", lines[j])):
                j += 1
            para = " ".join(l.strip() for l in lines[i:j])
            image = re.fullmatch(r"!\[([^\]]*)\]\(([^)\s]+)\)", para)
            if image:
                k = j
                while k < len(lines) and not lines[k].strip():
                    k += 1
                caption = None
                if k < len(lines) and lines[k].startswith("*Figure"):
                    e = k
                    while e < len(lines) and lines[e].strip():
                        e += 1
                    caption, j = " ".join(l.strip() for l in lines[k:e]), e
                out.append(self.figure((image[1], image[2]), caption))
            else:
                out.append(f"<p>{self.inline(para)}</p>")
            i = j
        return title, "\n".join(out)

    def table(self, lines):
        rows = [[c.strip() for c in l.strip().strip("|").split("|")] for l in lines]
        head, body = rows[0], [r for r in rows[1:] if not all(re.fullmatch(r":?-+:?", c) for c in r)]
        th = "".join(f"<th>{self.inline(c)}</th>" for c in head)
        tr = "".join("<tr>" + "".join(f"<td>{self.inline(c)}</td>" for c in r) + "</tr>" for r in body)
        return f'<table class="t"><thead><tr>{th}</tr></thead><tbody>{tr}</tbody></table>'
