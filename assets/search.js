/* All queries stay in the browser. No API data is fetched before the first search. */
(() => {
  "use strict";
  const $ = (sel, root = document) => root.querySelector(sel);
  // Resolve against the loaded asset so nested pages also work under a project subpath.
  const root = new URL("../", document.currentScript.src);
  const apiPage = name => "api/" + name.replaceAll(".", "/") + ".html";
  const link = $(".open-search");
  const page = $(".search-page");
  const make = (tag, text = "", cls = "") => {
    const el = document.createElement(tag);
    if (text) el.textContent = text;
    if (cls) el.className = cls;
    return el;
  };
  const normalize = s => s.normalize("NFKC").toLowerCase().trim();
  // Match a tactic as written in a proof to its camelCase elaborator.
  // Retain dots, primes and operators so that namespaces and Lean names stay distinct.
  const compact = s => s.replace(/[_\s-]+/gu, "");
  const reveal = () => {
    let fragment;
    try { fragment = decodeURIComponent(location.hash.slice(1)); } catch { return; }
    const target = fragment && document.getElementById(fragment);
    if (!target) return;
    const parent = target.closest("details");
    if (parent && !parent.open) {
      parent.open = true;
      target.scrollIntoView({block: "start"});
    }
  };
  reveal();
  addEventListener("hashchange", reveal);

  const copy = $(".api-import button");
  if (copy && navigator.clipboard) {
    copy.hidden = false;
    copy.addEventListener("click", async () => {
      try {
        await navigator.clipboard.writeText($(".api-import code").textContent);
        copy.textContent = "Copied";
      } catch {
        copy.textContent = "Select the import to copy";
      }
      setTimeout(() => { copy.textContent = "Copy import"; }, 2500);
    });
  }

  const filter = $(".api-filter");
  if (filter) {
    filter.hidden = false;
    const families = [...document.querySelectorAll(".api-family")].map(el =>
      [el, [...el.querySelectorAll("li")].map(item => [item, normalize(item.textContent)])]);
    const input = $("input", filter);
    input.addEventListener("input", () => {
      const q = normalize(input.value);
      let count = 0;
      for (const [el, entries] of families) {
        let visible = 0;
        for (const [item, name] of entries) {
          item.hidden = !name.includes(q);
          if (!item.hidden) visible++;
        }
        el.hidden = !visible;
        el.open = Boolean(q && visible);
        count += visible;
      }
      $(".api-feedback").textContent = q ? count.toLocaleString() + " matching modules" : "";
    });
  }
  if (!link || (!page && typeof HTMLDialogElement === "undefined")) return;

  const box = page || make("dialog", "", "search-dialog");
  if (!page) {
    box.setAttribute("aria-label", "Search CertiLean");
    document.body.append(box);
    link.setAttribute("aria-haspopup", "dialog");
  }
  const form = make("form", "", "search-form");
  form.setAttribute("role", "search");
  const input = make("input");
  input.type = "search";
  input.placeholder = "Search by name or topic";
  input.spellcheck = false;
  input.autocomplete = "off";
  input.setAttribute("aria-label", "Search by name or topic");
  const scope = make("select");
  scope.setAttribute("aria-label", "Search in");
  for (const name of ["All", "Guides", "Declarations", "Modules", "Coverage"]) {
    scope.add(new Option(name, name));
  }
  const status = make("p", "", "search-status");
  status.setAttribute("role", "status");
  const results = make("ul", "", "search-results");
  results.id = "search-results";
  results.setAttribute("role", "listbox");
  results.setAttribute("aria-label", "Search results");
  input.setAttribute("role", "combobox");
  input.setAttribute("aria-autocomplete", "list");
  input.setAttribute("aria-controls", results.id);
  input.setAttribute("aria-expanded", "false");
  const more = make("button", "Show more results", "btn");
  more.hidden = true;
  more.type = "button";
  form.append(input, scope);
  if (!page) {
    const close = make("button", "Esc");
    close.type = "button";
    close.setAttribute("aria-label", "Close search");
    close.addEventListener("click", () => box.close());
    box.addEventListener("click", e => {
      if (e.target !== box) return;
      const r = box.getBoundingClientRect();
      if (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom)
        box.close();
    });
    form.append(close);
  }
  box.append(form, status, results, more);

  function decode(data) {
    const rows = [];
    function put(type, title, detail, href, context) {
      // Never turn text from the search data into HTML or an off-site link.
      if (!/^(?:[\w-]+\/)*[\w-]+\.html(?:#.*)?$/u.test(href)) throw Error("Non-local result");
      const key = normalize(title);
      rows.push({type, title, detail, href, key, compact: compact(key), context: normalize(context)});
    }
    for (const [title, href, text] of data.guides) put("Guides", title, text, href, text);
    for (const name of data.modules) put("Modules", name, "Lean module", apiPage(name), "");
    for (const [name, kind, i] of data.declarations) {
      const mod = data.modules[i];
      const id = name.replace(/[%\s]/gu, encodeURIComponent);
      put("Declarations", name, kind + " · " + mod,
        apiPage(mod) + "#d-" + encodeURIComponent(id), kind + " " + mod);
    }
    for (const [name, state, mod, href] of data.coverage)
      put("Coverage", name, state + " · " + mod, href, state + " " + mod);
    if (!data.modules.length) {
      for (const opt of [...scope.options]) {
        if (["Declarations", "Modules"].includes(opt.value)) opt.remove();
      }
    }
    return rows;
  }

  let rows, pending, hits = [], selected = -1, limit = 40;
  let renderedQuery, renderedScope;
  function select(n, move = false) {
    const links = results.querySelectorAll("a");
    if (!links.length) return;
    if (links[selected]) {
      links[selected].classList.remove("picked");
      links[selected].setAttribute("aria-selected", "false");
    }
    selected = (n + links.length) % links.length;
    const chosen = links[selected];
    chosen.classList.add("picked");
    chosen.setAttribute("aria-selected", "true");
    input.setAttribute("aria-activedescendant", chosen.id);
    if (move) chosen.scrollIntoView({block: "nearest"});
  }
  function append() {
    for (let i = results.childElementCount; i < Math.min(limit, hits.length); i++) {
      const item = hits[i][1];
      const li = make("li");
      const result = make("a");
      li.setAttribute("role", "presentation");
      result.id = "search-result-" + i;
      result.setAttribute("role", "option");
      result.setAttribute("aria-selected", "false");
      result.tabIndex = -1;
      result.href = new URL(item.href, root);
      result.append(make("strong", item.title), make("span", item.detail));
      if (!page) result.addEventListener("click", () => box.close());
      li.append(result);
      results.append(li);
    }
    more.hidden = hits.length <= limit;
  }
  more.addEventListener("click", () => {
    const first = limit;
    limit += 40;
    append();
    $("a", results.children[first])?.focus();
  });

  function query() {
    if (!rows) return;
    const q = normalize(input.value);
    const parts = q.split(/\s+/u);
    const alias = compact(q);
    renderedQuery = input.value;
    renderedScope = scope.value;
    const kind = scope.value;
    if (page) {
      const url = new URL(location.href);
      if (q) url.searchParams.set("q", input.value); else url.searchParams.delete("q");
      if (kind === "All") url.searchParams.delete("in"); else url.searchParams.set("in", kind);
      if (location.protocol !== "file:") history.replaceState(null, "", url.href);
    }
    hits = [];
    for (const row of rows) {
      if (kind !== "All" && kind !== row.type) continue;
      if (!q) {
        if (kind !== "All" || row.type === "Guides") hits.push([0, row]);
        continue;
      }
      const k = row.key;
      const pos = k.indexOf(q);
      let rank;
      if (k === q) rank = 0;
      else if (k.endsWith("." + q)) rank = 1;
      else if (pos === 0) rank = 2;
      else if (pos > 0 && k[pos - 1] === ".") rank = 3;
      else if (pos > 0) rank = 4;
      else if (alias && (row.compact === alias || row.compact.endsWith("." + alias))) rank = 5;
      else if (alias && row.compact.includes(alias)) rank = 6;
      else if (parts.every(s => k.includes(s) || row.context.includes(s))) rank = 7;
      else continue;
      hits.push([rank, row]);
    }
    if (q) hits.sort((a, b) => a[0] - b[0] || a[1].title.length - b[1].title.length);
    results.replaceChildren();
    results.scrollTop = 0;
    input.removeAttribute("aria-activedescendant");
    input.setAttribute("aria-expanded", String(hits.length > 0));
    selected = -1;
    limit = 40;
    append();
    if (q) select(0);
    status.textContent = !q && kind === "All" ? "Start with a guide" :
      hits.length ? hits.length.toLocaleString() + (hits.length === 1 ? " result" : " results") :
      "No results. Try a shorter name or change the filter.";
  }
  async function load() {
    if (!rows) {
      status.textContent = "Loading the search index…";
      try {
        pending ||= fetch(new URL("search.json", root)).then(response => {
          if (!response.ok) throw Error("Search index unavailable");
          return response.json();
        }).then(decode);
        rows = await pending;
      } catch {
        pending = null;
        status.textContent = "Search is unavailable. Browse the indexes instead.";
        if (!page) {
          const fallback = make("a", "Browse indexes", "btn");
          fallback.href = new URL("search.html", root);
          status.append(" ", fallback);
        }
        return;
      }
    }
    query();
  }
  function open() {
    if (!page && !box.open) box.showModal();
    input.focus();
    input.select();
    load();
  }
  link.addEventListener("click", e => {
    if (!e.ctrlKey && !e.metaKey && !e.shiftKey && !e.altKey) {
      e.preventDefault();
      open();
    }
  });
  let timer;
  input.addEventListener("input", () => {
    clearTimeout(timer);
    timer = setTimeout(query, 75);
  });
  scope.addEventListener("change", query);
  function flush() {
    clearTimeout(timer);
    if (input.value !== renderedQuery || scope.value !== renderedScope) query();
  }
  form.addEventListener("submit", async e => {
    e.preventDefault();
    const text = input.value;
    const kind = scope.value;
    if (!rows) await load();
    if (!rows || !page && !box.open || text !== input.value || kind !== scope.value) return;
    flush();
    if (selected < 0 && text.trim()) select(0);
    results.querySelector("a.picked")?.click();
  });
  input.addEventListener("keydown", e => {
    if (e.isComposing) return;
    if (["ArrowUp", "ArrowDown"].includes(e.key)) {
      flush();
      if (!hits.length) return;
      e.preventDefault();
      const next = selected < 0 ? (e.key === "ArrowUp" ? -1 : 0) :
        selected + (e.key === "ArrowUp" ? -1 : 1);
      select(next, true);
    }
  });
  document.addEventListener("keydown", e => {
    if (e.defaultPrevented || e.isComposing || e.altKey) return;
    if (e.key === "/" && !e.ctrlKey && !e.metaKey && !e.target.isContentEditable &&
        !e.target.closest("input, textarea, select") ||
        (e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "k") {
      e.preventDefault();
      open();
    }
  });
  if (page) {
    const params = new URLSearchParams(location.search);
    input.value = params.get("q") || "";
    scope.value = params.get("in") || "All";
    if (!scope.value) scope.value = "All";
    open();
  }
})();
