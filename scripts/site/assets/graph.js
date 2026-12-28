/* Enhance the linked SVG without fetching a second copy of the census. */
;(() => {
  "use strict";
  const root = document.querySelector(".call-map");
  if (!root) return;
  const view = root.querySelector(".graphwrap");
  const svg = view.querySelector("svg.depgraph");
  const nodes = new Map(Array.from(svg.querySelectorAll("a[data-group]"),
    box => [box.dataset.group, box]));
  const edges = Array.from(svg.querySelectorAll("path[data-from]"));
  const controls = root.querySelector(".dep-controls");
  const input = controls.querySelector("#dep-search");
  const filter = controls.querySelector("#dep-filter");
  const options = controls.querySelector("datalist");
  const status = root.querySelector("#dep-status");
  const info = root.querySelector(".dep-info");
  const action = name => controls.querySelector('[data-action="' + name + '"]');
  const {width, height} = svg.viewBox.baseVal;
  let zoom = 1;
  let active = null;
  let drag = null;
  // A module may call another in its own group. Preserve those edges in both
  // lists below the drawing, even though the overview has no group self-loops.
  const mode = controls.querySelector("#dep-mode");
  const records = JSON.parse(mode?.dataset.modules || "[]");
  const modules = new Map(records.map(([name, group]) => [name, {group, from: [], to: []}]));
  for (const [name, , targets] of records) {
    for (const [i, count, open] of targets) {
      const dest = records[i][0];
      modules.get(name).from.push([dest, count, open]);
      modules.get(dest).to.push([name, count, open]);
    }
  }
  const byModule = () => mode?.value === "module";
  const choices = () => byModule() ? modules : nodes;
  function setChoices() {
    options.replaceChildren();
    for (const name of choices().keys()) options.append(new Option(name, name));
    input.placeholder = byModule() ? "Try Init.Data.List.Basic" : "Try Init.Data";
  }

  function weight(path) {
    return Number(filter.checked ? path.dataset.open : path.dataset.calls);
  }

  function refreshTotals() {
    svg.classList.toggle("filtered", filter.checked);
    const connected = new Set();
    let arrows = 0, calls = 0;
    for (const path of edges) {
      const n = weight(path);
      if (!n) continue;
      connected.add(path.dataset.from);
      connected.add(path.dataset.to);
      arrows++;
      calls += n;
    }
    for (const [name, node] of nodes) node.classList.toggle("isolated", !connected.has(name));
    const description =
      connected.size + " of " + nodes.size + " groups connected · " +
      arrows.toLocaleString("en") + (arrows === 1 ? " arrow" : " arrows") + " · " +
      calls.toLocaleString("en") + (calls === 1 ? " listed call" : " listed calls");
    controls.querySelector(".dep-totals").textContent = description;
    svg.querySelector("#depgraph-title").textContent = description;
  }

  function goTo(name) {
    const rect = nodes.get(name).getBoundingClientRect();
    const frame = view.getBoundingClientRect();
    view.scrollLeft += rect.x + rect.width / 2 - frame.x - view.clientWidth / 2;
    view.scrollTop += rect.y + rect.height / 2 - frame.y - view.clientHeight / 2;
  }

  // Zoom around the visible center. Native scrolling stays available on touch screens.
  function scale(factor) {
    const x = (view.scrollLeft + view.clientWidth / 2) / zoom;
    const y = (view.scrollTop + view.clientHeight / 2) / zoom;
    const minimum = Math.min(0.25, view.clientWidth / width, view.clientHeight / height);
    zoom = Math.max(minimum, Math.min(3, factor));
    svg.style.width = (width * zoom) + "px";
    controls.querySelector("output").textContent = Math.round(100 * zoom) + "%";
    action("out").disabled = zoom <= minimum;
    action("in").disabled = zoom >= 3;
    view.scrollLeft = x * zoom - view.clientWidth / 2;
    view.scrollTop = y * zoom - view.clientHeight / 2;
  }

  // A selected group still has a direct report link. Each neighbor can become the new center.
  function neighbors(side, calls) {
    const section = document.createElement("div");
    section.className = "dep-" + side;
    const label = document.createElement("strong");
    const direction = byModule()
      ? (side === "from" ? "Modules called" : "Calling modules")
      : (side === "from" ? "Groups called" : "Calling groups");
    label.textContent = direction + " (" + calls.length + ")";
    section.append(label);
    if (!calls.length) {
      section.append("None listed");
      return section;
    }
    const list = document.createElement("ul");
    for (const [name, n] of calls.sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]))) {
      const item = document.createElement("li");
      const button = document.createElement("button");
      const count = document.createElement("span");
      count.textContent = n.toLocaleString("en") + (n === 1 ? " call" : " calls");
      button.type = "button";
      button.append(name, count);
      button.addEventListener("click", () => {
        select(name);
        if (byModule()) {
          status.querySelector("a").focus();
        } else {
          nodes.get(name).focus({preventScroll: true});
          view.scrollIntoView({block: "nearest"});
        }
      });
      item.append(button);
      list.append(item);
    }
    section.append(list);
    return section;
  }

  function select(name, search = false, matches = []) {
    active = name;
    if (!search) input.value = name || "";
    action("clear").disabled = !input.value;
    info.hidden = !name;
    info.replaceChildren();
    svg.classList.toggle("tracing", !!name);
    const focus = byModule() && modules.get(name);
    const center = focus ? focus.group : name;
    const from = [], to = [], related = new Map();
    if (focus) {
      for (const [side, list] of [["from", from], ["to", to]]) {
        for (const [dest, n, pending] of focus[side]) {
          const count = filter.checked ? pending : n;
          if (!count) continue;
          list.push([dest, count]);
          const group = modules.get(dest).group;
          const prev = related.get(group);
          related.set(group, prev && prev !== side ? "both" : side);
        }
      }
    }
    for (const path of edges) {
      const data = path.dataset;
      const side = data.from === center ? "from" : data.to === center ? "to" : "";
      const other = side === "from" ? data.to : data.from;
      if (!side || !weight(path) ||
          (focus && related.get(other) !== "both" && related.get(other) !== side)) {
        delete data.flow;
        path.setAttribute("marker-end", "url(#dep-arrow)");
        continue;
      }
      if (!focus) {
        (side === "from" ? from : to).push([other, weight(path)]);
        related.set(other, related.has(other) ? "both" : side);
      }
      data.flow = side;
      path.setAttribute("marker-end", "url(#dep-arrow-" + side + ")");
      path.parentNode.append(path);
    }
    for (const [group, node] of nodes) {
      if (group === center) node.dataset.related = "self";
      else if (related.has(group)) node.dataset.related = related.get(group);
      else delete node.dataset.related;
      node.setAttribute("aria-pressed", String(group === center));
    }
    if (!name) {
      status.textContent = input.value ? "No match. Try part of a name." : byModule()
        ? "Find a module to trace its calls. The boxes show the groups they belong to."
        : "Select a group to trace its calls. Drag or scroll to move around the graph.";
      return;
    }
    const link = document.createElement("a");
    link.href = nodes.get(center).getAttribute("href") + (focus ? "#module-" + encodeURIComponent(name) : "");
    link.textContent = name + " report";
    status.replaceChildren(link);
    if (focus) status.append(" · Group " + center);
    if (matches.length > 1) {
      status.append(" · " + (matches.indexOf(name) + 1) + " of " + matches.length +
        " matches. Press Enter for the next.");
    }
    if (from.length || to.length) {
      const groups = n => n + (focus ? " module" : " group") + (n === 1 ? "" : "s");
      const details = document.createElement("a");
      details.href = "#dep-details";
      details.textContent = "See counts";
      status.append(" · Calls " + groups(from.length) + " · Called by " + groups(to.length) + " · ", details);
      info.append(neighbors("from", from), neighbors("to", to));
    } else {
      status.append(focus ? " · No matching module calls." : " · No calls between groups listed.");
      info.hidden = true;
    }
    if (zoom < 0.8) scale(1);
    goTo(center);
  }

  function find(next) {
    const term = input.value.trim().toLowerCase();
    if (!term) return select(null);
    const matches = [...choices().keys()].filter(g => g.toLowerCase().includes(term));
    const exact = matches.find(g => g.toLowerCase() === term);
    const i = next ? matches.indexOf(active) + 1 : 0;
    select(exact || matches[i] || matches[0] || null, true, exact ? [] : matches);
  }

  mode?.addEventListener("change", () => {
    setChoices();
    select(null);
    input.focus();
  });
  setChoices();
  function selectGroup(name) {
    if (byModule()) {
      mode.value = "group";
      setChoices();
    }
    select(name);
  }
  for (const [name, node] of nodes) {
    node.setAttribute("role", "button");
    node.setAttribute("aria-label", node.querySelector("title").textContent);
    node.addEventListener("click", event => {
      if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
      event.preventDefault();
      selectGroup(name);
    });
    node.addEventListener("keydown", event => {
      if (event.key === " ") {
        event.preventDefault();
        selectGroup(name);
      }
    });
  }
  input.addEventListener("input", () => find(false));
  filter.addEventListener("change", () => { refreshTotals(); select(active, true); });
  input.addEventListener("keydown", event => {
    if (event.key === "Enter" && !event.isComposing) {
      event.preventDefault();
      find(true);
    }
  });
  root.addEventListener("keydown", event => {
    if (event.key === "Escape") select(null);
  });
  action("clear").addEventListener("click", () => { select(null); input.focus(); });
  action("out").addEventListener("click", () => scale(zoom / 1.25));
  action("in").addEventListener("click", () => scale(zoom * 1.25));
  action("width").addEventListener("click", () => scale(view.clientWidth / width));
  action("fit").addEventListener("click", () => {
    scale(Math.min(view.clientWidth / width, view.clientHeight / height));
  });
  view.addEventListener("pointerdown", event => {
    if (event.pointerType !== "mouse" || event.button || event.target === view || event.target.closest("a")) return;
    drag = [view.scrollLeft + event.clientX, view.scrollTop + event.clientY];
    view.setPointerCapture(event.pointerId);
    view.classList.add("dragging");
  });
  view.addEventListener("pointermove", event => {
    if (!drag) return;
    view.scrollLeft = drag[0] - event.clientX;
    view.scrollTop = drag[1] - event.clientY;
  });
  view.addEventListener("lostpointercapture", () => {
    drag = null;
    view.classList.remove("dragging");
  });

  controls.hidden = false;
  // A module can have a pending call within its group, invisible in the overview.
  filter.disabled = !edges.some(path => Number(path.dataset.open)) &&
    !records.some(([, , calls]) => calls.some(([, , pending]) => pending));
  if (filter.disabled) filter.checked = false;
  refreshTotals();
  select(null);
  const ratio = view.clientWidth / width;
  scale(ratio >= 0.76 ? Math.min(1, ratio) : 1);
})();
