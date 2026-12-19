"use strict";
const query = document.getElementById("query");
const filter = document.getElementById("filter");
const results = document.getElementById("results");
const summary = document.getElementById("summary");
const more = document.getElementById("more");
const labels = { done: "Green", left: "No certificate", premise: "Conditional or unclassified",
  missing: "Name absent", unreported: "Report unavailable", noSource: "Module unavailable" };
const unknown = r => ["missing", "unreported", "noSource"].includes(r.current);
const filters = {
  memory: r => r.current === "done" && r.other_memory_premises,
  gains: r => r.current === "done" && r.published !== "done",
  unknown
};
function append(parent, tag, text) {
  const element = document.createElement(tag);
  element.textContent = text;
  parent.append(element);
  return element;
}
function showRow(row) {
  const card = append(results, "details", "");
  const title = append(card, "summary", "");
  append(title, "code", row.name);
  const verdict = labels[row.current] + (row.other_memory_premises ? " · memory premises" : "");
  append(title, "span", verdict).className = "status-" + row.current;
  append(card, "p", "December 17 · " + labels[row.published]);
  for (const [key, label] of Object.entries({current_module: "Module", certificate: "Certificate",
    premises: "Premises", other_memory_premises: "Memory premises", axioms: "Axioms",
    phase: "Stopped at", reason: "Diagnostic excerpt"})) {
    if (row[key]) append(card, "p", label + " · " + row[key]);
  }
}
async function init() {
  const response = await fetch("assets/results.json");
  if (!response.ok) throw Error();
  const rows = await response.json();
  query.value = new URLSearchParams(location.search).get("q") || "";
  function render(limit = 10) {
    const term = query.value.trim().toLowerCase();
    const choice = filter.value;
    const url = new URL(location.href);
    if (term) url.searchParams.set("q", query.value.trim());
    else url.searchParams.delete("q");
    history.replaceState(null, "", url);
    const accept = filters[choice] || (r => !choice || r.current === choice);
    const matches = rows.filter(r => accept(r) &&
      (r.name.toLowerCase().includes(term) || r.current_module.toLowerCase().includes(term)));
    const exact = matches.findIndex(r => r.name.toLowerCase() === term);
    if (exact > 0) matches.unshift(matches.splice(exact, 1)[0]);
    results.replaceChildren();
    matches.slice(0, limit).forEach(showRow);
    summary.textContent = matches.length
      ? "Showing " + results.childElementCount + " of " + matches.length.toLocaleString("en-US") + ". Open a row for both dates."
      : "No matches. Try a shorter name or a different filter.";
    more.hidden = limit >= matches.length;
    more.onclick = () => render(limit + 25);
  }
  query.oninput = filter.onchange = () => render();
  render();
}
init().catch(() => { summary.textContent = "Couldn’t load the results. Try the JSON download below."; });
