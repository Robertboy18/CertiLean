# The site

These scripts build [the site](https://robertboy18.github.io/CertiLean/) (the `gh-pages` branch) from a census of
Init and Std. Set `CENSUS_COMMIT` to the public revision measured by the census. The output is static HTML and inline SVG, with Python 3 and its standard library only.

### Published files

The top-level HTML files are the main guides. The generated API mirrors Lean namespaces
under `api/`. Reports live under `coverage/` and the alphabetical index under `names/`.
For example, `CertiLean.Tactic.Axioms` maps to `api/CertiLean/Tactic/Axioms.html`.
The downloads keep their original URLs. GitHub Pages serves `404.html` for old flat links.
With JavaScript enabled, it sends readers to the matching page and preserves the fragment.

### Refresh the figures

The homepage and the README use the same inputs. From the repository root, refresh the
census summaries, the area chart and the decision plots from the measured rows.

```sh
python3 scripts/site/snapshot.py --tsv census.tsv --census-commit "$CENSUS_COMMIT" --write
python3 scripts/site/snapshot.py --tsv census.tsv --census-commit "$CENSUS_COMMIT"
python3 audit/decide/native/run.py report
python3 -B -m unittest discover -s audit/decide/native -p 'test_report.py'
```

`snapshot.py` changes only the marked sections of the two guides and
`docs/figures/coverage.svg`. Without `--write` it checks those files. Its chart orders areas
by eligible names, displays the six largest, then pools the rest. The source count is the
intersection of green and Lean source → C. Other conditions remain visible in the table.
The site builds the same chart directly from its input TSV, including for a test census.

`run.py report` regenerates `goals.svg`, `replacement.svg`, `timing.svg` and `results.md`
from saved results. It also reads the paired timings in `goals.csv` to draw `paired.svg`.
It does not rerun any Lean benchmark. Keep the measured revisions and
the distinction between uses, eligible goals and jointly solved goals in the captions.

### Build and check the site

Run these commands at the documentation revision. Set up [CompCert4Lean](../../packages/Asm/README.md),
[Meta’s Lean CompCert](../../packages/MetaAsm/README.md) and the
[FloatLib packages](../../packages/Float/README.md) before a full export.

```sh
python3 scripts/site/api.py --packages --out ../lean-api
python3 scripts/site/build.py --tsv census.tsv --census-commit "$CENSUS_COMMIT" \
    --api ../lean-api --interactive --out ../site
python3 scripts/site/check.py ../site
python3 scripts/site/test_site.py
```

- `api.py` builds the selected libraries. Use `--built` if you just built them at this
  revision. Omit `--packages` for the core library, the examples and the certification command.
  The Lean exporter reads signatures, docstrings, imports and source locations from those
  builds. The site checks the module list and file hashes before rendering the export.
- `build.py` writes the site. `--census-commit` identifies the measured compiler.
  `--commit` selects the revision linked by source buttons and defaults to HEAD.
  The build copies the SIL Open Font License fonts from `origin/gh-pages` or
  `public/gh-pages`. Use `--fonts` to choose another branch.
- Search runs in the browser. Press `/` or Ctrl/Cmd+K to find a guide, declaration,
  module or census entry. The index loads on the first search. The dependency graph
  has zoom controls and links to the groups it shows. For a script-free build, omit
  `--interactive`. Omit `--api` for a preview without the Lean reference.
- `check.py` checks internal links, repository files and anchors. It verifies the
  approved local scripts against the source files and checks their integrity hashes.
  It also checks the source proof index, coverage chart, dependency graph and decision
  plots against the census and measured results.
- `test_site.py` builds fixtures and checks that corrupt numbers, links, scripts
  and indexes are rejected. To test a full census, set `SITE_TSV` and `SITE_CENSUS`.

## The census

A tab-separated table with a header and a row per name, from `lake exe certify --json --blockers` reports of the
modules in the census. An empty field means none. The site lists the names of the class
`never` once, on `never.html`, and leaves them out of every other count and of every percentage.

| Column | Holds |
| --- | --- |
| `module` | the module the name is counted in |
| `name` | the name |
| `dec19` | baseline category used for regression checks only, `green`, `conditional`, `red`, `noSource`, `missing` or `unreported` |
| `now` | its category: `green`, `initializers` (certified if the initializers of its once cells terminate), `assumed` (green under stated assumptions), `conditional`, `red`, `never` (can never be proved), `missing` (not in its module's report) or `unreported` |
| `level3` | `1` for a Lean source → C theorem (Level 2 on the site). This TSV field keeps its original name for compatibility |
| `nolevel3` | `partial`, `opaque` or `unsafe` for a green or assumed name without a usable source equation for Lean source → C |
| `memory` | `1` for a green name that lists additional memory premises |
| `assumptions`, `premises` | JSON lists of the stated assumptions and of the premises left |
| `blockers`, `calls` | JSON lists of the classes that keep a red name red and of the modules its calls go to |
| `reason` | what certify says of a name it does not certify; for `never`, the class of the reason, a colon and the reason |
| `given` (optional) | `1` if the principal claim assumes that closures passed in as arguments run correctly, `0` if it does not, empty if unknown |
| `worlds`, `member`, `needs`, `stored` (optional, after `given`) | the second claim that the report has in `worlds`: `1` or `0` for `worlds`, empty if unknown; `1` in `member` if the function can be one of the certified functions of such a claim; the JSON lists `needs` and `stored` of the report |
| `callbacks` (optional, after `stored`) | what this claim still asks when the callbacks are certified functions: `certified` (all required functions have certificates in the reports), `program`, `domain`, `needs` or `none`, empty if unknown |

The incoming closure count is a subset of green. Initializers are a separate class. Use the matching module
reports for `given`. The premise list alone can miss the hypothesis. Count an `ArgumentClosuresRun ` premise
or an entry of `closuresRun` with both `reported` and `arguments` true. Only when a report lacks that field, count
`CalleesRun` in `totalReason`. If any green row lacks a flag, the site shows the count as unknown.

For the principal claim, use the `relies` column from
[`callbacks.py --tsv`](../../audit/corpus/callbacks.py). Match each row to the name in its module report.
A callback condition on a different theorem for the same function does not count toward `given`.

The site counts the green functions with `given` that also have `worlds`. The two columns are independent: a claim in
`worlds` does not change `given`, because it holds for callers whose closures all belong to certified functions of one
program, and the report cannot say that a caller has such a program.

`callbacks` is the column `kind` of `audit/corpus/callbacks.py --tsv`. The report of a function names the functions
that its claim needs. The script checks the revision, Lean version, function identities and C digests. It follows these names through all reports to the end, so the value is not in one report
alone. The site counts `certified` and `program` among the green functions with `given`. It counts them only when every
one of these functions has a value.

## Files

- `model.py` reads the census and counts its entries. `layout.py` builds the page
  shell and `markdown.py` renders the guides. `graph.py` builds the dependency graph.
- `Api.lean` extracts declarations from Lean. `reference.py` renders their pages and
  builds the search index. `assets/` holds the styles, logo and browser controls.
- `figures.py` and `figures/` draw the comparisons.
- `pages/` contains templates with placeholders such as `{{num:green}}` and
  `{{blob:README.md}}`. `{{example:RunSort.lean}}` takes the fenced example immediately
  after the matching `<!-- example RunSort.lean -->` comment in the README or `docs/GUIDE.md`.
  Keep each example name unique.
- `classes.json` describes blockers. `sources.json` records figures quoted from documents.
