# The site

These scripts build [the site](https://robertboy18.github.io/CertiLean/) (the `gh-pages` branch) from a census of
Init and Std. Set `CENSUS_COMMIT` to the public revision measured by the census. The output is static HTML and inline SVG, with Python 3 and its standard library only.

```sh
python3 scripts/site/build.py --tsv census.tsv --census-commit "$CENSUS_COMMIT" --out ../site
python3 scripts/site/check.py ../site
python3 scripts/site/test_site.py
```

- `build.py` writes the site. `--census-commit` is the commit the census measured, `--commit` the commit the pages
  link to (HEAD by default). The fonts are under the SIL Open Font License and stay on `gh-pages`: the build copies
  them from `origin/gh-pages` or `public/gh-pages`, or from the branch `--fonts` names.
- `check.py` checks a built site. For links within the site and repository, each target is a page, an id or a path of the repository at its commit,
  there is no script, and every number is recounted from the census (`census.tsv` of the site by default) or comes
  from a document the page shows.
- `test_site.py` builds a small census with every category and assumptions, checks it, and checks that `check.py`
  finds a wrong number, a broken link or a script. With `SITE_TSV` and `SITE_CENSUS` set it builds and checks
  that census too.

## The census

A tab-separated table with a header and a row per name, from `lake exe certify --json --blockers` reports of the
modules in the census. An empty field means none. The site lists the names of the class
`never` once, on `never.html`, and leaves them out of every other count and of every percentage.

| Column | Holds |
| --- | --- |
| `module` | the module the name is counted in |
| `name` | the name |
| `dec19` | its category on December 19: `green`, `conditional`, `red`, `noSource`, `missing` or `unreported` |
| `now` | its category: `green`, `initializers` (certified if the initializers of its once cells terminate), `assumed` (green under stated assumptions), `conditional`, `red`, `never` (can never be proved), `missing` (not in its module's report) or `unreported` |
| `level3` | `1` when certify proves Lean source → C correctness |
| `nolevel3` | `partial`, `opaque` or `unsafe` for a green or assumed name without a usable source equation for Lean source → C |
| `memory` | `1` for a green name that lists additional memory premises |
| `assumptions`, `premises` | JSON lists of the stated assumptions and of the premises left |
| `blockers`, `calls` | JSON lists of the classes that keep a red name red and of the modules its calls go to |
| `reason` | what certify says of a name it does not certify; for `never`, the class of the reason, a colon and the reason |
| `given` (optional) | `1` if the theorem assumes that closures passed in as arguments run correctly, `0` if it does not, empty if unknown |
| `worlds`, `member`, `needs`, `stored` (optional, after `given`) | the second claim that the report has in `worlds`: `1` or `0` for `worlds`, empty if unknown; `1` in `member` if the function can be one of the certified functions of such a claim; the JSON lists `needs` and `stored` of the report |
| `callbacks` (optional, after `stored`) | what this claim still asks when the callbacks are certified functions: `certified` (all required functions have certificates in the reports), `program`, `domain`, `needs` or `none`, empty if unknown |

The incoming closure count is a subset of green. Initializers are a separate class. Use the matching module
reports for `given`. The premise list alone can miss the hypothesis. Count an `ArgumentClosuresRun ` premise
or a nonempty `arguments` in `closuresRun`. Only when the report lacks `closuresRun`, also count
`CalleesRun` in `totalReason`. If any green row lacks a flag, the site shows the count as unknown.

The site counts the green functions with `given` that also have `worlds`. The two columns are independent: a claim in
`worlds` does not change `given`, because it holds for callers whose closures all belong to certified functions of one
program, and the report cannot say that a caller has such a program.

`callbacks` is the column `kind` of `audit/corpus/callbacks.py --tsv`. The report of a function names the functions
that its claim needs. The script checks the revision, Lean version, function identities and C digests. It follows these names through all reports to the end, so the value is not in one report
alone. The site counts `certified` and `program` among the green functions with `given`. It counts them only when every
one of these functions has a value.

## Files

- `model.py`: the census and every count of the site; `layout.py`: the page shell; `markdown.py`: the README,
  docs/ROADMAP.md and docs/COMPARISON.md as HTML; `graph.py`: the dependency graph of the groups of modules;
  `figures.py` and `figures/`: the figures of the comparison.
- `pages/`: the pages written by hand, with placeholders (`{{num:green}}`, `{{blob:README.md}}`, ...) that
  `build.py` fills in.
- `classes.json`: what each class of red names means; `sources.json`: the numbers the pages quote from documents.
- `assets/`: the style sheet and the logo.
