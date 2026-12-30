# The CertiLean site

The [site](https://robertboy18.github.io/CertiLean/) covers the installed Lean toolchain.
It uses one row per reported name, including declarations without a separate compilation
target. The HTML and SVG files are static. Search and graph controls use local scripts.

## Build the coverage table

Use the checkout measured by `certify`. [Coverage](../../docs/COVERAGE.md) defines the
verdicts. The driver lists all modules in the toolchain, including standalone programs.

```sh
export CENSUS_COMMIT=$(git rev-parse HEAD)
lake build CertiLean CertiLeanCertify certify
lake env python3 scripts/run_census.py --toolchain reports
lake env python3 scripts/site/reports.py reports --out coverage
export TABLE=coverage/census.tsv
```

`reports.py` requires one complete report per module and checks the revision, toolchain,
function names, status totals and proof axioms. Use `--workers N` to compress reports in
parallel. With `--retries DIR`, a selected rerun can add a proof for a blocked function.
The export checks that its declaration agrees, keeps both reports and marks the row.
Use `--members DIR` for additional evidence about callbacks.

The resulting directory contains the table, `inventory.json` and the compressed reports.
Keep them together. The inventory records SHA-256 digests, modules with zero entries,
compiler dependencies and shared input conditions. The reports retain the full theorem
names and diagnostics. For example, read `reports/Lake/Build/Trace.json.xz` with `xz -dc`.

## Refresh the figures

The site build writes `assets/levels.svg`, `assets/coverage.svg` and
`coverage/report.md` next to the measured table. The guides link to those files.
Check the output after building the site.

```sh
python3 scripts/site/snapshot.py --tsv "$TABLE" --census-commit "$CENSUS_COMMIT" --out ../site
python3 audit/decide/native/run.py report
python3 -B -m unittest discover -s audit/decide/native -p 'test_report.py'
```

The area chart shows the six largest areas and pools the rest. Dark green counts
source proofs among green results. The level chart counts proofs independently
of the verdict. `check.py` checks both charts against a separate count of the rows.

To embed a short summary in another guide, put `<!-- census -->` and
`<!-- /census -->` on separate lines. Add `--embed GUIDE.md --write` to the
snapshot command. Without `--write` the command only checks the files.

`run.py report` regenerates `goals.svg`, `replacement.svg`, `timing.svg` and `results.md`
from saved results. It also reads the paired timings in `goals.csv` to draw `paired.svg`.
It does not rerun any Lean benchmark. Keep the measured revisions and
the distinction between uses, eligible goals and jointly solved goals in the captions.


## Build and check the site

Run these commands at the documentation revision. Set up [CompCert4Lean](../../packages/Asm/README.md),
[Meta’s Lean CompCert](../../packages/MetaAsm/README.md) and the
[FloatLib packages](../../packages/Float/README.md) before a full export.

```sh
python3 scripts/site/api.py --packages --out ../lean-api
python3 scripts/site/build.py --tsv "$TABLE" --census-commit "$CENSUS_COMMIT" \
    --api ../lean-api --interactive --out ../site
python3 scripts/site/check.py --tsv "$TABLE" ../site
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
  module or function. The index loads on the first search. The dependency graph
  has zoom controls and links to the groups it shows. For a script-free build, omit
  `--interactive`. Omit `--api` for a preview without the Lean reference.
- `check.py` checks internal links, repository files and anchors. It verifies the
  approved local scripts against the source files and checks their integrity hashes.
  It also checks the source proof index, coverage chart, dependency graph and decision
  plots against the coverage table and measured results.
- `test_site.py` builds fixtures and checks that corrupt numbers, links, scripts
  and indexes are rejected. To test the complete table, set `SITE_TSV` and `SITE_CENSUS`.

## Reading the table

- `module` and `name` identify the entry. `now` gives its verdict. A declaration without
  its own code has the value `never` and a reason. Every blocked target remains in the denominator.
- `proof` gives the principal certificate kind. Level 1 counts `refines` or
  a separate `bodyRefinement` for the same function. The latter has its own
  `bodyScope`, `bodyPremises` and `bodyDomains`. A nonempty `source` marks Level 2,
  including direct proofs. These levels overlap. `theorem` and `sourceTheorem`
  identify the selected statements.
- `runtime`, `inputs`, `output` and `domains` describe their scope. Look up the domain
  keys in the inventory. `memory` and `given` flag extra memory and callback requirements.
  `assumptions` and `premises` give separate obligations.
- `fragment` names the successful route. `totalReason` explains why a source proof
  is missing when the route provides a reason. `blockers` and `reason` explain rejections.
- `calls` links related modules. `worlds`, `member`, `needs`, `stored` and `callbacks`
  describe closure certificates. `retry` links a function to its selected rerun.
  `header` identifies a runtime header proof. `externSymbol` is the symbol
  of a separately supplied implementation. For unresolved symbols, `boundary`
  distinguishes Lean exports, runtime wrappers, rejected matches, math library
  functions and other linked code. [Providers.lean](Providers.lean) uses the
  linker's checks to find `providerModule` and `provider` or report `providerError`.
  These links never change a verdict.
- `model.py` reads the table. `check.py` recounts the rows independently and verifies
  the rendered pages. The reference follows the module hierarchy, for example
  `api/CertiLean/Tactic/Axioms.html`.
