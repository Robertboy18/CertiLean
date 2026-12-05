#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The requests of the generality measure of `certify --bridge` (README.md of this directory).

  requests.py modules [OUT_DIR]           the modules with an in-scope row, one per line
  requests.py order MODULE ...            MODULE ..., longest corpus run first
  requests.py rows OUT_FILE MODULE ...    the certified rows of MODULE ... as JSON

The rows are read off the corpus reports (audit/corpus/out/<M>.json, read only): every function
whose status is `certified`, with its module and the components of its name (`nameComponents`,
strings and the numbers of a private prefix). A module is in the measure when at least one of its
certified rows is in the release scope of `audit/bridge/certify/scope.py` (`scope.classify`).
`modules` lists them in the order of the corpus reports; `order` prints the modules named by
the seconds of their latest corpus run (`<M>.run.json`), longest first, so that the workers of
`measure.sh` (module k, k+N, ... for worker k) get similar loads; `rows` writes, for the modules named,
the JSON object `{"revision": <the corpus revision, scope.revision>, "rows": [{"module",
"name", "nameComponents"}, ...]}` and exits 1 when a module named has no report or no certified
row.
"""

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import scope  # noqa: E402


def certified(report):
    return [f for f in report.get('functions', []) if f.get('status') == 'certified']


def modules(out):
    """The modules of `out` with at least one certified row in the release scope."""
    return [module for module, report in scope.reports(out)
            if any(scope.classify(f)[0] == scope.IN_SCOPE for f in certified(report))]


def seconds(module):
    """The seconds of the latest corpus run of `module` (0 without a record)."""
    try:
        with open(os.path.join(scope.OUT, f'{module}.run.json')) as f:
            return float((json.load(f).get('latest') or {}).get('seconds') or 0)
    except OSError:
        return 0.0


def main(argv):
    if argv[:1] == ['order']:
        for module in sorted(argv[1:], key=lambda m: -seconds(m)):
            print(module)
        return 0
    if argv[:1] == ['modules']:
        out = argv[1] if len(argv) > 1 else scope.OUT
        for module in modules(out):
            print(module)
        return 0
    if argv[:1] == ['rows'] and len(argv) >= 3:
        target, wanted = argv[1], argv[2:]
        reports = dict(scope.reports(scope.OUT))
        rows, missing = [], []
        for module in wanted:
            functions = certified(reports.get(module, {}))
            if not functions:
                missing.append(module)
            rows += [{'module': module, 'name': f['name'],
                      'nameComponents': f['nameComponents']} for f in functions]
        with open(target, 'w') as f:
            json.dump({'revision': scope.revision(scope.OUT), 'rows': rows}, f, indent=1)
        for module in missing:
            print(f'requests: {module} has no report with a certified row', file=sys.stderr)
        return 1 if missing else 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
