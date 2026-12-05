#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The release scope of the bridge (audit/bridge/certify/README.md): of the certified functions
of a corpus (audit/corpus/out/<M>.json, read only), those whose certificate gives
`EndToEnd.Returns program function arguments result` (LeanCodegen/EndToEnd/Refinement.lean) for
every runtime interface and every memory, and the others by the class that excludes them.

  scope.py [OUT_DIR] [--list CLASS]

A certified row is in the scope when one of these holds:

* `Refines.returns`: the row has the theorem `f.codegen.returns`. Certify states it for a
  declaration of the fragments `return`, `straightLine` and `casesLine` (the theorem
  `f.codegen.refines : Refines program function params code (Fragment.Contract fragment)`, which
  quantifies over every runtime interface) when every path of the body returns a scalar
  (`Tactic/Codegen/Verdict.lean`, `Closing.Input.returns`): `Refines.returns` with the contract
  at `literalPrimitives` (`Fragment.contract_literalPrimitives`), scalar arguments
  (`Closing.Input.Ready`) and the run computed by `run` (`run_sound`). Its result is the one of
  the run of the LCNF interpreter; `EndToEnd.Returns.of_totalCorrect`
  (LeanCodegen/Source/Claim.lean) replaces it by the scalar of the Lean definition applied to the
  arguments, `res (f a)`, on a row that also has a scalar `f.codegen.total` at every runtime
  interface (the line `result as the Lean definition applied` below); certify
  states that as `f.codegen.returnsValue`, `∀ a, Returns program function E[a]
  R[f a]` by `EndToEnd.Returns.of_forall_totalCorrect` on the total (before, `∀ a result, Returns
  program function E[a] result → Returns program function E[a] R[f a]`, now its corollary)
  (`returnsValueTheorem?`, Tactic/Codegen/Returns.lean;
  the plain report prints it on a line `  returns the Lean definition applied: ...` and
  the JSON report in the field `returnsValue` (the theorem's name or null); on a report
  without that field (an earlier revision) the count is by the rule certify applies).
* `Returns.of_computes`: a row of the call route (`certificate` `computes`) whose arguments and
  result are scalars at every runtime interface (`level3Scope`). Certify states
  `f.codegen.returns : ∀ x₀ …, Returns program function [scalars of x₀ …] (scalar of f x₀ …)`
  (`Tactic/Codegen/Calls.lean`, `Calls.returnsTheorem`: `EndToEnd.Returns.of_computes` on
  `f.codegen.computes`), the Lean definition `f` applied to the arguments as the result. A report
  of an earlier revision has `f.codegen.computes` without that name: the row is in the scope by
  `EndToEnd.Returns.of_computes`, a theorem for every program, on its `f.codegen.computes`
  (re-classified, detail `... before f.codegen.returns`).
* `f.codegen.returns` of the call-route total: a row of another fragment (`line`) whose
  `f.codegen.total` the call route gives (`callsTotal`, for a body with calls) and that has
  `f.codegen.returns` with scalar arguments and result at every runtime interface (`Verdict.lean`),
  whatever its `level1Scope`: that theorem quantifies over every runtime
  interface and every memory, and its result is `f` applied to the arguments.

The classes are measurements of the reports of one corpus revision, not claims about every
program: a theorem of the library (`Returns.of_computes`, `Returns.of_totalCorrect`) holds for
every program, and a row counts in a class when its report (or the certificate it names) meets
the premises of such a theorem. `EndToEnd.ReturnsAt program runtime ...` is `Returns` at one
runtime interface (`Returns ↔ ∀ runtime, ReturnsAt ...`, `EndToEnd.returns_iff_forall_returnsAt`);
a row at a restricted runtime interface has `ReturnsAt` there and is outside the scope. A row
without `f.codegen.returns` whose `f.codegen.total` has scalar arguments and result states
`f.codegen.returnsAtCalls : ∀ …, ReturnsAtCalls program runtime function [scalars of a] (scalar
of f a)` (`Tactic/Codegen/Returns.lean`, `returnsAtCallsTheorem?`, on
`EndToEnd.ReturnsAtCalls.of_totalCorrect`, a theorem for every program; an earlier report names it
`f.codegen.returnsAt`): every memory and a call continuation (`Continuation.IsCall`), which is
what `EndToEnd.entryProgram_runs_atCalls` needs. That gives `ReturnsAt`, every
continuation, at the same runtime interface (`EndToEnd.ReturnsAt.of_atCalls`,
LeanCodegen/EndToEnd/Runtime/ReturnsAt.lean, on `ClightSemantics.Steps.rebase_returning`), and,
at every runtime interface, `Returns` (`EndToEnd.Returns.of_forall_returnsAtCalls`). Its runtime
interfaces are those of the total: every runtime interface (such a row is in the scope, detail
`Returns.of_forall_returnsAtCalls ...`; class 2a), or, for a total in every
`GeneratedRuntime base`, every runtime interface that meets the helper contracts of
the generated runtime at every external function (`GeneratedRuntime.IncludesOn (fun _ => True)`,
LeanCodegen/EndToEnd/Runtime/IncludesOn.lean, through `EndToEnd.ReturnsAtCalls.of_generatedRuntime`;
class 2b), which `EndToEnd.dispatcher` meets (`GeneratedRuntime.IncludesOn.generatedRuntime`).
The rows of class 2b are outside the scope. A row whose scalar total is
at every runtime interface states `f.codegen.returnsValue : ∀ a, Returns program function [scalars
of a] (scalar of f a)` (`EndToEnd.Returns.of_forall_totalCorrect`) instead of
`f.codegen.returnsAtCalls`, whose statement at each runtime interface is that one restricted to
the call continuations (in the scope, detail `Returns.of_forall_totalCorrect ...`).

A row is excluded by the first of these classes that applies:

1. a heap or once entry premise (the field `premises`: `CountsReady`, `OnceStatics.Warm`,
   `ParametersShaped` and `HeapBelowNext`);
2b. ReturnsAt at every runtime that meets the helper contracts: no `f.codegen.returns`, not of
   the call route (whose rows are in the scope by `Returns.of_computes`), and
   `f.codegen.returnsAtCalls` from a scalar total in every `GeneratedRuntime base`
   (`ReturnsAt.of_atCalls`); at any other restricted runtime interface of the total, the class
   `2c ReturnsAt at <runtime>`. The same from a scalar total at every runtime interface is in the
   scope (`Returns.of_forall_returnsAtCalls`; in an earlier report, class 2a; such a row
   states `f.codegen.returnsValue` instead, `Returns.of_forall_totalCorrect`). A report of an earlier
   revision (`f.codegen.returnsAt`, or no such theorem with a scalar total) is re-classified,
   detail `... before f.codegen.returnsAtCalls`;
2. a restricted runtime interface or memory (`level1Scope` other than `every runtime interface`:
   `EndToEnd.dispatcher`, the initial memory of the ground route, the big-number contracts, the
   generated-main data runtime, `IsScalarRuntimeLayer.extend`);
3. non-scalar arguments or result (a row of the refines route without `f.codegen.returns`, whose
   result is a tagged `Nat` or a type that is not `Bool`, an unsigned integer type or an
   enumeration; a row of the call route with a non-scalar argument or result);
4. another premise: none is known; the script prints such a row as unclassified.

It prints the revision of the reports (the commit of the most `ok` runs) and the counts, and exits 1 when a certified row is in no class.
`--list CLASS` prints the rows of the class whose name starts with CLASS instead.
"""

import collections
import glob
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.normpath(os.path.join(HERE, '..', '..', 'corpus', 'out'))
EVERY = 'every runtime interface'
REFINES = ('return', 'straightLine', 'casesLine')
IN_SCOPE = 'in scope'
GENERATED = 'GeneratedRuntime'
AT_RUNTIMES = (EVERY, GENERATED)
AT_CALLS = {
    GENERATED: '2b ReturnsAt at every runtime that meets the helper contracts',
}


def reports(out):
    """The module reports of `out`: (module, report) for each `<M>.json` that is not a run
    record or a causes file."""
    for path in sorted(glob.glob(os.path.join(out, '*.json'))):
        if path.endswith('.run.json') or path.endswith('.causes.json'):
            continue
        with open(path) as f:
            yield os.path.basename(path)[:-len('.json')], json.load(f)


def revision(out):
    """The commit of the most run records whose latest run ended `ok` (None without records)."""
    tally = collections.Counter()
    for path in glob.glob(os.path.join(out, '*.run.json')):
        with open(path) as f:
            latest = json.load(f).get('latest') or {}
        if latest.get('status') == 'ok' and latest.get('commit'):
            tally[latest['commit']] += 1
    return tally.most_common(1)[0][0] if tally else None


def premises(function):
    """The premises of the theorem of `function` (the field `premises`; for a counted row of a
    report without it, `CountsReady` read off `totalReason`)."""
    value = function.get('premises')
    if isinstance(value, list):
        return [str(entry) for entry in value if entry]
    if value:
        return [str(value)]
    if 'premises' not in function and function.get('fragment') == 'counted':
        m = re.search(r'premise (CountsReady \d+ at the entry)', function.get('totalReason') or '')
        return [m.group(1) if m else 'CountsReady at the entry']
    return []


def premise_name(text):
    """The head constant of a premise text, e.g. `CountsReady` of `CountsReady entry`."""
    return text.split()[0] if text.split() else text


def has_returns(function):
    return any(t.endswith('.codegen.returns') for t in function.get('theorems', []))


def has_returns_at_calls(function):
    return any(t.endswith('.codegen.returnsAtCalls') for t in function.get('theorems', []))


def has_returns_at(function):
    """`f.codegen.returnsAtCalls`, or `f.codegen.returnsAt` of an earlier report."""
    return has_returns_at_calls(function) or \
        any(t.endswith('.codegen.returnsAt') for t in function.get('theorems', []))


def scalar_at(level3, runtimes):
    """The arguments and result of the total are scalars, at a runtime of `runtimes`."""
    inputs = level3.get('inputs')
    return level3.get('runtime') in runtimes and inputs is not None and \
        all(i == 'scalar' for i in inputs) and level3.get('output') == 'scalar'


def scalar_every(level3):
    """The arguments and result of the total are scalars at every runtime interface."""
    return scalar_at(level3, (EVERY,))


def classify(function):
    """(class, detail) of the certified `function`; class None when no class applies."""
    fragment = function.get('fragment')
    given = premises(function)
    if given:
        names = sorted({premise_name(p) for p in given})
        return '1 heap or once entry premise', ' + '.join(names)
    level3 = function.get('level3Scope') or {}
    if fragment not in REFINES and fragment != 'calls' and has_returns(function) and \
            function.get('total') and scalar_every(level3):
        return IN_SCOPE, f'f.codegen.returns of the call-route total ({fragment})'
    scope = function.get('level1Scope')
    if not has_returns(function) and function.get('certificate') != 'computes' and \
            (has_returns_at(function) or
             (function.get('total') and scalar_at(level3, AT_RUNTIMES))):
        runtime = level3.get('runtime')
        if runtime == EVERY and function.get('returnsValue'):
            # `f.codegen.returnsValue` replaces `f.codegen.returnsAtCalls`
            # at a scalar total at every runtime interface
            return IN_SCOPE, f'Returns.of_forall_totalCorrect on f.codegen.total, ' \
                f'f.codegen.returnsValue ({fragment}, refines at {scope})'
        current = has_returns_at_calls(function) or \
            (has_returns_at(function) and runtime != GENERATED)
        before = '' if current else ', before f.codegen.returnsAtCalls'
        if runtime == EVERY:
            return IN_SCOPE, f'Returns.of_forall_returnsAtCalls on f.codegen.returnsAtCalls ' \
                f'({fragment}, refines at {scope}{before})'
        cls = AT_CALLS.get(runtime, f'2c ReturnsAt at {runtime}')
        return cls, f'{fragment}, refines at {scope}{before}'
    if scope != EVERY:
        return '2 restricted runtime interface or memory', str(scope)
    if fragment in REFINES:
        if has_returns(function):
            return IN_SCOPE, f'Refines.returns ({fragment})'
        output = level3.get('output')
        if output:
            return '3 non-scalar arguments or result', f'result {output}'
        if 'is not Bool, an unsigned integer type or an enumeration' in \
                (function.get('totalReason') or ''):
            return '3 non-scalar arguments or result', \
                'result type not Bool, an unsigned integer type or an enumeration'
        return None, f'{fragment} without returns'
    if fragment == 'calls' and function.get('certificate') == 'computes':
        inputs, output = level3.get('inputs'), level3.get('output')
        if scalar_every(level3):
            if has_returns(function):
                return IN_SCOPE, 'Returns.of_computes, f.codegen.returns (calls)'
            return IN_SCOPE, 'Returns.of_computes on f.codegen.computes (calls), ' \
                'before f.codegen.returns'
        if inputs is not None and output:
            return '3 non-scalar arguments or result', \
                f'call route, inputs {inputs}, result {output}'
        return None, 'call route without level3Scope'
    return None, f'fragment {fragment}'


def lean_result(function, detail):
    """How the result of `Returns` of an in-scope row is the Lean definition applied: the detail
    of the line `result as the Lean definition applied`, or None when it is only the result of
    the LCNF interpreter. A `Refines.returns` row counts by its JSON field `returnsValue` (the
    name of `f.codegen.returnsValue` or null) when the report has it, by the rule of
    `returnsValueTheorem?` (a scalar total at every runtime interface) otherwise."""
    if detail.startswith('Returns.of_forall_returnsAtCalls'):
        return 'by its statement (f.codegen.returnsAtCalls, Returns.of_forall_returnsAtCalls)'
    if detail.startswith('Returns.of_forall_totalCorrect'):
        return 'by its statement (f.codegen.returnsValue, Returns.of_forall_totalCorrect)'
    if not detail.startswith('Refines.returns'):
        return 'by its statement (f.codegen.returns or Returns.of_computes)'
    if 'returnsValue' in function:
        return 'f.codegen.returnsValue (Returns.of_forall_totalCorrect on f.codegen.total)' \
            if function['returnsValue'] else None
    level3 = function.get('level3Scope') or {}
    if function.get('total') and scalar_every(level3):
        return 'f.codegen.returnsValue (Returns.of_forall_totalCorrect on f.codegen.total)'
    return None


def main(argv):
    out, listing = OUT, None
    args = list(argv)
    if '--list' in args:
        i = args.index('--list')
        listing = args[i + 1]
        del args[i:i + 2]
    if args:
        out = args[0]
    rows = [(module, f) for module, report in reports(out)
            for f in report.get('functions', []) if f.get('status') == 'certified']
    tally = collections.Counter()
    classes = collections.Counter()
    applied = collections.Counter()
    unclassified = []
    for module, f in rows:
        cls, detail = classify(f)
        if cls is None:
            unclassified.append((module, f.get('name'), detail))
            continue
        if listing is not None:
            if cls.startswith(listing) or cls.split(' ', 1)[-1].startswith(listing):
                print(f'{module}\t{f.get("name")}\t{detail}')
            continue
        tally[(cls, detail)] += 1
        classes[cls] += 1
        if cls == IN_SCOPE:
            applied[lean_result(f, detail) or 'the result of the LCNF interpreter only'] += 1
    if listing is not None:
        return 0
    print(f'# scope: {out}, revision {revision(out)}')
    print(f'certified rows: {len(rows)}')
    for cls in sorted(classes, key=lambda c: (c != IN_SCOPE, c)):
        label = 'Returns for every runtime and memory' if cls == IN_SCOPE else \
            f'excluded: {cls.split(" ", 1)[1]}'
        print(f'{label}: {classes[cls]}')
        if cls in AT_CALLS.values() or cls.startswith('2c '):
            print('  (ReturnsAtCalls, so ReturnsAt by ReturnsAt.of_atCalls: every memory and '
                  'continuation, at those runtime interfaces)')
        for (c, detail), n in sorted(tally.items(), key=lambda kv: (-kv[1], kv[0])):
            if c == cls:
                print(f'  {n}\t{detail}')
        if cls == IN_SCOPE:
            print('  of them, the result as the Lean definition applied: '
                  f'{sum(n for k, n in applied.items() if not k.startswith("the result of"))}')
            for detail, n in sorted(applied.items(), key=lambda kv: (-kv[1], kv[0])):
                print(f'    {n}\t{detail}')
    print(f'unclassified: {len(unclassified)}')
    for module, name, detail in unclassified[:20]:
        print(f'  {module}\t{name}\t{detail}')
    return 1 if unclassified else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
