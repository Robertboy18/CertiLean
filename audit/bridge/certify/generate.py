# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The Rocq side of `certify --bridge` (README.md, steps 5 and 6).

    python3 audit/bridge/certify/generate.py <work> <joined> <Module> <function> <arguments> ...

For each request (a triple, as `run.sh` takes it) whose log `<work>/log/certify-<tag>.log` has the
line `bridge <function>: every argument of ...` of `certify --bridge`, it writes
`<work>/rocq/Certify<i>_<last>.v`: the entry `entry_at a` (`BridgeGeneralEntry.Entry`) of the
literals at every argument `a` (`b.arguments a`, `b.result a`, `b.word a`, with
`b = <function>.codegen.bridge`), the composite environment of `b.input` and `entry_check` at the
point `b.point` (the arguments of the request) with every external function admitted, by
computation, and `end_to_end : Box b.Runs -> forall a, entry_behaves (entry_at a)`, one
application of the joined theorem `<joined>` (`entry_runs_arguments`, compose/ShortPath.v) at the
point, under the imported statement `b.Runs` (the run of the entry program at every argument,
which Lean's kernel proves from `<function>.codegen.total` as `b.runs`). Its conclusion, at every
argument `a`, is the behaviour with the exit code `uint32_of_lean (b.word a)`, the word of the Lean
definition applied to `a`.  It covers every argument, not one call; the point only fixes where
`entry_check` is evaluated.  The same file is made for every request: nothing in it depends on
the function beyond the names of its constants, at an `int`, a `long` and a pointer return type
alike (the Rocq `Entry` has no return type field; certify prints the entry line
`bridge <function>: entry ...` for every bridged request, and a log without it is an error), nor
on the value of the point: no step reads it, and the four equations of the fields
that do not depend on the argument are `eq_refl` of the literal constants (`b.input`, `b.callee`,
`b.temp`, `b.function`), so no unification or kernel conversion compares `entry_at a` with the
entry at the point (which reduces the point's value in rocq-lean-import's unary `Nat`: at
uint64:4294967298 it did not finish).

Next to the instances it writes `<work>/rocq/bind.txt`, the (theorem, statement) pairs of the
premises that Rocq imports from Lean, for audit/bridge/scripts/bind_statement.py: two lines per instance, in the order of the instances, with three fields separated by
one space, the Lean theorem that the kernel checked, the Lean statement that Rocq imports (the
type of the theorem), and the module to export the theorem from: `<function>.codegen.bridge.runs
<function>.codegen.bridge.Runs BridgeCertify.<tag>` (the premise `Box {B}_Runs` of the
instance's end_to_end), then `BridgeCertifyEntry.<name>_runs BridgeCertifyEntry.<name>_Runs
BridgeCertifyEntries` (the premise `Box BridgeCertifyEntry_<name>_Runs` of the row's release
application, release.py).  compose.sh binds every pair with
audit/bridge/certify/evidence.py bind.

It also writes `<work>/compose.sh`, a copy of audit/bridge/compose/run.sh (not
edited) with the bridge modules `BridgeCertify.<tag>` on the Lean path and in the export, their
statements and literals as roots (with BridgeCertifyEntry.<name> and <name>_Runs), the check that
the proofs are not exported, the binding of the pairs of rocq/bind.txt, the generated files
after ToneEntry in the files compiled, and, in place of the checks after the compile loop, the
assumption check of each `end_to_end` in fail mode.  Each edit asserts its anchor, so a change of
compose/run.sh that moves one fails here and not later.  With `CERTIFY_REFUSED=<file>` in its
environment (rows.sh), compose.sh refuses an instance whose assumption check fails
instead of failing: it writes the line `<instance>\t<class>\t<detail>` of `rows.py refusal` to the
file, checks the other instances and exits 0 (the file empty when none is refused).

    python3 audit/bridge/certify/generate.py --frontend <work> <helpers>

writes
`<work>/frontend.sh`, the row compose on through the front-end phase: compose/FrontendTable.v and the
part of its Require closure that compose/run.sh compiles after its files loop (frontend_closure: each
file from the directory that compose/run.sh copies it from, audit/compcert or audit/bridge/compose,
with run.sh's own `sed -i` edits of it; NamesWrapOfWrap.v from frontend/typedef_names.py as run.sh
makes it; HelperExports.<P> from `<helpers>`, helper_exports.sh's generated sources, bound by
sha256 to the files read here), compiled against the row compose's own Bridge.ImportStep in
`<work>/compose` (Bridge.<P>), its HelperExports.<P> in `<work>/helper-exports`, and Frontend.<P>
from build/frontend/c4, the world of c4.sh and c5.sh --table at BRIDGE_BUILD=<work>/compose, where
the row files Entry<rowid>.v and Release<rowid>.v are compiled (so it runs after c5.sh); then the
Print Assumptions of FrontendTable.big_nat_satisfiable in fail mode, as run.sh's pa_check does.  A
Rocq file can then load the row's Entry<rowid> and Bridge.FrontendTable together (one ImportStep):
release.py's Sat<rowid>.<tag>_adm_sat applies big_nat_satisfiable at the row's own table.
"""
import hashlib
import pathlib
import re
import shlex
import subprocess
import sys


def rocq(name):
    """The name of the imported Lean constant `name` in Rocq (ShortPath.v's `L`)."""
    return "L." + name.replace(".", "_")


def tag_of(module):
    """`Bridge.tagOf`: the module's name with each character that is not an ASCII letter or digit
    written `_<hex>_`, its code point in lowercase hexadecimal (`.` is `_2e_`)."""
    return re.sub(r"[^A-Za-z0-9]", lambda m: "_%x_" % ord(m.group()), module)


def rocq_file(joined, module, function, arguments):
    """The text of the generated instance for one request."""
    b = function + ".codegen.bridge"
    B = rocq(b)
    return f"""(** Generated by audit/bridge/certify/generate.py from the log of [lake exe certify
    --bridge {function} {arguments} {module}]: one application of the joined theorem
    [{joined}] (compose/ShortPath.v) at every argument of [{function}].  This file covers every
    argument, not one call; [{arguments}] is the point at which [entry_check] is evaluated.  The
    script makes the same file for every request.

    - [entry_at a]: the entry ([BridgeGeneralEntry.Entry]) of the literal input [{b}.input] (the
      input of [{function}.codegen.program], our Clight program of the emitted C,
      [Evaluation.Valid.program], not the program that ccomp's front end makes of the C file), the
      literal function, callee, entry and temporary, and at the argument [a] the arguments
      [{b}.arguments a], the result [{b}.result a] and the word [{b}.word a] of [{function}]
      applied to [a].
    - [composite_env]: the composite environment of the input, by computation.
    - [entry_checked]: [entry_check] at the entry of the point [{b}.point] with every external
      function admitted, by computation (the run is at [Bridge.External.no_runtime], External.v).
    - [end_to_end]: under the imported statement [{b}.Runs] (which Lean's kernel proves from
      [{function}.codegen.total] as [{b}.runs], at every runtime interface), at every argument
      [a], the entry program translates to a Clight program [cq], and for every Asm program [tp]
      with CompCert's two facts as premises, [Terminates E0 (uint32_of_lean ({b}.word a))] is a
      behaviour of [Asm.semantics tp] and its only behaviour ([entry_behaves]). *)
From compcert Require Import Coqlib Maps Errors Integers Values AST Ctypes Clight Globalenvs Events.
From compcert Require Smallstep Behaviors Asm.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function Bridge.Value Bridge.Memory Bridge.Program
  Bridge.EvalExpr Bridge.Offsets Bridge.Access Bridge.Scalar Bridge.Statement Bridge.Call Bridge.Layout Bridge.Emitted
  Bridge.ShortPath Bridge.EntryCheck Bridge.External.

Local Abbreviation LTypes := L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes.

(** * The entry at every argument *)

Definition entry_at a : L.BridgeGeneralEntry_Entry :=
  L.BridgeGeneralEntry_Entry_mk {B}_input {B}_callee {B}_entry {B}_temp {B}_function
    ({B}_arguments a) ({B}_result a) ({B}_word a).

Lemma composite_env : exists ce, build_composite_env (list_of_lean composite_of_lean (LTypes {B}_input)) = OK ce.
Proof.
  destruct (build_composite_env (list_of_lean composite_of_lean (LTypes {B}_input))) as [ce|e] eqn:B;
    [exists ce; reflexivity|].
  exfalso. first
    [ match type of B with ?l = ?r => let l' := eval hnf in l in change (l' = r) in B end; discriminate B
    | lazy in B; discriminate B ].
Qed.

Lemma entry_checked :
  entry_check (fun _ _ _ _ => true) {B}_input (entry_function (entry_at {B}_point)) = true.
Proof. unfold entry_check. with_strategy transparent [Archi.ptr64] lazy. reflexivity. Qed.

(** * The instance of [{joined}] *)

Theorem end_to_end : Box {B}_Runs -> forall a, entry_behaves (entry_at a).
Proof.
  intros [H] a.
  (* The four fields that do not depend on the argument (input, callee, temporary and function):
     each equation is [eq_refl] of the literal constant itself, so neither the unifier nor the
     kernel compares [entry_at a] with [entry_at {B}_point].  That comparison takes the argument
     [a] apart against the point (eta of the imported structures down to the point's value, the
     [Nat] of the literal modulo 2^width), and rocq-lean-import's [Nat] is unary: at a point with
     a large value (the UInt64 4294967298) it does not finish.  No step of this file reads the
     value of the point: [entry_check] reads the constants of the entry only through their types
     ([entry_check_arguments], EntryCheck.v). *)
  refine ({joined} (entry_at {B}_point) (fun _ _ _ _ => true) composite_env entry_checked
    (entry_at a) (eq_refl {B}_input) (eq_refl {B}_callee) (eq_refl {B}_temp) (eq_refl {B}_function)
    _ (box _ (H a))).
  (* The Clight types of the arguments at [a] and at the point: the encoding of a scalar fixes
     its type, so both sides compute to one list, without the values of the arguments. *)
  with_strategy transparent [Archi.ptr64] lazy. reflexivity.
Qed.

Check entry_checked.
Check end_to_end.
Print Assumptions end_to_end.
"""


def replace_once(text, old, new, what):
    """`text` with the one occurrence of `old` replaced; exit 1 when it is not there once."""
    if text.count(old) != 1:
        sys.exit(f"compose/run.sh: the anchor of {what} is there {text.count(old)} times, not once")
    return text.replace(old, new)


# The constants of `b = f.codegen.bridge` that the export takes as roots (the statement `b.Runs` and
# the literals it uses) and the proofs it must not export.
STATEMENTS = ("Runs", "input", "function", "callee", "entry", "temp", "arguments", "result", "word",
              "point", "pointArguments", "pointResult", "pointWord")
PROOFS = ("runs", "runsAtPoint", "pointResult_eq", "code", "input_eq", "member", "namesNodup",
          "fresh", "parameterTypes", "converted")


def roots(function):
    """(statements, proofs): the constants of `function`'s bridge declarations that the export
    takes as roots and the ones it must not export."""
    b = function + ".codegen.bridge"
    return ([f"{b}.{s}" for s in STATEMENTS],
            [f"{b}.{s}" for s in PROOFS] + [f"{function}.codegen.{s}" for s in ("total", "program", "input")])


def compose(root, joined, requests, names):
    """The text of the patched copy of compose/run.sh."""
    text = (root / "audit/bridge/compose/run.sh").read_text()
    text = replace_once(text, "\nwork=build/compose\n", "\nwork=build/bridge/certify/compose\n", "work")
    text = replace_once(text, "\nlean_path=$(lake env printenv LEAN_PATH)\n",
                        "\nlean_path=$(lake env printenv LEAN_PATH):$root/build/bridge/certify/lean\n",
                        "lean_path")
    text = replace_once(text, '\ncp audit/bridge/rocq/*.v "$work/"\n',
                        '\ncp audit/bridge/rocq/*.v "$work/"\ncp build/bridge/certify/rocq/Certify*.v "$work/"\n',
                        "the copy of rocq/*.v")
    lit = ('  echo "lean $m: ok, $(tail -1 "$work/log/lean-$m.log")"\ndone\n')
    theorems = " ".join(f"--theorem BridgeCertifyEntry.{n}_runs" for n in names)
    # A Lean name in the generated shell text is one word: shlex.quote leaves a name of letters,
    # digits and `._` as it is and quotes one with another character (`Bool.and'`).
    words = lambda names: " ".join(shlex.quote(n) for n in names)  # noqa: E731
    entries = f"""# certify --bridge (audit/bridge/certify/generate.py): the Rocq Entry of each request at its
# point (BridgeCertifyEntry.<name>) and its Entry.Runs proof from b.runsAtPoint, no axiom but
# Lean's three.  One command, audit/bridge/certify/evidence.py run,
# compiles the module, checks those axioms and appends to the log the sha256 of the source, of
# the .olean that it wrote and of every module of the import closure that the module's last
# #eval prints (the files that Lean loaded, none changed since the start); release.py recomputes
# them.  The #eval also prints the search path, and
# evidence.py checks that each printed file is its module's resolution over it (Lean's rule) and
# that the printed imports are the transitive closure of the .olean's own header imports.
cp build/bridge/certify/entries/BridgeCertifyEntries.lean "$work/lit/BridgeCertifyEntries.lean"
python3 audit/bridge/certify/evidence.py run --name BridgeCertifyEntries \\
  --log "$work/log/lean-BridgeCertifyEntries.log" --source "$work/lit/BridgeCertifyEntries.lean" \\
  --olean "$work/lit/BridgeCertifyEntries.olean" --root lit="$work/lit" \\
  --root certify="$root/build/bridge/certify/lean" --root lake="$root/.lake/build/lib/lean" \\
  --root toolchain="$(lean --print-prefix)/lib/lean" \\
  {theorems} -- \\
  env LEAN_PATH="$lean_path:$work/lit" $time_cmd lean --root="$work/lit" -o "$work/lit/BridgeCertifyEntries.olean" \\
  "$work/lit/BridgeCertifyEntries.lean" || exit 1
"""
    text = replace_once(text, "\n" + lit, "\n" + lit + entries, "the lit loop")
    _, bridges = entries_imports(requests)
    modules = " ".join(bridges + ["BridgeCertifyEntries"])
    export = text.index('"$export_bin"')
    separator = text.index(" -- \\\n", export)
    text = text[:separator] + " " + modules + text[separator:]
    statements, proofs = [], []
    for _, function, _ in requests:
        exported, hidden = roots(function)
        statements += exported
        proofs += hidden
    statements += [f"BridgeCertifyEntry.{name}{s}" for name in names for s in ("", "_Runs")]
    proofs += [f"BridgeCertifyEntry.{name}_runs" for name in names]
    text = replace_once(text, '  > "$work/out/step.ndjson" 2> "$work/log/export-step.log"\n',
                        "  " + words(statements) + ' \\\n  > "$work/out/step.ndjson" 2> "$work/log/export-step.log"\n',
                        "the end of the roots")
    checks = (f'for c in {words(statements)}; do\n'
              '  [ -n "$(line $c)" ] || { echo "step.ndjson: $c is not exported"; exit 1; }\n'
              'done\n'
              f'for c in {words(proofs)}; do\n'
              '  [ -z "$(line $c)" ] || { echo "step.ndjson: $c is exported (only the statement should be)"; exit 1; }\n'
              'done\n'
              f'echo "export step (certify --bridge): {len(statements)} statements and literals exported, '
              f'{len(proofs)} proofs and certificates not exported"\n')
    oleans = " ".join(f'--olean {m}="$root/build/bridge/certify/lean/{m.replace(".", "/")}.olean"'
                      for m in sorted({"BridgeCertify." + tag_of(module) for module, _, _ in requests}))
    checks += f"""# certify --bridge (generate.py): each Lean theorem of
# rocq/bind.txt bound to the statement that Rocq imports from step.ndjson, b.runs to b.Runs (the
# premise Box L.<B>_Runs of the instance's end_to_end) and BridgeCertifyEntry.<name>_runs to
# <name>_Runs (the premise Box Runs of the release application): the one command evidence.py
# bind exports each theorem alone, runs bind_statement.py --list on the pairs and appends to the
# log the sha256 of step.ndjson, of each module's .olean and of each proof export.
# bind sets the exporter's LEAN_PATH and LEAN_SYSROOT itself (the Lean
# run's search path) and checks before the export that each module, and every module of its
# closure, resolves there to the file that the Lean run of --run loaded and hashed.
python3 audit/bridge/certify/evidence.py bind --name certify --log "$work/log/bind-certify.log" \\
  --pairs "$root/build/bridge/certify/rocq/bind.txt" --step "$work/out/step.ndjson" --dir "$work/out" \\
  --run "$work/log/lean-BridgeCertifyEntries.log" --lean-path "$lean_path:$work/lit" \\
  --sysroot "$(lean --print-prefix)" --root lit="$work/lit" --root certify="$root/build/bridge/certify/lean" \\
  --root lake="$root/.lake/build/lib/lean" --root toolchain="$(lean --print-prefix)/lib/lean" \\
  --olean BridgeCertifyEntries="$work/lit/BridgeCertifyEntries.olean" {oleans} \\
  -- $time_cmd "$export_bin" || exit 1
"""
    text = replace_once(text, '\nsed -i "s/@CHAR_LINE@/', "\n" + checks + 'sed -i "s/@CHAR_LINE@/', "the split lines")
    files = text.index('\nfiles="')
    closing = text.index('"', files + len('\nfiles="'))
    text = text[:closing] + " " + " ".join(names) + text[closing:]
    loop = text.index("\nfor f in $files; do\n")
    done = text.index("\ndone\n", loop) + len("\ndone\n")
    # The three paths through compose.sh's own variable $root (run.sh's `root=$(cd "$(dirname
    # "$0")/../../.." && pwd)`), never this run's absolute root, so that compose.sh is the same bytes at every root
    # (two worktrees of one tree give one md5)
    trusted = '"$root/audit/bridge/compose/trusted-assumptions.txt"'
    script = '"$root/audit/bridge/scripts/check_assumptions.py"'
    rows_py = '"$root/audit/bridge/certify/rows.py"'
    tail = f"""# certify --bridge (audit/bridge/certify/run.sh): the assumption check of each generated
# instance of {joined} in fail mode, as compose/run.sh checks its theorems.  Per-row refusal:
# with CERTIFY_REFUSED set to a file
# (rows.sh), an instance whose check fails is not a failure of the script: the line
# `<instance>\t<class>\t<detail>` of rows.py refusal (the unlisted assumptions, counted by kind
# and grouped by name family) is appended to that file, the instance is skipped and the
# others are checked; unset (run.sh rocq), the first failing check fails the script.
[ -z "${{CERTIFY_REFUSED-}}" ] || : > "$CERTIFY_REFUSED"
refused=""
for c in {" ".join(names)}; do
  grep -q '^end_to_end' "log/$c.log" || {{ echo "$c.v: the Check of end_to_end is missing"; exit 1; }}
  printf 'Require Bridge.%s.\\nPrint Assumptions Bridge.%s.end_to_end.\\n' "$c" "$c" > "PA_$c.v"
  # shellcheck disable=SC2086
  rocq compile -test-mode -w -register-all $includes "PA_$c.v" > "log/PA_$c.log" 2>&1 ||
    {{ echo "rocq PA_$c: FAILED"; cat "log/PA_$c.log"; exit 1; }}
  python3 {script} --locate-queries {trusted} "log/PA_$c.log" "$c" > "LOC_$c.v"
  : > "log/LOC_$c.log"
  if grep -q '^Locate ' "LOC_$c.v"; then
    # shellcheck disable=SC2086
    rocq compile -test-mode -w -register-all $includes "LOC_$c.v" > "log/LOC_$c.log" 2>&1 ||
      {{ echo "rocq LOC_$c: FAILED"; cat "log/LOC_$c.log"; exit 1; }}
  fi
  if ! python3 {script} {trusted} "log/PA_$c.log" fail "log/LOC_$c.log" > "log/assumptions-$c.txt"; then
    cat "log/assumptions-$c.txt"
    if [ -n "${{CERTIFY_REFUSED-}}" ]; then
      why=$(python3 {rows_py} refusal "log/assumptions-$c.txt") ||
        {{ echo "rows.py refusal: FAILED at $c.end_to_end"; exit 1; }}
      printf '%s\t%s\n' "$c" "$why" >> "$CERTIFY_REFUSED"
      refused="$refused $c"
      echo "assumption check (fail) $c.end_to_end: refused (CERTIFY_REFUSED): $(printf '%s' "$why" | tr '\\t' ' ')"
      continue
    fi
    echo "assumption check: FAILED at $c.end_to_end"; exit 1
  fi
  echo "assumption check (fail) $c.end_to_end: $(head -1 "log/assumptions-$c.txt")"
  echo "--- log/$c.log (Check and Print Assumptions):"
  cat "log/$c.log"
done
if [ -n "$refused" ]; then
  echo "certify bridge: $(( {len(names)} - $(echo $refused | wc -w) )) of {len(names)} instances of {joined} checked in fail mode with 0 assumptions not in compose/trusted-assumptions.txt, each at every argument; refused at their assumption check (CERTIFY_REFUSED):$refused; ImportStep (Error Mode Fail): $n entries imported, 0 skipped"
  exit 0
fi
echo "certify bridge: ok, {len(names)} instances of {joined} ({" ".join(names)}), each at every argument, in fail mode with 0 assumptions not in compose/trusted-assumptions.txt; ImportStep (Error Mode Fail): $n entries imported, 0 skipped"
"""
    return text[:done] + tail


def entries_imports(requests):
    """The imports of BridgeCertifyEntries, in its order: (the modules of compose.sh's lit/, certify's bridge modules
    BridgeCertify.<tag>, sorted)."""
    return ["BridgeGeneralEntry"], sorted({"BridgeCertify." + tag_of(module) for module, _, _ in requests})


def entries_file(requests, names):
    """The Lean module BridgeCertifyEntries: the Rocq `Entry` (BridgeGeneralEntry) of each request
    `requests` (`names` their names) at its point from the literals of certify's
    bridge module, the statement constant `<name>_Runs := <name>.Runs` that Rocq imports and its
    proof `<name>_runs`, `b.runsAtPoint`."""
    lits, bridges = entries_imports(requests)
    lines = ["-- Generated by audit/bridge/certify/generate.py from the bridge modules of",
             "-- `lake exe certify --bridge`; do not edit."] + [f"import {m}" for m in lits + bridges] + [
             "", "/-!", "# The Rocq entries of `lake exe certify --bridge`", "",
             "For each request `--bridge f <arguments>`, with `b = f.codegen.bridge`: the `Entry` of the call",
             "of `f` at the point `b.point` (the arguments of the request), whose literals are those of",
             "certify's bridge module (`b.pointArguments`, `b.pointResult` and `b.pointWord`, which the",
             "kernel reduced `b.arguments b.point`, `b.result b.point` and `b.word b.point` to;",
             "`b.pointResult_eq` proves `b.result b.point = b.pointResult`), and its",
             "`Entry.Runs` proof `b.runsAtPoint` (from `b.runs`, which certify proves from `f.codegen.total`",
             "by `entry_runs_of_total` or `entry_runs_of_value_total`).", "-/", "",
             "namespace BridgeCertifyEntry", ""]
    for (module, function, arguments), name in zip(requests, names):
        b = function + ".codegen.bridge"
        lines += [f"/-- The entry of `{function}` (module `{module}`) at its point `{arguments}`. -/",
                  f"noncomputable def {name} : BridgeGeneralEntry.Entry :=",
                  f"  ⟨{b}.input, {b}.callee, {b}.entry, {b}.temp, {b}.function,",
                  f"    {b}.pointArguments, {b}.pointResult, {b}.pointWord⟩", "",
                  f"/-- The statement that Rocq imports for the row (`BridgeCertifyEntry_{name}_Runs`):",
                  f"`Entry.Runs` of `{name}`. -/",
                  f"def {name}_Runs : Prop := {name}.Runs", "",
                  f"/-- `{name}_Runs`: `{b}.runsAtPoint`. -/",
                  f"theorem {name}_runs : {name}_Runs :=", f"  {b}.runsAtPoint", ""]
    lines += ["end BridgeCertifyEntry", ""]
    lines += [f"#print axioms BridgeCertifyEntry.{name}_runs" for name in names]
    lines += ["", "-- The import closure, one line `lean import <module> <its .olean>` per module, as Lean resolved",
              "-- it (audit/bridge/certify/evidence.py hashes these files), and the search path that it resolved",
              "-- them over, one line `lean search <entry>` per entry (evidence.py checks the resolution).",
              "-- Names and paths in olean.py's reversible form (`enc`: each byte of a",
              "-- name component but printable ASCII other than `%` and `.`, of a path but printable ASCII other",
              "-- than `%`, as `%` and two hex digits; components joined by `.`); a module whose name has a",
              "-- numeric component is printed as `lean import-unsupported` (evidence.py refuses it).",
              "#eval show Lean.Elab.Command.CommandElabM Unit from do",
              "  let enc : Bool → String → String := fun path s => s.toUTF8.foldl (fun acc b =>",
              "    if 0x20 < b ∧ b < 0x7f ∧ b ≠ 0x25 ∧ (path = true ∨ b ≠ 0x2e) then acc.push (Char.ofNat b.toNat)",
              "    else ((acc.push '%').push (Nat.digitChar (b.toNat / 16))).push (Nat.digitChar (b.toNat % 16))) \"\"",
              "  for p in (← Lean.searchPathRef.get) do",
              "    IO.println s!\"lean search {enc true p.toString}\"",
              "  for m in (← Lean.getEnv).header.moduleNames do",
              "    let cs := m.components.filterMap fun c => match c with",
              "      | .str .anonymous s => some (enc false s)",
              "      | _ => none",
              "    if cs.length = m.components.length then",
              "      IO.println s!\"lean import {\".\".intercalate cs} {enc true (← Lean.findOLean m).toString}\"",
              "    else",
              "      IO.println s!\"lean import-unsupported {m}\""]
    return "\n".join(lines) + "\n"


# The front-end phase of the row compose (generate.py --frontend).
FRONTEND_TOP = "FrontendTable"
FRONTEND_SOURCES = ("audit/compcert", "audit/bridge/compose")  # where compose/run.sh copies the closure from
FRONTEND_GENERATED = {"NamesWrapOfWrap"}  # made by frontend/typedef_names.py in run.sh's FrontendTable block
ROCQ_LIBRARIES = ("Stdlib", "Coq", "Corelib", "compcert", "Flocq", "MenhirLib", "LeanImport")


def uncomment(text):
    """`text` without its Rocq comments (nested ones included)."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("*)", i):
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


def requires(text):
    """The libraries of the Require sentences of the Rocq source `text`, each `(prefix, name)`: the
    prefix of `From <prefix> Require`, or None, and the name as written."""
    found, plain = [], uncomment(text)
    for m in re.finditer(r"(?<![\w.'])(?:From\s+([\w.]+)\s+)?Require\s+(?:(?:Import|Export)\s+)?", plain):
        for word in plain[m.end():].split():
            found.append((m.group(1), word.rstrip(".")))
            if word.endswith("."):
                break
    return found


def run_seds(run_text, name, text):
    """`text` (the copy of `name`.v) after compose/run.sh's own `sed -i '<expr>' <name>.v` edits of it."""
    for expr in re.findall(r"^\s*sed -i '([^']*)' " + re.escape(name) + r"\.v\s*$", run_text, re.M):
        text = subprocess.run(["sed", expr], input=text, capture_output=True, text=True, check=True).stdout
    return text


def frontend_closure(root, helpers):
    """The files that the front-end phase compiles, in an order where each comes after what it requires:
    `(kind, name, source, sha256)` with kind Bridge (source a path under root, or None for NamesWrapOfWrap)
    or HelperExports (source in `helpers`), and the Frontend.<P> libraries that the closure requires."""
    run_text = (root / "audit/bridge/compose/run.sh").read_text()
    m = re.search(r'\nfiles="([^"]*)"', run_text)
    if not m:
        sys.exit("compose/run.sh: no files= list")
    looped = set(m.group(1).split())
    order, seen, frontend = [], set(), set()

    def source(kind, name):
        if kind == "HelperExports":
            path = pathlib.Path(helpers) / f"{name}.v"
            if not path.is_file():
                sys.exit(f"generate.py --frontend: no {path} (helper_exports.sh's HelperExports.{name})")
            return path, path.read_text()
        hits = [root / d / f"{name}.v" for d in FRONTEND_SOURCES if (root / d / f"{name}.v").is_file()]
        if len(hits) != 1:
            sys.exit(f"generate.py --frontend: Bridge.{name} has {len(hits)} sources in {', '.join(FRONTEND_SOURCES)}, not one")
        return hits[0], run_seds(run_text, name, hits[0].read_text())

    def visit(kind, name, trail):
        if (kind, name) in seen:
            return
        seen.add((kind, name))
        if kind == "Bridge" and name in FRONTEND_GENERATED:
            path, text = None, ""
            deps = [("HelperExports", "ExportWrapOfWrap")]
        else:
            path, text = source(kind, name)
            deps = []
            for prefix, lib in requires(text):
                full = f"{prefix}.{lib}" if prefix else lib
                head, _, tail = full.partition(".")
                if head in ROCQ_LIBRARIES:
                    continue
                if head in ("Bridge", "HelperExports", "Frontend") and tail and "." not in tail:
                    deps.append((head, tail))
                elif not prefix and "." not in lib and kind == "Bridge" and (
                        lib in looped or any((root / d / f"{lib}.v").is_file() for d in FRONTEND_SOURCES)):
                    deps.append(("Bridge", lib))  # a short name that -R . Bridge resolves (LeanRuntimeHelpers.v)
        for dk, dn in deps:
            if dk == "Frontend":
                frontend.add(dn)
            elif dk == "Bridge" and (dn in looped or dn.startswith("Certify")):
                continue
            else:
                visit(dk, dn, trail + [name])
        digest = hashlib.sha256(text.encode()).hexdigest() if kind == "HelperExports" else None
        order.append((kind, name, path, digest, text, deps))

    visit("Bridge", FRONTEND_TOP, [])
    return order, sorted(frontend), run_text


def frontend(root, helpers):
    """The text of <work>/frontend.sh (generate.py --frontend; module docstring)."""
    order, fe_libs, run_text = frontend_closure(root, helpers)
    m = re.search(r"\npa_check\(\) \{\n.*?\n\}\n", run_text, re.S)
    if not m:
        sys.exit("compose/run.sh: no pa_check() function")
    pa_check = m.group(0).replace("../../audit/", "$root/audit/")
    lines = [f"""#!/bin/sh
# Generated by audit/bridge/certify/generate.py --frontend from audit/bridge/compose/run.sh and the
# sources it copies; do not edit.  The row compose on through the front-end phase:
# compose/FrontendTable.v and the {len(order) - 1} files of its Require closure that compose/run.sh
# compiles after its files loop, against the row compose's own Bridge.ImportStep (Bridge.<P> in
# build/bridge/certify/compose, written by build/bridge/certify/compose.sh), HelperExports.<P> in
# build/bridge/certify/helper-exports (helper_exports.sh's generated sources from FRONTEND_HELPERS,
# default build/helper-exports, each bound by sha256 to the file that generate.py read) and
# Frontend.<P> from build/frontend/c4 (c4.sh and c5.sh --table at BRIDGE_BUILD=build/bridge/certify/compose;
# run this after them), each file in fail mode; then the Print Assumptions of
# FrontendTable.big_nat_satisfiable checked in fail mode against compose/trusted-assumptions.txt
# (run.sh's pa_check).  Its order: {' '.join(f'{k}.{n}' for k, n, *_ in order)}.
set -eu
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
plugin=${{LEAN_IMPORT:?set LEAN_IMPORT to the patched rocq-lean-import tree}}
tree=${{COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built}}
helpers=${{FRONTEND_HELPERS:-$root/build/helper-exports}}
work=build/bridge/certify/compose
he=build/bridge/certify/helper-exports
fe=build/frontend/c4
time_cmd="/usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB"
[ -s "$work/ImportStep.vo" ] || {{ echo "frontend: no $work/ImportStep.vo (run build/bridge/certify/compose.sh first)"; exit 1; }}
for f in {' '.join(fe_libs)}; do
  [ -s "$fe/$f.vo" ] || {{ echo "frontend: no $fe/$f.vo (run c4.sh and c5.sh --table at BRIDGE_BUILD=$work first)"; exit 1; }}
done
[ -s "$helpers/include/lean/lean.h" ] || {{ echo "frontend: no $helpers/include/lean/lean.h (FRONTEND_HELPERS: helper_exports.sh's directory)"; exit 1; }}
rm -rf "$he"
mkdir -p "$he/log" "$he/include/lean" "$work/log"
cp "$helpers/include/lean/lean.h" "$he/include/lean/lean.h"
he_abs=$root/$he
fe_abs=$root/$fe
work_abs=$root/$work
includes="-Q $plugin/src LeanImport -I $plugin/src -R . Bridge"
lib_includes=""
for dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
  lib_includes="$lib_includes -R $tree/$dir compcert.$dir"
done
lib_includes="$lib_includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
includes="$includes$lib_includes"
he_includes="-Q $plugin/src LeanImport -I $plugin/src -R $work_abs Bridge -R . HelperExports$lib_includes"
cd "$work"
"""]
    for kind, name, path, digest, text, deps in order:
        extra = ""
        if any(k == "HelperExports" for k, _ in deps):
            extra += " -R $he_abs HelperExports"
        if any(k == "Frontend" for k, _ in deps):
            extra += " -R $fe_abs Frontend"
        if kind == "HelperExports":
            lines.append(f"""cp "$helpers/{name}.v" "$he_abs/{name}.v"
[ "$(sha256sum "$he_abs/{name}.v" | cut -d' ' -f1)" = {digest} ] ||
  {{ echo "frontend: $helpers/{name}.v is not the file generate.py --frontend read (sha256 {digest[:16]})"; exit 1; }}
# shellcheck disable=SC2086
(cd "$he_abs" && $time_cmd rocq compile -test-mode -w -register-all $he_includes {name}.v) > "$he_abs/log/{name}.log" 2>&1 ||
  {{ echo "rocq HelperExports.{name}: FAILED (log: $he/log/{name}.log)"; tail -20 "$he_abs/log/{name}.log"; exit 1; }}
echo "rocq HelperExports.{name}: ok, $(tail -1 "$he_abs/log/{name}.log")"
""")
            continue
        if path is None:
            lines.append(f"""python3 "$root/audit/bridge/frontend/typedef_names.py" "$he_abs/ExportWrapOfWrap.v" \\
    "$he_abs/include/lean/lean.h" > {name}.v 2> log/typedef-names.txt ||
  {{ cat log/typedef-names.txt; echo "typedef_names.py ExportWrapOfWrap.v: FAILED"; exit 1; }}
""")
        else:
            rel = path.relative_to(root)
            lines.append(f'cp "$root/{rel}" {name}.v\n')
            for expr in re.findall(r"^\s*sed -i '([^']*)' " + re.escape(name) + r"\.v\s*$", run_text, re.M):
                lines.append(f"sed -i '{expr}' {name}.v\n")
        lines.append(f"""# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes{extra} {name}.v > log/{name}.log 2>&1 ||
  {{ echo "rocq {name}: FAILED (log: $work/log/{name}.log)"; tail -20 log/{name}.log; exit 1; }}
echo "rocq {name}: ok, $(tail -1 log/{name}.log)"
""")
    lines.append("# compose/run.sh's pa_check, its paths from the root" + pa_check)
    lines.append("""includes="$includes -R $he_abs HelperExports -R $fe_abs Frontend"
pa_check fail FrontendTable big_nat_satisfiable FrontendTable_big_nat_satisfiable 1 || exit 1
echo "frontend: ok, Bridge.FrontendTable at the row compose's Bridge.ImportStep ($(sha256sum ImportStep.vo | cut -c1-16)), \\
big_nat_satisfiable in fail mode: $(head -1 log/assumptions-FrontendTable_big_nat_satisfiable.txt)"
""")
    return "".join(lines)


def main():
    if len(sys.argv) == 4 and sys.argv[1] == "--frontend":
        root = pathlib.Path(__file__).resolve().parents[3]
        if pathlib.Path(sys.argv[2]).resolve() != root / "build/bridge/certify":
            # frontend.sh names its directories from the root, as compose.sh does (`$(dirname "$0")/../../..`)
            sys.exit(f"generate.py --frontend: <work> is {sys.argv[2]}, not {root}/build/bridge/certify (the row compose's)")
        out = pathlib.Path(sys.argv[2]) / "frontend.sh"
        out.write_text(frontend(root, sys.argv[3]))
        print(f"generated {out} from audit/bridge/compose/run.sh (FrontendTable.v and its closure after the files loop)")
        return
    if len(sys.argv) < 6 or (len(sys.argv) - 3) % 3:
        sys.exit(__doc__)
    work = pathlib.Path(sys.argv[1])
    joined = sys.argv[2]
    triples = sys.argv[3:]
    requests = [tuple(triples[i:i + 3]) for i in range(0, len(triples), 3)]
    root = pathlib.Path(__file__).resolve().parents[3]
    (work / "rocq").mkdir(parents=True, exist_ok=True)
    for old in (work / "rocq").glob("Certify*.v"):
        old.unlink()
    names, entries, binds = [], [], []
    for index, (module, function, arguments) in enumerate(requests, 1):
        log = (work / "log" / f"certify-{tag_of(module)}.log").read_text()
        if not re.search(r"^bridge " + re.escape(function) + r": every argument of ", log, re.M):
            sys.exit(f"{work}/log/certify-{tag_of(module)}.log: no bridge line of {function}")
        name = f"Certify{index}_" + re.sub(r"[^A-Za-z0-9]", "_", function.rsplit(".", 1)[-1])
        entry = re.search(r"^bridge " + re.escape(function) + r": entry (\S+) (-?[0-9]+): ", log, re.M)
        if not entry:
            sys.exit(f"{work}/log/certify-{tag_of(module)}.log: no entry line of {function}")
        tier = re.search(r"^bridge " + re.escape(function) + r": (tier 1|calls): ", log, re.M)
        if not tier:
            sys.exit(f"{work}/log/certify-{tag_of(module)}.log: no tier line of {function}")
        entries.append(f"{module} {function} BridgeCertifyEntry.{name} {entry.group(1)} {entry.group(2)}\n")
        print(f"entry {function}: BridgeCertifyEntry.{name} {entry.group(1)} {entry.group(2)} ({tier.group(1)})")
        (work / "rocq" / f"{name}.v").write_text(rocq_file(joined, module, function, arguments))
        names.append(name)
        b = function + ".codegen.bridge"
        binds.append(f"{b}.runs {b}.Runs BridgeCertify.{tag_of(module)}\n")
        binds.append(f"BridgeCertifyEntry.{name}_runs BridgeCertifyEntry.{name}_Runs BridgeCertifyEntries\n")
        print(f"generated {work}/rocq/{name}.v: {function} at every argument, entry_check at {arguments}")
    (work / "rocq" / "bind.txt").write_text("".join(binds))
    print(f"generated {work}/rocq/bind.txt: {len(binds)} (theorem, statement) pairs of the b.Runs and entry Runs premises")
    (work / "entries").mkdir(parents=True, exist_ok=True)
    (work / "entries" / "BridgeCertifyEntries.lean").write_text(entries_file(requests, names))
    (work / "entries.txt").write_text("".join(entries))
    print(f"generated {work}/entries/BridgeCertifyEntries.lean and {work}/entries.txt: {len(entries)} entries")
    (work / "compose.sh").write_text(compose(root, joined, requests, names))
    print(f"generated {work}/compose.sh from audit/bridge/compose/run.sh")


if __name__ == "__main__":
    main()
