#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# C4 (audit/bridge/frontend/README.md): the Clight program that ccomp-cert exports
# (diff-asm.sh, build/frontend/asm/pinned/<X>/export/<X>.v) against the program that
# program_of_lean gives on the imported literal of the bridge, for ToneOf, ExitSeven and
# EmptyByte and for the wrappers ToneOfWrap and ExitSevenWrap of C0 (the include forms that
# diff-asm.sh writes with wrap-main.py --include and wrap-run.sh compiles and runs, against the
# literals of ToneOf and ExitSeven), in Rocq (rocq/FrontendCompare.v):
#
#   OCAMLPATH=/path/to/bridge/local/lib LEAN_IMPORT=/path/to/rocq-lean-import \
#   COMPCERT_TREE=/path/to/compcert-3.18 BRIDGE_BUILD=build/compose audit/bridge/frontend/c4.sh
#
# (OCAMLPATH: where rocq finds the findlib packages of the rocq-lean-import plugin.  EXPORTS:
# a directory with the layout of build/frontend/asm/pinned, which is the default.)
#
# BRIDGE_BUILD is a directory where compose/tone-entry.sh (or compose/run.sh) compiled the
# bridge (Emitted.vo, EntryCompose.vo, EmptyByteCompose.vo).  When
# BRIDGE_BUILD is build/bridge/certify/compose (certify/run.sh's copy of compose/run.sh, whose
# bridge also exports each certify row's bridge declarations), each line `<S> N <module>
# <function> <ENTRY>` of build/frontend/c/certify-runs.txt (diff-asm.sh, EmitRows.lean) adds the
# module <S>Wrap (the row's include-form wrapper) compared against the row's own bridge input
# <function>.codegen.bridge.input (the literal certify computed from the same recording), as
# Bridge.ImportStep.<function with . as _>_codegen_bridge_input; with another bridge the certify
# rows are not compared (c5.sh reports them as not reached).  For each module the script
# compiles Export<X>.v (the export), for an imported literal the probe Num<X>.v (its binary UInt64
# numerals), Names<X>.v (its identifiers and their names: c4.py names,
# with each composite that lean.h declares without a tag named by its typedef, typedef_names.py
# at diff-asm.sh's build/frontend/include/lean/lean.h) and Compare<X>.v, whose
# vm_compute evaluations classify each definition, and whose
# theorem <x>_differs states that program_of_lean of the literal is not the export.  It
# writes build/frontend/c4/Compare<X>.out and build/frontend/c4/table.md (c4.py table),
# build/frontend/c4/failed.txt (one line `<X>\t<reason>` per module that failed or was skipped,
# written once every module is checked, so a c4.sh that stops earlier leaves none, read
# by certify/rows.py c4) and
# exits 1 if a file does not compile, an output lacks a section or has an unknown class,
# or a theorem's Print Assumptions lists a name outside the trusted assumptions of
# audit/bridge/compose/trusted-assumptions.txt (or TRUSTED_ASSUMPTIONS, a file of the same form;
# audit/bridge/scripts/check_assumptions.py, fail mode; the list is written to
# build/frontend/c4/assumptions-<X>.txt).  C5_JOBS worker processes
# (default 4, at most 8) check the modules after the common files; the output is the same for
# every C5_JOBS (each module's lines are printed in the order of the modules once all have ended).
set -eu
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
plugin=${LEAN_IMPORT:?set LEAN_IMPORT to the patched rocq-lean-import tree}
tree=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built}
bridge=$(cd "${BRIDGE_BUILD:-build/compose}" && pwd)
work=build/frontend/c4
# the exports: diff-asm.sh's directory, or EXPORTS with the same layout (a copy of it)
exports=${EXPORTS:-build/frontend/asm/pinned}
c4_jobs=${C5_JOBS:-4}
case $c4_jobs in [1-8]) ;; *) echo "c4: C5_JOBS=$c4_jobs: give a worker count from 1 to 8"; exit 1 ;; esac
for f in Emitted EntryCompose EmptyByteCompose; do
  [ -f "$bridge/$f.vo" ] || { echo "no $bridge/$f.vo: run audit/bridge/compose/tone-entry.sh first"; exit 1; }
done
# FrontendCompare.v and the front end's proofs require Bridge.ClightEq and Bridge.LeanIdent
# (audit/bridge/rocq), which compose/run.sh compiles in its first loop: a
# BRIDGE_BUILD compiled without them is refused.
for f in ClightEq LeanIdent; do
  [ -f "$bridge/$f.vo" ] || {
    echo "c4: no $bridge/$f.vo: BRIDGE_BUILD was compiled before audit/bridge/rocq/$f.v; run audit/bridge/compose/run.sh (or certify/run.sh for build/bridge/certify/compose) at this tree first"
    exit 1; }
done
rm -rf "$work"
mkdir -p "$work"
cp audit/bridge/frontend/rocq/FrontendCompare.v "$work/"
trusted_list=${TRUSTED_ASSUMPTIONS:-audit/bridge/compose/trusted-assumptions.txt}
[ -f "$trusted_list" ] || { echo "no $trusted_list: set TRUSTED_ASSUMPTIONS"; exit 1; }
trusted=$work/trusted.txt
cp "$trusted_list" "$trusted"
includes="-Q $plugin/src LeanImport -I $plugin/src -R $bridge Bridge -R . Frontend"
for dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
  includes="$includes -R $tree/$dir compcert.$dir"
done
includes="$includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
fail=0
skipped=0
lean_h=build/frontend/include/lean/lean.h
compile() {
  if ! (cd "$work" && rocq compile -w -all $includes "$1.v") > "$work/$1.out" 2>&1; then
    echo "$1.v: does not compile (see $work/$1.out)"; tail -5 "$work/$1.out"; fail=$((fail + 1)); return 1
  fi
  echo "$1.v: ok"
}
compile FrontendCompare || exit 1
# audit/compcert/Internalize.v (compiled here as Frontend.Internalize):
# Temps.v uses its senv_ext (two symbol environments with the same symbols, public names,
# volatile blocks and next block are equal), so no simulation below assumes anything of
# external calls.  compose/run.sh checks its theorems in fail mode.
cp audit/compcert/Internalize.v "$work/"
compile Internalize || exit 1
# Temps.v: renamed temporaries keep the behaviour (every program), and its checker; Skip.v:
# so do Sskip and the grouping of sequences, and the checker of both; Tags.v: so do renamed
# composite tags, and the checker of all three; Locals.v: so do renamed local variables, and
# the checker of all four; Globals.v: so do renamed global identifiers (every identifier but
# the composite tags), up to the names in the trace, and its checker; Cenv.v: so does a
# composite table that agrees with the program's wherever the program consults it, and its
# checker; Kinds.v: the checker of Internalize.v's internalization (an external function of
# ours that the export defines) and its soundness; Public.v: no forward simulation while the
# public symbols differ; LeanSim.v: Bridge's lean_forward_simulation (CompCert's without the
# public symbols) composes, and composes with CompCert's; the Print Assumptions (check_sim in Temps.v, rename_sim in
# TempsAssumptions.v, check_norm_sim in Skip.v, check_tags_sim in Tags.v, check_locals_sim in
# Locals.v, tags_globals_sim in GlobalsAssumptions.v, check_cenv_agree_sim in Cenv.v,
# check_kinds_simpl in Kinds.v, pub_diff_no_sim in Public.v, lean_compose_fsim in LeanSim.v)
# in fail mode.  InjectCall.v: CompCert's builtins through a memory injection under
# symbols_inject (every program), and T3's external-call premise for the other externals;
# InjectCounter.v: an earlier form of that premise is false (two counterexamples); their Print
# Assumptions (call_inject and the counterexamples) in InjectAssumptions.v, in fail mode
cp audit/bridge/frontend/rocq/Temps.v audit/bridge/frontend/rocq/TempsAssumptions.v \
  audit/bridge/frontend/rocq/Skip.v audit/bridge/frontend/rocq/Tags.v \
  audit/bridge/frontend/rocq/Locals.v audit/bridge/frontend/rocq/Globals.v \
  audit/bridge/frontend/rocq/GlobalsAssumptions.v audit/bridge/frontend/rocq/Cenv.v \
  audit/bridge/frontend/rocq/Kinds.v audit/bridge/frontend/rocq/Public.v \
  audit/bridge/frontend/rocq/LeanSim.v audit/bridge/frontend/rocq/InjectCall.v \
  audit/bridge/frontend/rocq/InjectCounter.v audit/bridge/frontend/rocq/InjectAssumptions.v "$work/"
for t in Temps TempsAssumptions Skip Tags Locals Globals GlobalsAssumptions Cenv Kinds Public LeanSim \
    InjectCall InjectCounter InjectAssumptions; do
  compile "$t" || exit 1
  # Globals.v, InjectCall.v and InjectCounter.v have no Print Assumptions (GlobalsAssumptions.v
  # and InjectAssumptions.v print theirs)
  case "$t" in Globals|InjectCall|InjectCounter) continue ;; esac
  if ! python3 audit/bridge/scripts/check_assumptions.py "$trusted" "$work/$t.out" fail \
      > "$work/assumptions-$t.txt"; then
    cat "$work/assumptions-$t.txt"; echo "$t.v: an assumption outside the trusted assumptions"; exit 1
  fi
  echo "$t.v: $(head -1 "$work/assumptions-$t.txt" | sed 's/^[^:]*: //')"
done

# module, input of the bridge, the bridge file, and the input at section variables c<i>: either the
# function of the bridge at one UInt64 c0 (with:F, the constant 18446744073709551615 of
# lean_usize_to_nat), or the imported literal with each of its binary UInt64 numerals replaced by its
# own variable (lit:CONSTANT)
set -- \
  "ToneOf Bridge.Emitted.tone_of_input Bridge.Emitted lit:Bridge.ImportStep.BridgeEmitted_toneOfInput" \
  "ExitSeven Bridge.EntryCompose.entry_input Bridge.EntryCompose with:Bridge.EntryCompose.entry_input_with" \
  "EmptyByte Bridge.EmptyByteCompose.empty_byte_input Bridge.EmptyByteCompose lit:Bridge.ImportStep.BridgeCompose_emptyByteInput" \
  "ToneOfWrap Bridge.Emitted.tone_of_input Bridge.Emitted lit:Bridge.ImportStep.BridgeEmitted_toneOfInput" \
  "ExitSevenWrap Bridge.EntryCompose.entry_input Bridge.EntryCompose with:Bridge.EntryCompose.entry_input_with"
# the certify rows: one module <S>Wrap per line of certify-runs.txt, at the row's bridge input
certify_bridge=$(cd build/bridge/certify/compose 2>/dev/null && pwd || true)
if [ -f build/frontend/c/certify-runs.txt ] && [ "$bridge" = "$certify_bridge" ]; then
  while read -r cr_s cr_n cr_m cr_f cr_entry; do
    cr_input=Bridge.ImportStep.$(echo "$cr_f" | tr . _)_codegen_bridge_input
    set -- "$@" "${cr_s}Wrap $cr_input Bridge.ImportStep lit:$cr_input"
  done < build/frontend/c/certify-runs.txt
  echo "certify rows: $(wc -l < build/frontend/c/certify-runs.txt) modules <S>Wrap, each against its row's bridge input"
elif [ -f build/frontend/c/certify-runs.txt ]; then
  echo "certify rows: not compared: BRIDGE_BUILD is $bridge, not build/bridge/certify/compose"
fi
check_module() {  # check_module SPEC: the files and lines of one module; adds to fail, skipped and outs
  # shellcheck disable=SC2086
  set -- $1
  x=$1; input=$2; req=$3; how=$4
  lower=$(echo "$x" | sed 's/\(.\)/\L\1/')
  exp=$exports/$x/export/$x.v
  [ -f "$exp" ] || { echo "$x: no $exp (run diff-asm.sh)"; skipped=$((skipped + 1)); return 0; }
  cp "$exp" "$work/Export$x.v"
  # The name table of typedef_names.py, as compose/run.sh's
  # NamesWrapOfWrap.v.  ccomp names a composite that lean.h declares without a tag
  # (`typedef struct {...} lean_object;`) by a number (`__884`, C name `_884`) and the
  # translation by its typedef (`lean_object`); with c4.py's table, which keeps the numbers,
  # E_all and the translation name it differently, and c5's chain (Skip.check_norm, and the C0
  # main's template in main_call_adm_b) is false at a program whose functions use
  # `lean_object *` (the pick row).  The table is a hint: Tags.check_tags, Globals.check_rn and
  # the chain are proved for every table.
  [ -f "$lean_h" ] || { echo "$x: no $lean_h (run diff-asm.sh)"; fail=$((fail + 1)); return 0; }
  if ! python3 audit/bridge/frontend/typedef_names.py "$exp" "$lean_h" > "$work/Names$x.v" \
      2> "$work/names-$x.txt"; then
    cat "$work/names-$x.txt"; echo "$x: typedef_names.py $exp: FAILED"; fail=$((fail + 1)); return 0
  fi
  sed 's/^typedef_names.py: /Names'"$x"'.v: /' "$work/names-$x.txt"
  # One variable per numeral: a single variable c typed at the first binary numeral and put in
  # place of every one makes an input with two distinct numerals, RandomSeed9 sample101's
  # 4294967295 beside lean_usize_to_nat's 18446744073709551615, ill-typed, and its `exact`
  # overflows the stack.  As c5.sh's probe: Num<X>.v lists the binary UInt64
  # numerals of a lit: input (c4_nums: the instances UInt64.instOfNat n whose n has a Lean.double,
  # in the order of the search, each once) and prints their values (NUMERALS, by Ltac on each
  # binary chain); c4.sh then writes one section variable c<i> per numeral, in place of that
  # numeral only, and one substitution c4_subst<i> to its own value.  A with:F input is the
  # bridge's function at one variable c0 : UInt64 (value 18446744073709551615); an input with no
  # binary numeral has no variable.  The substitution is Ltac, not checked by the kernel: the
  # evaluations of Compare<X>.v are diagnostics.
  num_ltac="
(** The binary [UInt64] numerals of a literal (c4.sh).  The import writes a
    numeral of at least 5000 as a chain of [Lean.double] and [Lean.Nat_succ].  [c4_next b] is
    the [n] of the first instance [UInt64.instOfNat n] in [b] whose [n] has a [Lean.double],
    [c4_abs b t c] is [b] with every occurrence of [t] replaced by [c] ([pattern]), and
    [c4_nums b] is the list of those [n] in the order of the search, each once (each instance
    found is abstracted before the next search). *)
Ltac c4_next b :=
  match b with
  | context [Bridge.ImportStep.UInt64_instOfNat ?n] =>
      match n with context [Lean.double] => constr:(Some n) end
  | _ => constr:(@None Lean.Nat)
  end.

Ltac c4_abs b t c :=
  let y := eval pattern t in b in
  lazymatch y with ?F _ => eval cbv beta in (F c) end.

Ltac c4_nums b :=
  let r := c4_next b in
  lazymatch r with
  | Some ?n =>
      let y := eval pattern (Bridge.ImportStep.UInt64_instOfNat n) in b in
      lazymatch y with ?F _ => let l := c4_nums F in constr:(@cons Lean.Nat n l) end
  | None => constr:(@nil Lean.Nat)
  end."
  case $how in
    with:*) nums=18446744073709551615 ;;
    lit:*)
      cat > "$work/Num$x.v" <<EOV
(* Generated by audit/bridge/frontend/c4.sh: the binary UInt64 numerals of the input of $x. *)
From Stdlib Require Import List NArith String.
From LeanImport Require Lean.
Require Bridge.ImportStep $req.
Import ListNotations.
Open Scope string_scope.
Set Printing Width 160.
$num_ltac

(** The value of each numeral, by Ltac on its chain ([Lean.Nat_zero] is 0, [Lean.double m]
    twice [m], [Lean.Nat_succ m] one more). *)
Ltac c4_bin n :=
  lazymatch n with
  | Lean.Nat_zero => constr:(0%N)
  | Lean.double ?m => let v := c4_bin m in constr:((2 * v)%N)
  | Lean.Nat_succ ?m => let v := c4_bin m in constr:(N.succ v)
  end.

Ltac c4_bins l :=
  lazymatch l with
  | nil => constr:(@nil N)
  | cons ?n ?r => let v := c4_bin n in let w := c4_bins r in constr:(cons v w)
  end.

Definition values : list N :=
  ltac:(let b := eval red in ${how#lit:} in let l := c4_nums b in let v := c4_bins l in exact v).
Eval vm_compute in ("NUMERALS", values).
EOV
      compile "Num$x" || return 0
      if ! grep -q '"NUMERALS"' "$work/Num$x.out"; then
        echo "$x: Num$x.v prints no NUMERALS (see $work/Num$x.out)"; fail=$((fail + 1)); return 0
      fi
      nums=$(sed -n '/"NUMERALS"/,/: string/p' "$work/Num$x.out" | grep -o '[0-9][0-9]*%N' | sed 's/%N$//') ;;
    *) echo "$x: unknown input form $how"; exit 1 ;;
  esac
  # shellcheck disable=SC2086
  num_dup=$(printf '%s\n' $nums | sort | uniq -d | head -1)
  if [ -n "$num_dup" ]; then
    echo "$x: Num$x.out lists the value $num_dup twice (c4_nums lists each numeral once)"; fail=$((fail + 1)); return 0
  fi
  # shellcheck disable=SC2086
  set -- $nums
  num_m=$#
  num_defs="" num_vars="" num_abs="" num_subst="" num_apply="" num_left="" num_list="" num_desc=""
  num_pre="" num_post="" i=0
  for v in $nums; do
    case $how in
      lit:*)
        num_defs="$num_defs
Definition n$i : Lean.Nat :=
  ltac:(let l := eval cbv delta [ns] in ns in
    lazymatch l with ${num_pre}cons ?t _$num_post => exact t | _ => fail \"ns has no numeral $i\" end)."
        num_vars="$num_vars
Variable c$i : ltac:(let t := eval cbv delta [n$i] in n$i in let T := type of (Bridge.ImportStep.UInt64_instOfNat t) in exact T)."
        num_abs="$num_abs
    let t := eval cbv delta [n$i] in n$i in let b := c4_abs b (Bridge.ImportStep.UInt64_instOfNat t) c$i in" ;;
      *) num_vars="$num_vars
Variable c$i : Bridge.ImportStep.UInt64." ;;
    esac
    # c4_subst<i>: each Int64.repr z whose z mentions c<i> becomes Int64.repr <value>; it fails at a z
    # that mentions another variable c<j> too
    num_two="" j=0
    while [ "$j" -lt "$num_m" ]; do
      [ "$j" = "$i" ] || num_two="$num_two let o$j := c4_one z c$j in"
      j=$((j + 1))
    done
    num_subst="$num_subst

Ltac c4_subst$i x :=
  match x with
  | context [Int64.repr ?z] =>
      match z with context [c$i] =>$num_two
        let y := eval pattern (Int64.repr z) in x in
        lazymatch y with ?F _ => let w := eval cbv beta in (F (Int64.repr $v%Z)) in c4_subst$i w end
      end
  | _ => x
  end."
    num_apply="$num_apply let x := c4_subst$i x in"
    num_left="$num_left
  | context [c$i] => fail 1 \"the variable c$i is left\""
    num_list="$num_list$v%Z :: " num_desc="$num_desc${num_desc:+, }[c$i] at $v"
    num_pre="${num_pre}cons _ (" num_post="$num_post)"
    i=$((i + 1))
  done
  case $how in
    with:*) input_with="${how#with:} c0" num_kind="the bridge's function [${how#with:}] at [c0]" ;;
    lit:*) input_with="ltac:(let b := eval red in ${how#lit:} in$num_abs
    match b with
    | context [Bridge.ImportStep.UInt64_instOfNat ?n] =>
        match n with context [Lean.double] => fail 3 \"a binary UInt64 numeral of the input is left\" end
    | _ => exact b
    end)"
      num_kind="the literal with each instance [UInt64.instOfNat n] of a binary numeral replaced by its own
    variable ([c<i>] has its type)"
      num_defs="
$num_ltac

Definition ns : list Lean.Nat := ltac:(let b := eval red in ${how#lit:} in let l := c4_nums b in exact l).$num_defs" ;;
  esac
  [ "$num_m" -gt 0 ] || num_desc="no variable: the input has no binary UInt64 numeral"
  echo "$x: $num_m binary UInt64 numerals in the input:$(printf ' %s' $nums)"
  cat > "$work/Compare$x.v" <<EOV
(* Generated by audit/bridge/frontend/c4.sh. *)
From Stdlib Require Import String List ZArith.
From compcert Require Import Coqlib Maps Errors Integers AST Ctypes Clight.
From LeanImport Require Lean.
Require Import Frontend.FrontendCompare.
Require Frontend.Export$x Frontend.Names$x Frontend.Temps Frontend.Tags Frontend.Locals
  Frontend.Globals Frontend.Cenv Frontend.Kinds Frontend.Public.
Require Bridge.ImportStep Bridge.Types Bridge.Stmt Bridge.Program $req.
Import ListNotations.
Local Open Scope string_scope.
Set Printing Width 160.

Definition input := $input.

(** The import's [Nat] is unary, so neither [vm_compute] nor [lazy] computes a binary numeral
    (a chain of [Lean.double] and [Lean.Nat_succ]).  [input_with] is the input at section
    variables in place of its binary [UInt64] numerals, one variable per distinct numeral:
    $num_kind; here $num_desc.  The fields are computed by [lazy] at those variables ([Int.repr]
    and [Int64.repr] are opaque, so [lazy] stops at them), and then each [Int64.repr z] whose [z]
    mentions [c<i>] (and no other variable) is replaced, by Ltac ([c4_subst<i>]), with
    [Int64.repr] of the value of [c<i>]: that step is not checked by the kernel, and the
    evaluations below are diagnostics.  NUMERALS lists the values, in the order of the variables.
    The theorem [${lower}_differs] is about [input]. *)
Ltac c4_one z d := lazymatch z with context [d] => fail 100 "an Int64.repr mentions two numerals" | _ => constr:(tt) end.
$num_defs

Section Numeral.$num_vars
Definition input_with : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ProgramInput :=
  $input_with.
Definition lean_defs_c : defs :=
  ltac:(let x := eval lazy in
    (Bridge.Stmt.list_of_lean Bridge.Program.entry_of_lean (Bridge.ImportStep.definitions input_with)) in exact x).
Definition lean_types_c : list composite_definition :=
  ltac:(let x := eval lazy in
    (Bridge.Stmt.list_of_lean Bridge.Program.composite_of_lean (Bridge.ImportStep.compositeTypes input_with)) in exact x).
Definition lean_public_c : list ident :=
  ltac:(let x := eval lazy in
    (Bridge.Stmt.list_of_lean Bridge.Types.positive_of_lean (Bridge.ImportStep.publicNames input_with)) in exact x).
Definition lean_main_c : ident :=
  ltac:(let x := eval lazy in (Bridge.Types.positive_of_lean (Bridge.ImportStep.main input_with)) in exact x).
$num_subst

Ltac c4_left x :=
  lazymatch x with$num_left
  | _ => x
  end.
Definition lean_defs : defs :=
  ltac:(let x := eval cbv delta [lean_defs_c] in lean_defs_c in$num_apply let y := c4_left x in exact y).
Definition lean_types : list composite_definition :=
  ltac:(let x := eval cbv delta [lean_types_c] in lean_types_c in$num_apply let y := c4_left x in exact y).
Definition lean_public : list ident :=
  ltac:(let x := eval cbv delta [lean_public_c] in lean_public_c in$num_apply let y := c4_left x in exact y).
Definition lean_main : ident :=
  ltac:(let x := eval cbv delta [lean_main_c] in lean_main_c in$num_apply let y := c4_left x in exact y).
End Numeral.

(** [input] is [input_with] at the values of its variables (NUMERALS, the order of [c0], [c1], ...). *)
Eval vm_compute in ("WITH", length (lean_defs), length (lean_types)).
Eval vm_compute in ("NUMERALS", ($num_list@nil Z)).

Definition E : Clight.program := Export$x.prog.
Definition r : ident -> ident := export_renaming Names$x.names.

Eval vm_compute in ("DEFS", classify r (prog_defs E) lean_defs).
Eval vm_compute in ("ONLY_LEAN", only_second r (prog_defs E) lean_defs).
Eval vm_compute in ("ORDER", common_order r (prog_defs E) lean_defs).
Eval vm_compute in ("COMPOSITES", classify_composites r (prog_types E) lean_types).
Eval vm_compute in ("ONLY_LEAN_COMPOSITES", only_second_composites r (prog_types E) lean_types).
Eval vm_compute in ("PUBLIC", public_diff r (prog_public E) lean_public).
Eval vm_compute in ("MAIN", ident_b (r (prog_main E)) lean_main).
Eval vm_compute in ("RAW", defs_b (prog_defs E) lean_defs).

(** For each internal function of both programs that is not equal once the export is renamed:
    [Temps.check_temps] from ours to the renamed export, without and with [norm_function] on
    both sides.  The first is the function's part of [Temps.check_prog], the premise of
    [Temps.check_sim]; the second its part of [Skip.check_norm], the premise of
    [Skip.check_norm_sim] (both proved for every program).  The renaming [r] is checked by
    the [GLOBALS] line below. *)
Definition temps : list (ident * bool * bool) :=
  let lm := PTree_Properties.of_list lean_defs in
  flat_map (fun x =>
    match rn_globdef r (snd x), PTree.get (r (fst x)) lm with
    | Gfun (Internal f), Some (Gfun (Internal g)) =>
        if function_b f g then []
        else [(r (fst x), Frontend.Temps.check_temps g f,
               Frontend.Temps.check_temps (norm_function g) (norm_function f))]
    | _, _ => []
    end) (prog_defs E).
Eval vm_compute in ("TEMPS", temps).

(** Composite tags.  [tag_map]: the pairs (tag of ours, tag of the renamed export) at the same
    places of the types of each internal function of both programs, after [norm_function] on
    both sides (return type, parameters, local variables, and every type annotation of the two
    bodies where they have the same shape), each tag of ours with its first partner.  It is a
    hint; [Tags.check_cenv] decides the composite tables for it.  [TAGS]: for each definition
    of both programs that is not equal once the export is renamed, its part of
    [Tags.check_tags tag_map] from ours to the renamed export (the premise of
    [Tags.check_tags_sim], proved for every program): for an internal function
    [Temps.check_temps] after [Tags.rf] by the map and [norm_function] on both sides; for an
    external function or a variable of the same kind in both, equality after [Tags.rg].  [CENV]: [Tags.check_cenv] on the two
    composite tables; the composites of ours whose renamed tag has no equal renamed composite
    in the export; the tags of the map that have no composite in ours and one in the export.
    The renaming [r] is checked by the [GLOBALS] line below. *)
Local Open Scope list_scope.
Fixpoint pair_ty (a b : type) : list (ident * ident) :=
  match a, b with
  | Tstruct x _, Tstruct y _ | Tunion x _, Tunion y _ => [(x, y)]
  | Tpointer a _, Tpointer b _ | Tarray a _ _, Tarray b _ _ => pair_ty a b
  | Tfunction l r _, Tfunction l' r' _ =>
      (fix go (l l' : list type) := match l, l' with
        | x :: l, y :: l' => pair_ty x y ++ go l l'
        | _, _ => []
        end) l l' ++ pair_ty r r'
  | _, _ => []
  end.
Fixpoint pair_tys (l l' : list type) : list (ident * ident) :=
  match l, l' with x :: l, y :: l' => pair_ty x y ++ pair_tys l l' | _, _ => [] end.
Fixpoint pair_expr (a b : expr) : list (ident * ident) :=
  pair_ty (typeof a) (typeof b) ++
  match a, b with
  | Ederef a1 _, Ederef b1 _ | Eaddrof a1 _, Eaddrof b1 _ | Eunop _ a1 _, Eunop _ b1 _
  | Efield a1 _ _, Efield b1 _ _ => pair_expr a1 b1
  | Ecast a1 _, Ecast b1 _ => pair_expr a1 b1
  | Ebinop _ a1 a2 _, Ebinop _ b1 b2 _ => pair_expr a1 b1 ++ pair_expr a2 b2
  | Esizeof x _, Esizeof y _ | Ealignof x _, Ealignof y _ => pair_ty x y
  | _, _ => []
  end.
Fixpoint pair_exprs (l l' : list expr) : list (ident * ident) :=
  match l, l' with x :: l, y :: l' => pair_expr x y ++ pair_exprs l l' | _, _ => [] end.
Fixpoint pair_stmt (s s' : statement) : list (ident * ident) :=
  match s, s' with
  | Sassign a1 a2, Sassign b1 b2 => pair_expr a1 b1 ++ pair_expr a2 b2
  | Sset _ a, Sset _ b => pair_expr a b
  | Scall _ a al, Scall _ b bl => pair_expr a b ++ pair_exprs al bl
  | Sbuiltin _ _ l al, Sbuiltin _ _ l' bl => pair_tys l l' ++ pair_exprs al bl
  | Ssequence s1 s2, Ssequence t1 t2 | Sloop s1 s2, Sloop t1 t2 => pair_stmt s1 t1 ++ pair_stmt s2 t2
  | Sifthenelse a s1 s2, Sifthenelse b t1 t2 => pair_expr a b ++ pair_stmt s1 t1 ++ pair_stmt s2 t2
  | Sreturn (Some a), Sreturn (Some b) => pair_expr a b
  | Sswitch a ls, Sswitch b lt =>
      pair_expr a b ++
      (fix go (ls lt : labeled_statements) := match ls, lt with
        | LScons _ s ls, LScons _ t lt => pair_stmt s t ++ go ls lt
        | _, _ => []
        end) ls lt
  | Slabel _ s, Slabel _ t => pair_stmt s t
  | _, _ => []
  end.
Definition pair_fun (g f : function) : list (ident * ident) :=
  pair_ty (fn_return g) (fn_return f) ++ pair_tys (map snd (fn_params g)) (map snd (fn_params f)) ++
  pair_tys (map snd (fn_vars g)) (map snd (fn_vars f)) ++ pair_stmt (fn_body g) (fn_body f).
Definition first_pairs (l : list (ident * ident)) : list (ident * ident) :=
  fold_left (fun acc xy => if existsb (fun ab => Pos.eqb (fst ab) (fst xy)) acc then acc else acc ++ [xy]) l [].
Definition tag_map : list (ident * ident) :=
  let lm := PTree_Properties.of_list lean_defs in
  first_pairs (flat_map (fun x =>
    match rn_globdef r (snd x), PTree.get (r (fst x)) lm with
    | Gfun (Internal f), Some (Gfun (Internal g)) => pair_fun (norm_function g) (norm_function f)
    | _, _ => []
    end) (prog_defs E)).
Definition env_of (l : list composite_definition) : composite_env :=
  match build_composite_env l with OK ce => ce | Error _ => PTree.empty _ end.
Definition lean_env : composite_env := env_of lean_types.
Definition export_env : composite_env := env_of (map (rn_composite r) (prog_types E)).
Definition tmap : ident -> ident := Frontend.Tags.tmap tag_map (Frontend.Tags.bound tag_map export_env).
Definition tags : list (ident * bool) :=
  let lm := PTree_Properties.of_list lean_defs in
  flat_map (fun x =>
    match rn_globdef r (snd x), PTree.get (r (fst x)) lm with
    | Gfun (Internal f), Some (Gfun (Internal g)) =>
        if function_b f g then []
        else [(r (fst x), Frontend.Temps.check_temps (norm_function (Frontend.Tags.rf tmap g)) (norm_function f))]
    | (Gfun (External _ _ _ _) | Gvar _) as d, Some e =>
        if globdef_b d e || negb (String.eqb (fundef_kind d) (fundef_kind e)) then []
        else [(r (fst x), globdef_b (Frontend.Tags.rg tmap e) d)]
    | _, _ => []
    end) (prog_defs E).
Eval vm_compute in ("TAGS", tags).
Eval vm_compute in ("TAG_MAP", tag_map).
Eval vm_compute in ("CENV", Frontend.Tags.check_cenv tag_map lean_env export_env,
  map fst (filter (fun ic => match export_env ! (tmap (fst ic)) with
                             | Some co' => negb (Frontend.Tags.rn_co_b tmap (snd ic) co')
                             | None => true
                             end) (PTree.elements lean_env)),
  map fst (filter (fun xy => match lean_env ! (fst xy), export_env ! (snd xy) with
                             | None, Some _ => true
                             | _, _ => false
                             end) tag_map)).
(** The composite tables, where the [CENV] line finds them different.  [mid_types]: our
    composite definitions at the tags that the export's table has under [tmap], then the
    export's composites at the tags of [tag_map] that our table lacks, renamed back to our
    tags.  [CENV_AGREE]: [Cenv.check_cenv_agree] from our program to our program with the
    table of [mid_types] (the premise of [Cenv.check_cenv_agree_sim], proved for every
    program: the two tables agree wherever the program consults them), then
    [Tags.check_cenv tag_map] from that table to the export's (the table part of
    [Tags.check_tags]). *)
Definition mid_back (y : ident) : ident :=
  match Frontend.Tags.look (map (fun xy => (snd xy, fst xy)) tag_map) y with
  | Some x => x
  | None => y
  end.
Definition mid_lacks (a : ident) : bool := match lean_env ! a with Some _ => false | None => true end.
Definition mid_types : list composite_definition :=
  filter (fun c => match export_env ! (tmap (name_composite_def c)) with
                   | Some _ => true
                   | None => false
                   end) lean_types ++
  flat_map (fun c => match c with
    | Composite id su ms a =>
        if existsb (fun xy => Pos.eqb (snd xy) id && mid_lacks (fst xy)) tag_map
        then [Composite (mid_back id) su (map (Frontend.Tags.rn_member mid_back) ms) a] else []
    end) (map (rn_composite r) (prog_types E)).
Definition lean_with (l : list composite_definition) : option Clight.program :=
  match make_program l lean_defs lean_public lean_main with OK q => Some q | Error _ => None end.
Eval vm_compute in ("CENV_AGREE", match lean_with lean_types, lean_with mid_types with
  | Some p, Some q => (Frontend.Cenv.check_cenv_agree p q,
                       Frontend.Tags.check_cenv tag_map (prog_comp_env q) export_env)
  | _, _ => (false, false)
  end).
(** Local variables.  [LOCALS]: for each internal function of both programs that is not equal
    once the export is renamed, the two parts of [Locals.check_locals tag_map] from ours to the
    renamed export, with the renaming [Locals.loc_map] (the [k]-th declared name of ours to the
    [k]-th of the export): [Locals.okf_b] (the renamed names are distinct and are not global
    names of ours), and [Temps.check_temps] after [Locals.rf], then [Tags.rf] by the map, and
    [norm_function] on both sides. *)
Definition locals : list (ident * bool * bool) :=
  let lm := PTree_Properties.of_list lean_defs in
  let gl := map fst lean_defs in
  flat_map (fun x =>
    match rn_globdef r (snd x), PTree.get (r (fst x)) lm with
    | Gfun (Internal f), Some (Gfun (Internal g)) =>
        if function_b f g then []
        else
          let sg := fun _ : function =>
            Frontend.Locals.lk (combine (Frontend.Locals.names g) (Frontend.Locals.names f)) in
          let l := map (sg g) (Frontend.Locals.names g) in
          [(r (fst x),
            proj_sumbool (list_norepet_dec peq l) &&
            forallb (fun y => negb (Bridge.ClightEq.in_b y gl)) l,
            Frontend.Temps.check_temps
              (norm_function (Frontend.Tags.rf tmap (Frontend.Locals.rf sg g))) (norm_function f))]
    | _, _ => []
    end) (prog_defs E).
Eval vm_compute in ("LOCALS", locals).
(** Global identifiers: the renaming [r] itself.  [rn_pairs]: the pairs [(r x, x)] for the
    identifiers [x] of the export's name table.  [E_all]: the export renamed by [r], tags
    included, the program the classes above compare with ours.  [E_rn]: the export with every
    identifier but the composite tags renamed by [r] ([Globals.rename_prog]).  [GLOBALS]:
    [Tags.check_tags rn_pairs E_all E_rn] (the premise of [Tags.check_tags_sim]) and
    [Globals.check_rn rn_pairs E_rn E] (the premise of [Globals.check_rn_sim]).  With both,
    [Globals.tags_globals_sim] (proved for every program) is a forward simulation of [E_all]
    by the export seen through the bijection built from [rn_pairs] (traces and symbols
    renamed back); its premise [Globals.ext_rename] stays. *)
Definition rn_pairs : list (ident * ident) := map (fun x => (r (fst x), fst x)) Names$x.names.
Definition E_rn : Clight.program := Frontend.Globals.rename_prog r E.
Definition E_all : Clight.program :=
  match make_program (map (rn_composite r) (prog_types E))
          (map (fun x => (r (fst x), rn_globdef r (snd x))) (prog_defs E))
          (map r (prog_public E)) (r (prog_main E)) with
  | OK q => q
  | Error _ => E
  end.
Eval vm_compute in ("GLOBALS", Frontend.Tags.check_tags rn_pairs E_all E_rn,
  Frontend.Globals.check_rn rn_pairs E_rn E).
(** The kinds.  [KINDS]: for each definition that is an internal function of the renamed
    export and an external function of ours, [Kinds.kind_b] from ours, its tags renamed by the
    map ([Tags.rg]), to the renamed export: the part of [Kinds.check_kinds] (the premise of
    [Kinds.check_kinds_sim] and [Kinds.check_kinds_simpl], proved for every program, with the
    contracts [Kinds.contracts] as the other premise) that does not mention a contract; an
    external function of the export that is internal in ours is not a case of
    [Internalize.internalized] (false). *)
Definition kinds : list (ident * bool) :=
  let lm := PTree_Properties.of_list lean_defs in
  flat_map (fun x =>
    match rn_globdef r (snd x), PTree.get (r (fst x)) lm with
    | Gfun (Internal _) as d, Some (Gfun (External _ _ _ _) as e) =>
        [(r (fst x), Frontend.Kinds.kind_b (Frontend.Tags.rg tmap e) d)]
    | Gfun (External _ _ _ _), Some (Gfun (Internal _)) => [(r (fst x), false)]
    | _, _ => []
    end) (prog_defs E).
Eval vm_compute in ("KINDS", kinds).
(** Public symbols.  [PUBSYM]: [Public.pub_diff] from ours to [E_all], without repetitions:
    its length, those of its identifiers that are public symbols of [E_all], and those that
    are public symbols of ours.  When it is not empty, [Public.pub_diff_no_sim] (proved for
    every program) says that ours has no forward simulation by any semantics that simulates
    [E_all], such as the export seen through the renaming ([Globals.tags_globals_sim]). *)
Eval vm_compute in ("PUBSYM", match lean_with lean_types with
  | Some p => let l := nodup peq (Frontend.Public.pub_diff p E_all) in
      (length l, filter (Frontend.Public.pub_b E_all) l, filter (Frontend.Public.pub_b p) l)
  | None => (0%nat, [], [])
  end).
Local Open Scope string_scope.

(** The internal functions of both programs that differ after the normalizations, both
    sides renamed, temporaries numbered and sequences normalized. *)
Definition detail : list (ident * function * function) :=
  let lm := PTree_Properties.of_list lean_defs in
  flat_map (fun x =>
    match rn_globdef r (snd x), PTree.get (r (fst x)) lm with
    | Gfun (Internal f), Some (Gfun (Internal g)) =>
        let f' := norm_function (canon_temps f) in
        let g' := norm_function (canon_temps g) in
        if function_b f' g' then [] else [(r (fst x), f', g')]
    | _, _ => []
    end) (prog_defs E).
Eval vm_compute in ("DETAIL", detail).

Theorem ${lower}_differs cp : Bridge.Program.program_of_lean input = OK cp -> cp <> E.
Proof.
  intros P Q. apply Bridge.Program.make_program_fields in P. destruct P as (_ & D & _).
  assert (L : length (prog_defs cp) = length (prog_defs E)) by (rewrite Q; reflexivity).
  rewrite D in L. lazy in L. discriminate L.
Qed.
Print Assumptions ${lower}_differs.
EOV
  compile "Export$x" || return 0
  compile "Names$x" || return 0
  compile "Compare$x" || return 0
  if ! python3 audit/bridge/scripts/check_assumptions.py "$trusted" "$work/Compare$x.out" fail \
      > "$work/assumptions-$x.txt"; then
    cat "$work/assumptions-$x.txt"; echo "Compare$x.v: ${lower}_differs: an assumption outside the trusted assumptions"
    fail=$((fail + 1))
  else
    echo "Compare$x.v: ${lower}_differs: $(head -1 "$work/assumptions-$x.txt" | sed 's/^[^:]*: //')"
  fi
  outs="$outs $work/Compare$x.out"
}
# C5_JOBS worker processes check the modules, each taking the next
# module that no worker has claimed (mkdir $work/claim/<i>, atomic).  The files of a module are its
# own (Export<X>, Names<X>, Compare<X>, assumptions-<X>; the common files above are only read).  A
# module's lines go to $work/module-<i>.log and its counts to $work/module-<i>.status; when every
# worker has ended, the logs are printed in the order of the modules, so the output is the one of
# the modules checked one after the other.
mkdir "$work/claim"
c4_worker() {
  w_i=0
  for w_spec in "$@"; do
    w_i=$((w_i + 1))
    mkdir "$work/claim/$w_i" 2>/dev/null || continue
    ( fail=0 skipped=0 outs=""
      check_module "$w_spec"
      echo "$fail $skipped$outs" > "$work/module-$w_i.status" ) > "$work/module-$w_i.log" 2>&1 < /dev/null &
    wait "$!" || true
  done
}
c4_pids=""
w=0
while [ "$w" -lt "$c4_jobs" ]; do
  w=$((w + 1)); c4_worker "$@" & c4_pids="$c4_pids $!"
done
for pid in $c4_pids; do wait "$pid" || true; done
outs=""
i=0
: > "$work/failed.tmp"
for spec in "$@"; do
  i=$((i + 1))
  cat "$work/module-$i.log"
  [ -f "$work/module-$i.status" ] || { echo "c4: the check of module $i ($spec) stopped (see above)"; exit 1; }
  read -r m_fail m_skip m_out < "$work/module-$i.status"
  fail=$((fail + m_fail)); skipped=$((skipped + m_skip)); outs="$outs${m_out:+ $m_out}"
  if [ "$m_fail" != 0 ] || [ "$m_skip" != 0 ]; then
    # $work/failed.txt, one line `<module>\t<reason>` per module that failed or was
    # skipped (its first failing line, the place and the error of Rocq), read by rows.py c4
    m_why=$(grep -m1 'does not compile\|FAILED\|: no \|twice\|prints no NUMERALS\|outside the trusted' \
      "$work/module-$i.log" | cut -c1-200 || true)
    m_at=$(grep -m1 '^File "' "$work/module-$i.log" | sed 's/^File "\.\/\([^"]*\)", /\1 /; s/:$//' | cut -c1-120 || true)
    m_err=$(grep -m1 '^Error' "$work/module-$i.log" | cut -c1-200 || true)
    printf '%s\t%s%s%s\n' "${spec%% *}" "${m_why:-failed}" "${m_at:+; $m_at}" "${m_err:+: $m_err}" >> "$work/failed.tmp"
  fi
done
rc=0
if [ -n "$outs" ]; then
  # shellcheck disable=SC2086
  python3 audit/bridge/frontend/c4.py table "$work/table.md" $outs || { rc=1; printf -- '-\tc4.py table failed\n' >> "$work/failed.tmp"; }
fi
mv "$work/failed.tmp" "$work/failed.txt"
echo "# c4: $fail failures, $skipped modules skipped"
[ "$fail" -eq 0 ] && [ "$skipped" -eq 0 ] && [ "$rc" -eq 0 ]
