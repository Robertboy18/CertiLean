#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# artifact.sh WORK SET PINNED INCLUDE ROW...: the
# artifact check of the release route.  At each ROW of params/rowgen/rows.txt it checks that the
# pinned ccomp's output on the row's C program is, byte for byte, the row's certified assembly
# asm13 := RowVal_<ROW>.asm13 printed as ccomp prints its own result.  asm13 is the assembly whose
# behaviour the row's release theorem <tag>_release_row gives (params/release/ReleaseRow_<ROW>.v, at
# Make(Row)'s compiler and its own equation; listed at its type in params/release/Witness.v).  The
# printing is:
# compcert-3.18 driver/Driver.ml:56-71 (compile_c_file :41), PrintAsm.print_program of
# Asmexpand.expand_program of the Asm program.
#   WORK     a new work dir
#   SET      a compiled set of params/ (logical root LeanCodegenParams) with RowVal_<ROW>.vo at each
#            ROW (check-asmbridge.sh's WORK/all)
#   PINNED   build/frontend/asm/pinned: the row's pinned export dir PINNED/<ROW>Wrap/export or, with
#            HELPER_EXPORTS, the helper export, found as check-asmbridge.sh step 2 finds it
#   INCLUDE  build/frontend/include: the row's -I options are audit/fixtures/compcert-include and
#            INCLUDE, check-asmbridge.sh's for run-row.sh
# The pinned ccomp is CCOMP_CERT (required) with
# the compcert.ini beside it (audit/bridge/frontend/build-ccomp-cert.sh: CompCert 3.18's extraction
# and OCaml driver plus the option -export-clight; run-row.sh's binary), run at the row's own command
# line, line 2 of the pinned <ROW>Wrap.s (-S -fno-cse -fno-redundancy -DNDEBUG -DLEAN_COMPCERT
# -I ... -I ... -export-clight <X>.v <X>.c -o <X>.s, as release.py's pinned compilation ran it).
# Steps, each one stops the script at a failure:
#   1. Rocq: Asm13.v defines asm13_<ROW> as RowVal_<ROW>.asm13's closed term (cbv delta) at each ROW
#      and proves asm13_eqs, the conjunction of asm13_<ROW> = RowVal_<ROW>.asm13 (reflexivity, Qed;
#      Print Assumptions in fail mode against compose's trusted list); Extr.v extracts the library
#      Asm13 under the directives of CompCert's extraction/extraction.v that name its modules
#      (ExtrOcamlBasic, ExtrOcamlNativeString, prefix Coq, Blacklist List String Int, AccessOpaque),
#      so Asm13.ml opens CompCert's extracted modules (AST, Asm, BinNums, Datatypes; each must be a
#      module of CERT_TREE's extraction/) and defines nothing but the values asm13_<ROW>.
#   2. OCaml: a copy (cp -a) of the pinned ccomp's tree CERT_TREE (required)
#      with Asm13.ml(i) in extraction/, the generated
#      driver/Artifactrows.ml, and ONE edit of driver/Driver.ml: compile_c_file's
#      [Compiler.transf_c_program csyntax] becomes [Artifactrows.certified csyntax], the certified
#      assembly of the row that the environment variable ARTIFACT_ROW names, in place of the
#      compilation.  parse_c_file (the C front end, which fills C2C's atom and section tables that the
#      printer reads), Compiler.apply_partial with Asmexpand.expand_program, AsmToJSON and
#      PrintAsm.print_program stay (the -export-clight file is not written: ccomp-cert's export hook
#      runs inside Compiler.transf_c_program).  make depend + make ccomp (Makefile.extr only), installed as
#      WORK/tree/bin/ccomp-artifact beside a copy of the pinned ccomp's compcert.ini (as run-row.sh
#      step 1 installs its ccomp: ccomp reads the compcert.ini beside its binary).
#   3. At each row, in WORK/<ROW>/ccomp and WORK/<ROW>/certified (copies of the row's .c files), at
#      the same command line: the pinned ccomp, and ccomp-artifact with ARTIFACT_ROW=<ROW>.  cmp: the
#      two .s files are byte for byte the same (line 2, the command line, too: the arguments are the
#      same), and the pinned ccomp's .s but line 2 is the pinned <X>.s but line 2 (run-row.sh step 3's
#      comparison; the -I directories of line 2 differ).
#   4. Two negative tests, at each row, each must differ from the pinned ccomp's .s at exactly one
#      line, so step 3's cmp rejects it: ccomp-artifact with ARTIFACT_NEGATIVE=1 prints the row's
#      asm13 with one instruction changed (the first Pret of the program, Pnop: ret against nop), and
#      with ARTIFACT_NEGATIVE=2 with one operand changed (the immediate of the program's
#      first Pmovl_ri or Pmovq_ri plus one, so the printer's operands are tested: movl $n against
#      movl $n+1).  At a program with no Pmovl_ri and no Pmovq_ri (the allocator
#      model's assembly at compose/link-row.sh's row LinkModel) the second test changes the constant
#      displacement of the program's first Pmovl_rm, Pmovq_rm, Pmov_rm_a, Pmovl_mr, Pmovq_mr or
#      Pmov_mr_a plus one instead (movl %ecx, 4(%rax) against movl %ecx, 5(%rax)); ccomp-artifact says
#      which on stderr, and the check is that the one changed line is that move with its displacement
#      one more and every other character the same.  At a program with an immediate move the test, its
#      check and its text are as before.
# Prints "artifact: ok row <ROW>: ..." at each row and "artifact: ok, N row(s) ..." at the end.
# Needs rocq, ocamlfind and menhir on PATH.
# ARTIFACT_ROCQ_INC (compose/link-row.sh step 4): more rocq load-path options for
# step 1, when SET's RowVal_<ROW>.vo files need libraries beside CompCert's and SET's (link-row.sh's
# rows need Bridge, HelperExports, Frontend and LeanImport); unset, step 1 is as before.
# ARTIFACT_CANONICAL_ATOMS=1 (link-row.sh step 4, whose rows' identifiers are clightgen's
# canonical ones): CERT_TREE's driver/Driver.ml must have compose/alloc-row.sh's edit (it sets
# Camlcoq.use_canonical_atoms when CCOMP_CANONICAL_ATOMS=1), and steps 3 and 4 run ccomp-artifact with
# CCOMP_CANONICAL_ATOMS=1, so that the C front end interns each name at the identifier asm13 has for it;
# the pinned ccomp runs with CCOMP_CANONICAL_ATOMS unset in every case.
set -eu
[ $# -ge 5 ] || { echo "usage: artifact.sh WORK SET PINNED INCLUDE ROW..."; exit 2; }
work=$1 set=$2 pinned=$3 include=$4
shift 4
rows=$*
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
stock=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built}
cert=${CCOMP_CERT:?set CCOMP_CERT to the ccomp-cert binary of the certified CompCert 3.18 tree}
certtree=${CERT_TREE:?set CERT_TREE to the certified CompCert 3.18 tree that frontend/build-ccomp-cert.sh makes}
say() { echo "artifact: $*"; }
die() { say "FAIL $*"; exit 1; }
[ -x "$cert" ] && [ -f "$(dirname "$cert")/compcert.ini" ] || die "no $cert with its compcert.ini"
# the OCaml switch that built the cert tree (its Makefile.config's MENHIR_DIR is <switch>/lib/menhirLib):
# its .cmi files are for that compiler only
sw=$(sed -n 's|^MENHIR_DIR=\(.*\)/lib/menhirLib$|\1|p' "$certtree/Makefile.config")
[ -n "$sw" ] && [ -x "$sw/bin/ocamlopt" ] || die "no OCaml switch of $certtree (MENHIR_DIR of its Makefile.config)"
canon=${ARTIFACT_CANONICAL_ATOMS:-0}
case $canon in 0) ;; 1) grep -q 'getenv_opt "CCOMP_CANONICAL_ATOMS" = Some "1" then Camlcoq.use_canonical_atoms := true' "$certtree/driver/Driver.ml" ||
  die "ARTIFACT_CANONICAL_ATOMS=1: $certtree/driver/Driver.ml has no CCOMP_CANONICAL_ATOMS edit (compose/alloc-row.sh)" ;;
  *) die "ARTIFACT_CANONICAL_ATOMS=$canon, not 0 or 1" ;; esac
PATH=$sw/bin:$PATH; export PATH
mkdir "$work"
work=$(cd "$work" && pwd) set=$(cd "$set" && pwd) pinned=$(cd "$pinned" && pwd) include=$(cd "$include" && pwd)
say "pinned ccomp $cert (sha256 $(sha256sum < "$cert" | cut -c1-16); $("$cert" -version 2>&1 | head -1); compcert.ini sha256 $(sha256sum < "$(dirname "$cert")/compcert.ini" | cut -c1-16), $(grep '^system=' "$(dirname "$cert")/compcert.ini")), its tree $certtree; rows: $rows; canonical atoms in ccomp-artifact: $canon"

say "1. Rocq: Asm13.v and its extraction, at $set"
inc="-R $stock/flocq Flocq -R $stock/MenhirLib MenhirLib"
for d in lib common x86_64 x86 backend cfrontend driver cparser export; do inc="$inc -R $stock/$d compcert.$d"; done
[ -z "${ARTIFACT_ROCQ_INC:-}" ] || { inc="$inc $ARTIFACT_ROCQ_INC"; say "ARTIFACT_ROCQ_INC: $ARTIFACT_ROCQ_INC"; }
mkdir "$work/rocq" "$work/ml"
cat "$root/audit/bridge/compose/trusted-assumptions.txt" "$root/audit/bridge/frontend/compiler-statement.txt" > "$work/trusted-compiled.txt"
for M in $rows; do [ -s "$set/RowVal_$M.vo" ] || die "row $M: no $set/RowVal_$M.vo"; done
{
  echo "(* Generated by audit/bridge/certify/artifact.sh: the certified assembly of each row, the closed term"
  echo "   of RowVal_<M>.asm13 (the tp of the row's release statement), for extraction. *)"
  echo "From compcert Require Asm."
  for M in $rows; do echo "From LeanCodegenParams Require RowVal_$M."; done
  for M in $rows; do echo "Definition asm13_$M : Asm.program := Eval cbv delta [RowVal_$M.asm13] in RowVal_$M.asm13."; done
  printf 'Lemma asm13_eqs :'
  sep=' '; for M in $rows; do printf '%s' "$sep(asm13_$M = RowVal_$M.asm13)"; sep=' /\ '; done
  echo "."
  echo "Proof. repeat split; reflexivity. Qed."
  echo "Print Assumptions asm13_eqs."
} > "$work/rocq/Asm13.v"
cat > "$work/rocq/Extr.v" <<EOF
(* Generated by audit/bridge/certify/artifact.sh: the extraction of Asm13.v under the directives of
   CompCert's extraction/extraction.v that name its modules. *)
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNativeString.
From Artifact Require Asm13.
Set Extraction Prefix "Coq".
Extraction Blacklist List String Int.
Set Extraction AccessOpaque.
Cd "$work/ml".
Extraction Library Asm13.
EOF
(cd "$work/rocq" && /usr/bin/time -o Asm13.time -f "%e s, MAXRSS %M KB" rocq compile -q $inc -R "$set" LeanCodegenParams -R . Artifact Asm13.v > Asm13.log 2>&1) ||
  { tail -30 "$work/rocq/Asm13.log"; die "Asm13.v ($(tail -1 "$work/rocq/Asm13.time" 2>/dev/null))"; }
python3 "$root/audit/bridge/scripts/check_assumptions.py" "$work/trusted-compiled.txt" "$work/rocq/Asm13.log" fail > "$work/rocq/assumptions.txt" 2>&1 ||
  { cat "$work/rocq/assumptions.txt"; die "Asm13.asm13_eqs: assumptions not in the trusted list"; }
say "Asm13.v: asm13_eqs Qed ($(tail -1 "$work/rocq/Asm13.time")), Print Assumptions in fail mode: $(head -1 "$work/rocq/assumptions.txt" | cut -c1-200)"
(cd "$work/rocq" && /usr/bin/time -o Extr.time -f "%e s, MAXRSS %M KB" rocq compile -q $inc -R "$set" LeanCodegenParams -R . Artifact Extr.v > Extr.log 2>&1) ||
  { tail -30 "$work/rocq/Extr.log"; die "Extr.v"; }
[ -s "$work/ml/Asm13.ml" ] && [ -s "$work/ml/Asm13.mli" ] || die "no $work/ml/Asm13.ml(i)"
! grep -q 'AXIOM TO BE REALIZED\|failwith' "$work/ml/Asm13.ml" || die "Asm13.ml extracts an axiom"
# (the extracted Asm13.mli opens Asm: "val asm13_<M> : program" is Asm.program)
grep -q '^open Asm$' "$work/ml/Asm13.mli" || die "Asm13.mli does not open Asm"
for M in $rows; do grep -q "^val asm13_$M : \(Asm\.\)\?program\$" "$work/ml/Asm13.mli" || die "Asm13.mli has no val asm13_$M : Asm.program"; done
nv=$(grep -c '^val ' "$work/ml/Asm13.mli") || die "Asm13.mli declares no value"  # grep -c exits 1 at 0: no silent set -e stop
[ "$nv" -eq "$(echo $rows | wc -w)" ] || die "Asm13.mli declares $nv values, not one per row"
# the modules Asm13.ml(i) name: it opens them (the extraction writes no qualified names here); each
# must be one of the cert tree's extracted modules
opens=$(sed -n 's/^open \([A-Za-z0-9_]*\)$/\1/p' "$work/ml/Asm13.ml" | tr '\n' ' ')
[ -n "$opens" ] || die "Asm13.ml opens no module"
for o in $opens; do [ -f "$certtree/extraction/$o.ml" ] || die "Asm13.ml opens $o, not a module of $certtree/extraction"; done
qual=$(grep -hv '^open ' "$work/ml/Asm13.ml" "$work/ml/Asm13.mli" | grep -o '\b[A-Z][A-Za-z0-9_]*\.[a-z_]' | sed 's/\..*//' | sort -u | tr '\n' ' ')
say "Extr.v: Asm13.ml ($(wc -c < "$work/ml/Asm13.ml") bytes, sha256 $(sha256sum < "$work/ml/Asm13.ml" | cut -c1-16); $(tail -1 "$work/rocq/Extr.time")); $nv values; Asm13.ml opens: $opens(each in $certtree/extraction); Asm13.mli opens: $(sed -n 's/^open //p' "$work/ml/Asm13.mli" | tr '\n' ' '); qualified module names: ${qual:-none}"

say "2. OCaml: make ccomp-artifact in $work/tree (cp -a of $certtree), ocamlopt $(ocamlopt -version) of $sw"
cp -a "$certtree" "$work/tree"
cp "$work/ml/Asm13.ml" "$work/ml/Asm13.mli" "$work/tree/extraction/"
{
  echo "(* Generated by audit/bridge/certify/artifact.sh: the certified assembly of each row, Asm13.asm13_<M>,"
  echo "   which Rocq extracted from RowVal_<M>.asm13; [certified] gives the one of the row ARTIFACT_ROW"
  echo "   names to compile_c_file (driver/Driver.ml) in place of Compiler.transf_c_program. *)"
  echo "let rows : (string * Asm.program) list = ["
  for M in $rows; do echo "  (\"$M\", Asm13.asm13_$M);"; done
  echo "]"
  cat <<'EOF'

(* The negative tests: the first instruction of the program (in the order of prog_defs and of each
   function's code) that [f] changes, changed. *)
let change_first (what : string) (f : Asm.instruction -> Asm.instruction option) (p : Asm.program) : Asm.program =
  let changed = ref false in
  let instr i = if !changed then i else (match f i with Some j -> changed := true; j | None -> i) in
  let def (id, g) =
    match g with
    | AST.Gfun (AST.Internal fn) when not !changed ->
        let code = List.map instr fn.Asm.fn_code in
        (id, AST.Gfun (AST.Internal { fn with Asm.fn_code = code }))
    | _ -> (id, g) in
  let defs = List.map def p.AST.prog_defs in
  if not !changed then failwith ("artifact: no " ^ what ^ " in the certified assembly");
  { p with AST.prog_defs = defs }

(* ARTIFACT_NEGATIVE=1: one instruction changed, the first Pret to Pnop. *)
let change_one = change_first "Pret" (function Asm.Pret -> Some Asm.Pnop | _ -> None)

(* ARTIFACT_NEGATIVE=2: one operand changed, the immediate of the first Pmovl_ri or Pmovq_ri plus one
   (modulo 2^32 or 2^64; Camlcoq's conversions, as TargetPrinter and Asmexpand use them). *)
let change_imm = change_first "Pmovl_ri or Pmovq_ri" (function
  | Asm.Pmovl_ri (rd, n) ->
      Some (Asm.Pmovl_ri (rd, Camlcoq.coqint_of_camlint (Int32.add (Camlcoq.camlint_of_coqint n) 1l)))
  | Asm.Pmovq_ri (rd, n) ->
      Some (Asm.Pmovq_ri (rd, Camlcoq.coqint_of_camlint64 (Int64.add (Camlcoq.camlint64_of_coqint n) 1L)))
  | _ -> None)

(* ARTIFACT_NEGATIVE=2 at a program with no Pmovl_ri and no Pmovq_ri: one operand changed,
   the constant displacement (Coq_inl n, printed as n) of the first Pmovl_rm, Pmovq_rm, Pmov_rm_a,
   Pmovl_mr, Pmovq_mr or Pmov_mr_a whose address has one, plus one. *)
let bump (a : Asm.addrmode) : Asm.addrmode option =
  match a with
  | Asm.Addrmode (b, s, Datatypes.Coq_inl n) ->
      Some (Asm.Addrmode (b, s, Datatypes.Coq_inl (Camlcoq.Z.add n Camlcoq.Z.one)))
  | _ -> None

let change_disp = change_first "Pmovl_ri, Pmovq_ri or move with a constant displacement" (function
  | Asm.Pmovl_rm (rd, a) -> (match bump a with Some a' -> Some (Asm.Pmovl_rm (rd, a')) | None -> None)
  | Asm.Pmovq_rm (rd, a) -> (match bump a with Some a' -> Some (Asm.Pmovq_rm (rd, a')) | None -> None)
  | Asm.Pmov_rm_a (rd, a) -> (match bump a with Some a' -> Some (Asm.Pmov_rm_a (rd, a')) | None -> None)
  | Asm.Pmovl_mr (a, rs) -> (match bump a with Some a' -> Some (Asm.Pmovl_mr (a', rs)) | None -> None)
  | Asm.Pmovq_mr (a, rs) -> (match bump a with Some a' -> Some (Asm.Pmovq_mr (a', rs)) | None -> None)
  | Asm.Pmov_mr_a (a, rs) -> (match bump a with Some a' -> Some (Asm.Pmov_mr_a (a', rs)) | None -> None)
  | _ -> None)

let has_imm (p : Asm.program) : bool =
  List.exists (fun (_, g) ->
      match g with
      | AST.Gfun (AST.Internal fn) ->
          List.exists (function Asm.Pmovl_ri _ | Asm.Pmovq_ri _ -> true | _ -> false) fn.Asm.fn_code
      | _ -> false)
    p.AST.prog_defs

let certified (_ : Csyntax.program) : Asm.program Errors.res =
  match Sys.getenv_opt "ARTIFACT_ROW" with
  | None -> failwith "artifact: ARTIFACT_ROW is not set"
  | Some row ->
      match List.assoc_opt row rows with
      | None -> failwith ("artifact: no certified assembly of the row " ^ row)
      | Some p ->
          match Sys.getenv_opt "ARTIFACT_NEGATIVE" with
          | None -> Errors.OK p
          | Some "1" -> Errors.OK (change_one p)
          | Some "2" when has_imm p ->
              prerr_endline "artifact: second negative test: changed immediate"; Errors.OK (change_imm p)
          | Some "2" ->
              prerr_endline "artifact: second negative test: changed displacement"; Errors.OK (change_disp p)
          | Some v -> failwith ("artifact: ARTIFACT_NEGATIVE=" ^ v ^ ", not 1 or 2")
EOF
} > "$work/tree/driver/Artifactrows.ml"
python3 - "$work/tree/driver/Driver.ml" <<'EOF'
import sys
p = sys.argv[1]
s = open(p).read()
old, new = "(Compiler.transf_c_program csyntax)", "(Artifactrows.certified csyntax)"
if s.count(old) != 1:
    sys.exit(f"artifact: {p}: {s.count(old)} occurrences of {old}, not one")
open(p, "w").write(s.replace(old, new))
EOF
say "Driver.ml edit: $(diff "$certtree/driver/Driver.ml" "$work/tree/driver/Driver.ml" | grep '^[<>]' | sed 's/  */ /g' | tr '\n' ' ')"
(cd "$work/tree" && make -f Makefile.extr depend > "$work/make.log" 2>&1 &&
  make -j"${MAKE_JOBS:-4}" -f Makefile.extr ccomp >> "$work/make.log" 2>&1) ||
  { tail -30 "$work/make.log"; die "make"; }
grep -q 'Artifactrows' "$work/tree/.depend.extr" || die "Artifactrows is not in .depend.extr"
mkdir -p "$work/tree/bin"
cp "$work/tree/ccomp" "$work/tree/bin/ccomp-artifact"
cp "$(dirname "$cert")/compcert.ini" "$work/tree/bin/compcert.ini"
say "installed $work/tree/bin/ccomp-artifact with $(dirname "$cert")/compcert.ini; make rebuilt: $(grep '^OCAMLOPT' "$work/make.log" | sed 's/OCAMLOPT *//' | tr '\n' ' ')"

say "3. and 4. each row: the pinned ccomp, the certified assembly, the two negative tests"
n=0 ni=0 nm=0
for M in $rows; do
  X=${M}Wrap
  pdir=$pinned/$X/export
  if [ ! -s "$pdir/$X.v" ] && [ -n "${HELPER_EXPORTS:-}" ] && [ -s "$HELPER_EXPORTS/Export$X.v" ]; then
    # check-asmbridge.sh step 2's helper export: line 2's -export-clight names <X>.v
    pdir=$work/pin/$X/export
    mkdir -p "$pdir" && cp "$HELPER_EXPORTS"/*.c "$pdir/" && cp "$HELPER_EXPORTS/Export$X.v" "$pdir/$X.v" &&
      sed "2s/ -export-clight Export$X\.v / -export-clight $X.v /" "$HELPER_EXPORTS/$X.s" > "$pdir/$X.s" ||
      die "row $M: the export dir from $HELPER_EXPORTS"
  fi
  [ -s "$pdir/$X.s" ] && [ -s "$pdir/$X.c" ] || die "row $M: no pinned $pdir/$X.s and $X.c"
  line2=$(sed -n 2p "$pdir/$X.s")
  case $line2 in "# Command line: "*) ;; *) die "row $M: line 2 of $pdir/$X.s is not the command line" ;; esac
  set -- -I "$root/audit/fixtures/compcert-include" -I "$include" $(printf '%s\n' "${line2#\# Command line: }" | awk '{for (i = 1; i <= NF; i++) { if ($i == "-I") { i++; continue } print $i }}')
  for d in ccomp certified negative negative2; do mkdir -p "$work/$M/$d" && cp "$pdir"/*.c "$work/$M/$d/"; done
  (cd "$work/$M/ccomp" && env -u ARTIFACT_ROW -u ARTIFACT_NEGATIVE -u CCOMP_CANONICAL_ATOMS "$cert" "$@") > "$work/$M/ccomp.log" 2>&1 ||
    { cat "$work/$M/ccomp.log"; die "row $M: the pinned ccomp"; }
  (cd "$work/$M/certified" && env -u ARTIFACT_NEGATIVE CCOMP_CANONICAL_ATOMS="$canon" ARTIFACT_ROW="$M" "$work/tree/bin/ccomp-artifact" "$@") > "$work/$M/certified.log" 2>&1 ||
    { cat "$work/$M/certified.log"; die "row $M: ccomp-artifact"; }
  (cd "$work/$M/negative" && CCOMP_CANONICAL_ATOMS="$canon" ARTIFACT_ROW="$M" ARTIFACT_NEGATIVE=1 "$work/tree/bin/ccomp-artifact" "$@") > "$work/$M/negative.log" 2>&1 ||
    { cat "$work/$M/negative.log"; die "row $M: ccomp-artifact, negative test"; }
  (cd "$work/$M/negative2" && CCOMP_CANONICAL_ATOMS="$canon" ARTIFACT_ROW="$M" ARTIFACT_NEGATIVE=2 "$work/tree/bin/ccomp-artifact" "$@") > "$work/$M/negative2.log" 2>&1 ||
    { cat "$work/$M/negative2.log"; die "row $M: ccomp-artifact, second negative test"; }
  sc=$work/$M/ccomp/$X.s st=$work/$M/certified/$X.s sn=$work/$M/negative/$X.s sm=$work/$M/negative2/$X.s
  cmp "$sc" "$st" || { diff "$sc" "$st" | head -20; die "row $M: the pinned ccomp's $X.s is not the certified assembly's"; }
  sed 2d "$pdir/$X.s" > "$work/$M/pinned-but-2.s"
  sed 2d "$sc" > "$work/$M/ccomp-but-2.s"
  cmp "$work/$M/pinned-but-2.s" "$work/$M/ccomp-but-2.s" || { diff "$work/$M/pinned-but-2.s" "$work/$M/ccomp-but-2.s" | head -20; die "row $M: the pinned ccomp's $X.s (but line 2) is not the pinned $X.s"; }
  ! cmp -s "$sc" "$sn" || die "row $M: negative test: the changed assembly prints the pinned ccomp's $X.s"
  nd=$(diff "$sc" "$sn" | grep -c '^[<>]' || true)
  dl=$(diff "$sc" "$sn" | grep '^[<>]' | tr '\t' ' ' | sed 's/  */ /g' | tr '\n' ' ')
  [ "$nd" -eq 2 ] || { diff "$sc" "$sn" | head -20; die "row $M: negative test: $nd changed lines, not 2"; }
  ! cmp -s "$sc" "$sm" || die "row $M: second negative test: the changed operand prints the pinned ccomp's $X.s"
  nd2=$(diff "$sc" "$sm" | grep -c '^[<>]' || true)
  dl2=$(diff "$sc" "$sm" | grep '^[<>]' | tr '\t' ' ' | sed 's/  */ /g' | tr '\n' ' ')
  [ "$nd2" -eq 2 ] || { diff "$sc" "$sm" | head -20; die "row $M: second negative test: $nd2 changed lines, not 2"; }
  kind2=$(sed -n 's/^artifact: second negative test: changed \(immediate\|displacement\)$/\1/p' "$work/$M/negative2.log")
  case $kind2 in
    immediate)
      diff "$sc" "$sm" | grep '^>' | tr '\t' ' ' | grep -q '^> *mov\(l\|q\|absq\) \$' ||
        { diff "$sc" "$sm"; die "row $M: second negative test: the changed line is not an immediate move"; }
      ni=$((ni + 1)) ;;
    displacement)
      python3 - "$sc" "$sm" <<'PY' ||
import re, sys
a = open(sys.argv[1]).read().split("\n")
b = open(sys.argv[2]).read().split("\n")
d = [(x, y) for x, y in zip(a, b) if x != y]
r = re.compile(r"(-?[0-9]+)\(")
ok = len(a) == len(b) and len(d) == 1 and re.match(r"\tmov[lq]\t", d[0][0]) is not None
if ok:
    x, y = d[0]
    mx, my = list(r.finditer(x)), list(r.finditer(y))
    ok = (len(mx) == 1 and len(my) == 1 and int(my[0].group(1)) == int(mx[0].group(1)) + 1
          and x[:mx[0].start()] == y[:my[0].start()] and x[mx[0].end():] == y[my[0].end():])
sys.exit(0 if ok else 1)
PY
        { diff "$sc" "$sm"; die "row $M: second negative test: the changed line is not a move whose displacement is one more"; }
      nm=$((nm + 1)) ;;
    *) cat "$work/$M/negative2.log"; die "row $M: second negative test: negative2.log does not say which operand changed" ;;
  esac
  n=$((n + 1))
  say "ok row $M: $X.s by the pinned ccomp = the certified asm13_$M printed (cmp, $(wc -l < "$sc") lines, sha256 $(sha256sum < "$sc" | cut -c1-16)); = the pinned $X.s but line 2; negative tests rejected (one changed instruction, cmp differs at $(diff "$sc" "$sn" | head -1): $dl; one changed $kind2, at $(diff "$sc" "$sm" | head -1): $dl2)"
done
if [ "$nm" -eq 0 ]; then
  say "ok, $n row(s): the pinned ccomp's output is the certified assembly at every row; $((2 * n)) negative tests rejected ($n changed instructions, $n changed immediates)"
else
  say "ok, $n row(s): the pinned ccomp's output is the certified assembly at every row; $((2 * n)) negative tests rejected ($n changed instructions, $ni changed immediates, $nm changed displacements)"
fi
