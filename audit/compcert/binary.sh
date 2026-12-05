#!/bin/sh
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Build the x86-64 binary of the program of a run file with CompCert 3.18's
# own extracted compiler, link it with the Lean 4.35.0 runtime, run it and
# check its exit code (audit/compcert/README.md, "The extracted driver"):
#
#   COMPCERT_TREE=/path/to/CompCert audit/compcert/binary.sh \
#     <RocqDirectory> <RocqModule> <Program> <Theorem> [<LeanModule>]
#
# <RocqDirectory> holds the compiled run file <RocqModule>.vo and the .vo
# files it needs; <RocqModule>.<Theorem> is its Asm theorem and
# <RocqModule>.<Program> the program of that theorem. For a module exported
# by audit/compcert/export.sh they are its directory, LeanCodegenRun,
# leancodegen_run_program and leancodegen_asm_terminates. The exit code the
# binary must return is read from the statement of the theorem (step 1). The
# Lean modules that
# <LeanModule> imports, directly or not, whose sources are under
# LEAN_SOURCE_DIRS (default ". tests") are linked: their module initializers
# are external functions of the program.
#
# COMPCERT_TREE is the CompCert 3.18 tree of audit/compcert/README.md, with
# its OCaml modules compiled (the build of ccomp leaves the .cmx files of
# extraction/, lib/, common/, x86/, backend/, cfrontend/, cparser/, driver/,
# export/ and debug/). rocq, ocamlopt.opt and gcc must be on PATH.
#
# Steps, all under OUT (default <RocqDirectory>/binary):
# 1. rocq compiles audit/compcert/ProgramExtraction.v, followed by
#    `Require <RocqModule>.` and `Separate Extraction <RocqModule>.<Program>.`,
#    next to the .vo files of <RocqDirectory>; it writes extraction/. The
#    modules that the CompCert tree does not have (the program file, the
#    runtime contracts and the run file) are kept; the others are the tree's
#    own. rocq then compiles BinaryExitCode.v, which fails unless the
#    statement of <RocqModule>.<Theorem> applies
#    `Compiler.transf_clight_program` to <RocqModule>.<Program>, and prints
#    `Int.unsigned r mod 256` for the first `Terminates t r` of the statement:
#    the exit code of a process whose `main` returns `r`.
# 2. ocamlopt compiles the kept modules, ProgramValue.ml (`let program =
#    <RocqModule>.<Program>`) and audit/compcert/AsmDriver.ml against the
#    tree's compiled modules and links them with all of ccomp's modules
#    except driver/Driver.cmx, in ccomp's link order.
# 3. The driver compiles the program (Compiler.transf_clight_program, then
#    Asmexpand.expand_program) and prints program.s with PrintAsm.
# 4. gcc assembles it with the asm options of the tree's compcert.ini;
#    audit/compcert/check_bool_results.py checks that program.o calls no
#    `_Bool` function compiled outside CompCert and that program.s extends
#    each 8- and 16-bit external result; leanc
#    links it with audit/compcert/lean_inline_exports.c (its definitions of
#    the symbols that program.o defines made local), the object files of
#    the Lean modules above (built by lake), and the runtime and libraries
#    leanc links into every Lean program.
# 5. The binary runs; the script fails unless its exit code is the one of
#    step 1.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
tree=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with the audit modules built}
# The tree is identified by its path, not by `ccomp -version` (the v3.18
# release prints 3.17; audit/compcert/README.md).
echo "CompCert tree: $(cd "$tree" && pwd -P)"
usage="usage: audit/compcert/binary.sh <RocqDirectory> <RocqModule> <Program> <Theorem> [<LeanModule>]"
rocqdir=$(cd "${1:?$usage}" && pwd)
rocqmodule=${2:?$usage}
program=${3:?$usage}
theorem=${4:?$usage}
leanmodule=${5:-}
coqc=${COQC:-rocq compile}
ocamlopt=${OCAMLOPT:-ocamlopt.opt}
prefix=$(lean --print-prefix)
out=${OUT:-$rocqdir/binary}
test -f "$rocqdir/$rocqmodule.vo" || { echo "$rocqdir/$rocqmodule.vo is missing: compile the run file first" >&2; exit 1; }

rm -rf "$out"
mkdir -p "$out/rocq" "$out/extraction" "$out/ocaml" "$out/link"

# 1. Extraction.
for vo in "$rocqdir"/*.vo; do
  ln -s "$vo" "$out/rocq/$(basename "$vo")"
done
{
  cat audit/compcert/ProgramExtraction.v
  printf 'Require %s.\nSeparate Extraction %s.%s.\n' "$rocqmodule" "$rocqmodule" "$program"
} > "$out/rocq/ProgramExtraction.v"
includes=""
for dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
  includes="$includes -R $tree/$dir compcert.$dir"
done
includes="$includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
(cd "$out/rocq" && $coqc -q $includes ProgramExtraction.v)
cat > "$out/rocq/BinaryExitCode.v" <<EOF
From Stdlib Require Import ZArith.
From compcert Require Import Integers Smallstep Behaviors Compiler.
Require $rocqmodule.

Definition binary_exit_code : Z := ltac:(
  let T := type of $rocqmodule.$theorem in
  lazymatch T with
  | context [Compiler.transf_clight_program ?p] =>
      tryif constr_eq p $rocqmodule.$program then idtac
      else fail "the statement of $theorem is not about $program"
  | _ => fail "the statement of $theorem does not mention transf_clight_program"
  end;
  lazymatch T with
  | context [Terminates _ ?r] => exact (Z.modulo (Int.unsigned r) 256)
  | _ => fail "the statement of $theorem has no Terminates behaviour"
  end).

Eval vm_compute in binary_exit_code.
EOF
expected=$(cd "$out/rocq" && $coqc -q $includes BinaryExitCode.v | sed -n 's/^ *= \([0-9][0-9]*\)\(%Z\)\{0,1\}$/\1/p')
test -n "$expected" || { echo "no exit code in the statement of $rocqmodule.$theorem" >&2; exit 1; }
echo "exit code of the statement of $rocqmodule.$theorem: $expected"
kept=""
for ml in "$out"/extraction/*.ml; do
  module=$(basename "$ml" .ml)
  if [ -f "$tree/extraction/$module.ml" ]; then
    rm -f "$out/extraction/$module.ml" "$out/extraction/$module.mli"
  else
    kept="$kept $module"
  fi
done
echo "extracted modules not in the CompCert tree:$kept"

# 2. The driver.
ocamlinc=""
for dir in extraction lib common x86 backend cfrontend cparser driver export debug; do
  ocamlinc="$ocamlinc -I $tree/$dir"
done
menhir=$(sed -n 's/^MENHIR_DIR=//p' "$tree/Makefile.config")
flags="-g -strict-sequence -safe-string $ocamlinc -I $menhir -I +str -I +unix"
cp audit/compcert/AsmDriver.ml "$out/ocaml/"
printf 'let program = %s.%s\nlet name = "%s"\n' "$rocqmodule" "$program" "$program" > "$out/ocaml/ProgramValue.ml"
order=$(cd "$out/extraction" && ocamldep -sort ./*.ml)
objects=""
for ml in $order; do
  module=$(basename "$ml" .ml)
  (cd "$out/extraction" && $ocamlopt $flags -I . -c "$module.mli" && $ocamlopt $flags -I . -w -a -c "$module.ml")
  objects="$objects $out/extraction/$module.cmx"
done
(cd "$out/ocaml" && $ocamlopt $flags -I ../extraction -c ProgramValue.ml && $ocamlopt $flags -I ../extraction -c AsmDriver.ml)
ccomp_objects=$(cd "$tree" && tools/modorder .depend.extr driver/Driver.cmx | tr ' ' '\n' | grep -v '^driver/Driver.cmx$' | grep -v '^$' | sed "s|^|$tree/|")
$ocamlopt $flags -o "$out/ocaml/lean_codegen_asm_driver" str.cmxa unix.cmxa menhirLib.cmxa \
  $ccomp_objects $objects "$out/ocaml/ProgramValue.cmx" "$out/ocaml/AsmDriver.cmx"

# 3. Compilation to assembly.
COMPCERT_CONFIG="$tree/compcert.ini" "$out/ocaml/lean_codegen_asm_driver" "$out/link/program.s"

# 4. Assembly and link.
asm_options=$(sed -n 's/^asm_options=//p' "$tree/compcert.ini")
gcc $asm_options "$out/link/program.s" -o "$out/link/program.o"
echo "undefined symbols of program.o:" $(nm -u "$out/link/program.o" | awk '{print $2}')
python3 audit/compcert/check_bool_results.py --include "$prefix/include" \
  "$out/link/program.o" "$out/link/program.s"
cc -O2 -fPIC -I "$prefix/include" -c audit/compcert/lean_inline_exports.c -o "$out/link/lean_inline_exports.o"
# The lean.h functions whose Clight body the program carries (the header-table
# bodies, such as lean_uint32_add) are defined by program.o too; they are made
# local in lean_inline_exports.o, so the link has one global definition of each
# symbol and the program calls its own CompCert-compiled body.
nm -g --defined-only "$out/link/program.o" | awk '{print $3}' | sort > "$out/link/program.defined"
nm -g --defined-only "$out/link/lean_inline_exports.o" | awk '{print $3}' | sort > "$out/link/lean_inline_exports.defined"
carried=$(comm -12 "$out/link/program.defined" "$out/link/lean_inline_exports.defined")
echo "lean_inline_exports.c definitions also defined by program.o, made local: $(echo $carried | wc -w)" $carried
if [ -n "$carried" ]; then
  objcopy $(for s in $carried; do printf ' --localize-symbol=%s' "$s"; done) "$out/link/lean_inline_exports.o"
fi
modules=$(LEAN_MODULE="$leanmodule" LEAN_SOURCE_DIRS="${LEAN_SOURCE_DIRS:-. tests}" python3 - <<'PY'
import os, re
directories = os.environ["LEAN_SOURCE_DIRS"].split()
def source(module):
    for directory in directories:
        path = os.path.join(directory, module.replace(".", "/") + ".lean")
        if os.path.isfile(path):
            return path
    return None
def imports(module):
    path = source(module)
    if path is None:
        return []
    found = []
    for line in open(path):
        match = re.match(r"\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", line)
        if match:
            found.append(match.group(1))
    return found
root = os.environ["LEAN_MODULE"]
seen, todo = set(), (imports(root) if root else [])
while todo:
    module = todo.pop()
    if module in seen or source(module) is None:
        continue
    seen.add(module)
    todo.extend(imports(module))
print(" ".join(sorted(seen)))
PY
)
echo "linked Lean modules: $modules"
lean_objects=""
if [ -n "$modules" ]; then
  lake build $(for m in $modules; do printf '+%s:o.export ' "$m"; done) | tail -1
  lean_objects=$(for m in $modules; do printf '.lake/build/ir/%s.c.o.export ' "$(echo "$m" | tr . /)"; done)
fi
"$prefix/bin/leanc" "$out/link/program.o" "$out/link/lean_inline_exports.o" $lean_objects \
  -o "$out/link/program"

# 5. Run.
set +e
"$out/link/program"
code=$?
set -e
echo "exit code of $out/link/program: $code (expected $expected)"
test "$code" -eq "$expected"
