# CompCert frontend fixtures

These fixtures check that the Lean models of `lean.h` functions, the static object literals and
the object structures agree with CompCert 3.18's output. They need CompCert 3.18 (`clightgen`,
`ccomp`) on PATH, or `COMPCERT_ENV` set to a script that puts it there, and `lake build
LeanCodegen`. Run, from the repository root:

```bash
python3 audit/fixtures/check_header_models.py --self-test   # header models against clightgen
audit/fixtures/ground/check.sh                              # ground statics
audit/fixtures/objects/check.sh                             # object structures
```

Each script exits with status 1 when an output differs.

## Slices

Each `*_exact_slice.c` is a release-preprocessed slice of Lean 4.35.0's
`lean.h` together with a small probe that keeps the slice's functions alive.
The other files are CompCert 3.18 output for that slice, generated inside this
directory:

```bash
clightgen -Icompcert-include -dparse $DEFINES X.c
ccomp -Icompcert-include -dparse -dclight -dcminor -c $DEFINES X.c
```

The line `Definition version := "3.17".` in each `X.v` is CompCert 3.18 output: the `VERSION`
file of the v3.18 release tarball still says 3.17, so its `clightgen` prints that version
(`audit/compcert/README.md` identifies a v3.18 tree by its tarball and commit instead).

`clightgen` writes `X.v` (post-`SimplLocals` Clight) and `X.parsed.c`;
`ccomp` writes the same `X.parsed.c`, the pre-`SimplLocals` Clight
`X.light.c`, and also `X.cm` and `X.o`, which are not kept. The Lean models
of these Clight functions are

| Slice | Lean model |
| --- | --- |
| `ctor_release_exact_slice` | `LeanCodegen.EmitC.CtorReleaseHeaderClight` |
| `generated_main_inline_helpers_exact_slice` | `LeanCodegen.EmitC.GeneratedMain.InlineHeaderClight` |
| `initialization_success_exact_slice` | `LeanCodegen.EmitC.InitializationHeaderClight` |
| `is_shared_exact_slice` | `LeanCodegen.EmitC.IsSharedHeaderClight` |
| `lean_obj_tag_exact_slice` | `LeanCodegen.EmitC.LeanObjectTagClight` |
| `literal_nat_exact_slice` | `LeanCodegen.EmitC.LiteralInlineClight` |
| `projection_getters_exact_slice` | `LeanCodegen.EmitC.ProjectionHeaderClight` |
| `scalar_header_slice` | `LeanCodegen.EmitC.UIntHeaderClight`, `LeanCodegen.EmitC.FloatHeaderClight` |
| `usize_header_slice` | `LeanCodegen.EmitC.UIntHeaderClight` at `Width.uint64` |
| `bool_header_slice` | `LeanCodegen.EmitC.UIntHeaderClight.conversion` at `Width.uint8` |
| `nat_compare_slice` | `LeanCodegen.EmitC.NatCompareClight` |
| `nat_to_int_slice` | `LeanCodegen.EmitC.NatToIntClight` |
| `uint_of_nat_slice` | `LeanCodegen.EmitC.OfNatClight` |
| `int_of_nat_slice` | `LeanCodegen.EmitC.OfNatClight` (`clight1IntOfNatFunction`) |
| `int_of_int_slice` | `LeanCodegen.EmitC.OfNatClight` (`clight1IntOfNatFunction` at `ofIntInner`), `LeanCodegen.EmitC.NatCompareClight` (`clight1ScalarToIntFunction`) |
| `uint_of_nat_mk_slice` | `LeanCodegen.EmitC.OfNatClight` (`clight1OfNatMkFunction`), `LeanCodegen.EmitC.CtorReleaseHeaderClight` (`decFunction`) |

`scalar_header_slice.c` holds the `uint8_t`, `uint16_t`, `uint32_t`, `uint64_t` and `double`
functions of `lean.h` (lines 2158-2308, 3318-3330 and 3414-3415 of the 4.35.0 header) with
`static inline` removed, so that CompCert keeps every definition, after `#include <stdint.h>` and
`#include <stddef.h>`. Its Lean models (`LeanCodegen/Runtime/Header/Inline/UInt.lean`,
`LeanCodegen/Runtime/Header/Inline/Float.lean`), at the instances that the header theorems state,
are compared with `clightgen`'s output for `lean.h` by `check_header_models.py` (below).

`usize_header_slice.c` holds the `size_t` functions of `lean.h` (lines 2316-2346 of the 4.35.0
header, without `lean_usize_log2`) and the `uint64_t` functions of the same names (lines
2270-2308), prepared in the same way. In both `usize_header_slice.v` and
`usize_header_slice.light.c`, the definitions of `lean_usize_add`, `sub`, `div`, `mod`, `land`,
`lor`, `xor`, `complement`, `neg`, `dec_eq`, `dec_lt`, `dec_le`, `to_uint8`, `to_uint16` and
`to_uint32` are textually equal to those of the `lean_uint64_*` functions, and
`lean_usize_to_uint64` to `lean_uint64_to_usize` (a Python comparison of the printed
definitions, not committed). They differ for `mul` (`a1*a2` against `1U*a1*a2`) and the shifts
(`b % (sizeof(size_t) * 8)` against `b % 64`). `LeanCodegen/Tactic/Header/USize.lean` states its
theorems for the 16 equal bodies, for `mul` at the body `UIntHeaderClight.sizeMul` and for the
shifts at `UIntHeaderClight.sizeShiftLeft` and `sizeShiftRight`
(`LeanCodegen/Runtime/Header/Inline/SizeShift.lean`), whose `sizeof(size_t)` the
concrete model evaluates at the composite environment (8 on LP64).

`bool_header_slice.c` holds `lean_bool_to_uint8` to `lean_bool_to_usize` (lines 2139-2143) and
`lean_uint8_to_uint16` to `lean_uint8_to_usize` (lines 2184-2187), prepared in the same way. In
`bool_header_slice.v` and `bool_header_slice.light.c` the definitions of `lean_bool_to_uint16`,
`uint32`, `uint64` and `usize` are textually equal to those of `lean_uint8_to_uint16`, …,
`lean_uint8_to_usize`; `lean_bool_to_uint8` is `return a;`, with no cast.

`nat_compare_slice.c` holds `lean_nat_eq`, `lean_nat_le`, `lean_nat_lt` and their `dec`
wrappers (lean.h:1734-1778 of the 4.35.0 header) after declarations of `lean_is_scalar` (the
adapted declaration), `lean_nat_big_eq`, `lean_nat_big_le` and `lean_nat_big_lt`, with
`LEAN_LIKELY(x)` defined as `(x)` and a probe `leancodegen_nat_compare_probe` that calls the three
wrappers.

`nat_to_int_slice.c` holds `lean_unbox` and `lean_nat_to_int` (lean.h:1879-1889 of the 4.35.0
header, with `LEAN_MAX_SMALL_INT` of lean.h:1826) after declarations of `lean_is_scalar` (the
adapted declaration) and `lean_big_size_t_to_int`, and a probe `leancodegen_nat_to_int_probe` that
calls `lean_nat_to_int`.

`uint_of_nat_slice.c` holds `lean_uint8_of_nat`, `lean_uint16_of_nat`, `lean_uint32_of_nat`,
`lean_uint64_of_nat` and `lean_usize_of_nat` (lean.h:2154, :2192, :2229, :2267, :2313 of the
4.35.0 header) after declarations of `lean_is_scalar` (the adapted declaration), `lean_unbox`
(declared, as at the LP64 header of the contract route) and the five `lean_uintN_of_big_nat`
(lean.h:2153, :2191, :2228, :2266, :2312, `LEAN_EXPORT` read as `extern`), and a probe
`leancodegen_uint_of_nat_probe` that calls the five functions. `check_header_models.py` also
compares the five bodies with clightgen's output for lean.h itself.

`int_of_nat_slice.c` holds `lean_int8_of_nat`, `lean_int16_of_nat`, `lean_int32_of_nat`,
`lean_int64_of_nat` and `lean_isize_of_nat` (lean.h:2382, :2523, :2663, :2803, :2945 of the
4.35.0 header) after the same declarations of `lean_is_scalar` and `lean_unbox` and each after
the declaration of its `lean_intN_of_big_int` (lean.h:2369, :2510, :2650, :2790, :2932,
`LEAN_EXPORT` read as `extern`), and a probe `leancodegen_int_of_nat_probe` that calls the five
functions. Its `X.light.c` keeps the variable `res` of each in memory, as the Lean model
`clight1IntOfNatFunction` does; `X.v` has it as a temporary after `SimplLocals`.
`check_header_models.py` also compares the five bodies with clightgen's output for lean.h itself.

`int_of_int_slice.c` holds `lean_scalar_to_int64` (lean.h:1863 of the 4.35.0 header, its `assert`
empty under `NDEBUG`) and `lean_int8_of_int`, `lean_int16_of_int`, `lean_int32_of_int`,
`lean_int64_of_int` and `lean_isize_of_int` (lean.h:2370, :2511, :2651, :2791, :2933) after the
declarations of `lean_is_scalar` (the adapted declaration) and `lean_unbox`, each after the
declaration of its `lean_intN_of_big_int` (lean.h:2369, :2510, :2650, :2790, :2932, `LEAN_EXPORT`
read as `extern`), and a probe `leancodegen_int_of_int_probe` that calls the five functions. As in
`int_of_nat_slice`, its `X.light.c` keeps the variable `res` of each in memory, as the Lean model
`clight1IntOfNatFunction` at the inner call `OfNatClight.ofIntInner` does, and its scalar branch
calls `lean_scalar_to_int64`, whose body is `clight1ScalarToIntFunction` at the return type
`long long`. `check_header_models.py` also compares the six bodies with clightgen's output for
lean.h itself.

`uint_of_nat_mk_slice.c` holds `lean_uint8_of_nat_mk`, `lean_uint16_of_nat_mk`,
`lean_uint32_of_nat_mk`, `lean_uint64_of_nat_mk` and `lean_usize_of_nat_mk` (lean.h:2156, :2194,
:2231, :2269, :2315 of the 4.35.0 header, the externs of `UInt8.ofBitVec`, …, `USize.ofBitVec`),
each after its `lean_uintN_of_nat` and the declaration of its `lean_uintN_of_big_nat` as in
`uint_of_nat_slice.c`, after the declarations of `lean_is_scalar` (the adapted declaration),
`lean_unbox` and `lean_dec_ref` and the definition of `lean_dec` (lean.h:730, without
`LEAN_ALWAYS_INLINE`), and a probe `leancodegen_uint_of_nat_mk_probe` that calls the five
functions. Its `X.light.c` keeps the variable `r` of each in memory, as the Lean model
`clight1OfNatMkFunction` does; `X.v` has it as a temporary after `SimplLocals`. Its `f_lean_dec`
is that of `ctor_release_exact_slice.v` (the model `CtorReleaseHeaderClight.decFunction`) up to the
tag of the structure (`_lean_object` here, `__189` there) and line breaks.
`check_header_models.py` also compares the five bodies with clightgen's output for lean.h itself.

`DEFINES` is `-DLEAN_COMPCERT` for the slices whose Lean model assumes the
header patched by `audit/compcert/lean_is_scalar_adapted.patch`:
`lean_obj_tag_exact_slice`, `ctor_release_exact_slice` and
`generated_main_inline_helpers_exact_slice`. Under that macro `lean_is_scalar`
is only declared and CompCert emits it as `EF_external "lean_is_scalar"`. The
generated-main slice does not call `lean_is_scalar`, so its output is the same
with or without the macro. The other slices are generated without it.

Anonymous structures are numbered by CompCert's elaborator after every
identifier declared by the included system headers, so names such as `_189`
depend on the host's `stdint.h`; the Lean models are parametric in all
identifiers.

Both CompCert printers drop a `Sskip` on either side of a sequence
(CompCert's `ExportClight` and `PrintClight` modules), so `X.v` and
`X.light.c` show `SimplExpr`'s output without the `Ssequence Sskip` wrappers
that its `makeseq` inserts for every `return`, `if`, and expression
statement. `clightgen -csyntax` exports the Csyntax AST without that loss;
`SimplExpr.transl_function` run on it in Rocq gives the frontend's output
with those wrappers.

## Ground statics

`ground/` records what CompCert 3.18 does with the static object literals that
Lean 4.35's `emitGroundDecl` prints. `GroundStatics.lean` holds the string,
constructor and closure literals of `tests/LeanCodegenTest/Codegen/Ground.lean`
and `GroundEmpty.lean` a closure with no fixed argument and an empty array;
both import only `Init`, and `GroundStatics.c` and `GroundEmpty.c` are what
`lean -c` prints for them. `adapt.py` rewrites every literal that initializes a
flexible array member with n > 0 elements to a structure type whose last member
is an array of n elements, with a `_Static_assert` that it is at the offset of
the flexible array member, and drops every empty initializer `.m = {}`; its
outputs are `GroundStatics.adapted.c` and `GroundEmpty.adapted.c`.
`diagnostics.txt` holds the messages and exit codes of `ccomp -c` and
`clightgen` on the four files: "initializer element is not a compile-time
constant (Assertion failed)" at the 8 literals of `GroundStatics.c` that
initialize a flexible array member, "syntax error after '{' and before '}'" at
the `.m_objs = {}` of `GroundEmpty.c`, and exit 0 for both adapted files. It
ends with the bytes of the static objects of the adapted files whose
initializers hold no address (`objects.py`, from `clightgen`'s `gvar_init`),
and then the comparison with the Lean lowering (`compare.py`): `LeanBytes.lean`,
run with `lake env lean` at the repository root, elaborates each fixture module
in a fresh environment, checks its recording with the bridge check, emits its
function section with the transparent emitter and lowers every global
definition with `ToClight.lowerGlobalDefinition` under the context of
`certify_codegen`. `compare.py` checks that the C line of each global is a line
of the C file `lean -c` printed and that the bytes and addresses of each global
the lowering gives initializers are `clightgen`'s initializers followed by tail
padding, zero bytes up to the 8-byte alignment of the structure. The lowering
gives initializers to every global of both modules: the string objects
(`ToClight.groundInitializer?`), the constructor, closure and array objects and
the pointers `l_x = &l_x_value` (`ToClight.objectInitializer?`), whose address
initializers `Init_addrof` name the same globals as `clightgen`'s. The only
differences are recorded, not compared: the tail padding of the string objects
(2 to 6 bytes), and the unused static pointers `l_x___closed__n`, which
`clightgen` drops and the lowering keeps. `compare.py` fails when the bytes or
addresses differ and names the globals the lowering rejects.

```bash
audit/fixtures/ground/check.sh            # fails when an output changes
audit/fixtures/ground/check.sh --update   # records them again
```

`check.sh` regenerates the C with the toolchain of `lean-toolchain`, the
adapted files and the diagnostics in a temporary directory and compares them
with the checked-in files; the Lean step needs `lake build LeanCodegen`. It runs
CompCert 3.18 from PATH (or from the script `COMPCERT_ENV` names);
the files were recorded with CompCert 3.17, and 3.18 gives the same diagnostics
and bytes. docs/TRUST.md ("The adapted parts of `lean.h`") states
the adaptation and what it does not establish.

## Object structures

`objects/` checks the Clight composites of the `lean.h` object structures that
the lowering names (`LeanCodegen/ToClight/Objects.lean`) against CompCert 3.18.
`layouts.c` includes `lean.h` and declares, for each of `lean_object`,
`lean_ctor_object`, `lean_array_object`, `lean_sarray_object`,
`lean_string_object`, `lean_closure_object`, `lean_ref_object`,
`lean_thunk_object`, `lean_task_imp` and `lean_task_object`, a pointer
`witness_T` and an array `layout_T` of its `sizeof`, `_Alignof` and the
`offsetof` of its members that are not bit fields. `normalize.py` reads
`clightgen`'s output for it, names each composite by the typedef name of its
witness (`clightgen` numbers the anonymous structures, `__888`, and names
`struct lean_task` `_lean_task`) and prints each composite definition on one
line, followed by the values of its `layout_T`; `clightgen.txt` is that
output. `Layouts.lean`, run with `lake env lean` at the repository root,
prints the same lines for `ToClight.Objects.composites` with the LP64
identifiers, with the size, alignment and member offsets that CompCert's
layout functions in Lean (`Concrete.buildCompositeEnvironment`,
`Concrete.fieldOffset`) give them. The two outputs are equal: the members,
member types and order of the composites are `clightgen`'s, and so are the
sizes (8, 8, 24, 24, 32, 24, 16, 24, 32, 24), the alignments and the offsets.
`LP64ClightContext.objectCompositeSizes` and
`LP64ClightContext.objectMemberOffsets` prove the Lean values in the kernel.

```bash
audit/fixtures/objects/check.sh            # fails when an output changes
audit/fixtures/objects/check.sh --update   # records clightgen.txt again
```

`check.sh` runs `clightgen` (from PATH, or from the script
`COMPCERT_ENV` names) with `-I compcert-include` and the toolchain's include
directory in a temporary directory and compares the output of `normalize.py`
and of `Layouts.lean` with `clightgen.txt`; the Lean step needs
`lake build LeanCodegen`.

## Mechanical check of the header models

`check_header_models.py` compares the Clight function of every `Computes` theorem about a `lean.h`
function, and the table bodies of three `lean.h` functions that have no such theorem, with
`clightgen`'s output for the definition of that function in the toolchain's `lean.h`: the header
rows (`@[header_row]`, `LeanCodegen/Tactic/Header/Row.lean`; 235 at the result below, among
them the signed bitwise rows, the four
shifts of `USize` and `ISize`, the five `lean_uintN_log2` (`UInt8.computes_log2`
to `USize.computes_log2`, instances of `UIntType.computes_log2`,
`LeanCodegen/Tactic/Header/Log2.lean`), the nine `lean_*_to_float32`
(`UInt8.computes_toFloat32` to `Int64.computes_toFloat32`,
`LeanCodegen/Tactic/Header/LeanFloat32.lean`) and `lean_isize_to_float` and
`lean_isize_to_float32` (`ISize.computes_toFloat`, `ISize.computes_toFloat32`, under
`System.Platform.numBits = 64`)), the 15 `double` theorems listed in `HeaderModels.lean`
(`unregistered`); each row's own theorem is rendered, so a change of the function of
`UIntType.computes_log2` changes the five rows' statements and fails the check; the check covers the five `lean_uintN_log2` bodies, and the table bodies of
`lean_uint8_to_nat`, `lean_uint16_to_nat` and `lean_uint32_to_nat` (`UIntHeaderClight.toNatFunction`
at `.i8`, `.i16` and `.i32`, of the body `UIntHeaderClight.toNat`,
`LeanCodegen/Runtime/Header/Inline/UInt.lean`; `tableOnly`), which have no header row since
their result is a `lean_object *`. `HeaderModels.lean` prints each function with
`RocqEncoding.renderFunction`: the function of a theorem with its identifier variables numbered
1, 2, … in binder order, a table body over the naming that numbers its C names
(`UIntHeaderClight.toNatNames`: `a`, the temporary of the call, `lean_usize_to_nat` and
`lean_object`) 1, 2, …, followed by these names. The script extracts each definition from
`lean.h`, writes them with `static inline` removed after `#include <stdint.h>` and
`#include <stddef.h>` into a slice in a temporary directory and runs
`clightgen -Icompcert-include` on it. It then applies `SimplLocals` to the Lean (Clight1)
function: a parameter or variable whose address is not taken becomes a temporary, `Evar p`
becoming `Etempvar p`, also in the arguments of a call, and an assignment `Sassign (Evar p) e`
to it becomes `Sset p` of `e` cast to its type (CompCert's `make_cast`), as for the parameter
`a` and the variable `res` of `lean_uintN_log2`. `clightgen` prints the loop
`Sloop (Ssequence (Sifthenelse e Sskip Sbreak) s) Sskip` as `Swhile e s`; the script reads
`Swhile` as that loop and `Sloop` as itself. It drops `Sskip` on either side of a sequence in both
functions, renames the parameters and temporaries of both by position, and compares the return
types, calling conventions, parameters, variables, temporaries and bodies. It exits with status 1
if a function differs or cannot be read. With `--self-test` it then applies each of the
twelve mutations of its `MUTATIONS` list (a type, an operation type, a cast target, a dropped cast,
a constant, two statements of a sequence exchanged, the `break` of a loop made a `skip`, the two
statements of a loop exchanged, a temporary added, retyped or reordered, the return
type) to the first equal Lean function it applies to, and exits with status 1 when the
comparison accepts a mutated function or a mutation applies to no function. The comparison does
not read the composite environment or the global definitions of either side.

With `--self-test` the script also runs the statement self-test. For each theorem
line, `HeaderModels.lean` prints a `mutant` line: the Clight function of the theorem's statement
with that function changed to `mutant` of it (a `return` after the body), taken from the statement
the same way. The script fails unless every theorem line has its mutant line, that line is the
theorem line's function followed by `return`, and the comparison rejects it. A line rendered from
anything but its theorem's statement has no such mutant and fails.

The table bodies call a function and return a pointer to a structure, so for them the script has
two more steps:

* the slice also declares, before the definitions, what they name: the structure of `lean.h`'s
  `lean_object`, tagged `lean_object` (`typedef struct lean_object {` for `lean.h`'s anonymous
  `typedef struct {`, which `clightgen` would name with a fresh `__N`; a Clight structure type is
  its tag and its attribute, so the tag changes only that name), the type `lean_obj_res`, and
  `lean_usize_to_nat` by the head of its `lean.h` definition without its body (the call is `Scall`
  of `Evar _lean_usize_to_nat` at the type of the head; the body would also need `lean_box` and
  `lean_big_usize_to_nat`);
* the identifiers of a table body that are neither parameters nor temporaries (the called
  function and the structure tag) are named as `clightgen` names them, `_` followed by their C
  name, so they are compared by name.

```bash
source "$COMPCERT_ENV"   # optional: a script that puts CompCert 3.18 clightgen on PATH
lake build LeanCodegen.Tactic.Header.Table LeanCodegen.Tactic.Header.Float \
  LeanCodegen.Tactic.Header.Log2 LeanCodegen.Runtime.Header.Inline.UIntDefinitions
python3 audit/fixtures/check_header_models.py --self-test
```

Result (Lean 4.35.0 `lean.h`, CompCert 3.18): `274 of 274 Clight bodies equal to clightgen's
output for lean.h`, `self-test: 12 of 12 mutations rejected`, `statement self-test: 250 of 250
theorems with their function changed rejected`, exit status 0. The script reports a difference
when the Lean function differs: for example, given the `uint16_t` body for `lean_uint8_to_nat`, a
`signed long` argument cast in `lean_uint32_to_nat`, or a call of `lean_unsigned_to_nat` in
`lean_uint16_to_nat`, it reports the three differences and exits with status 1. With the function
of `UIntType.computes_log2` changed to `mutant` of it, the five log2 lines differ and it exits
with status 1. Output without mutant lines (NO CASE), or with log2 lines rendered directly from
`UIntHeaderClight.log2` (CANNOT), also exits with status 1.

Not compared: the `Sskip` wrappers of the models (both printers drop them); the
pre-`SimplLocals` placement of the parameters in memory, which the script maps to
`SimplLocals`'s temporaries; the body of `lean_usize_to_nat`, which the slice only declares; and
the 67 `static inline` functions of `lean.h` with the prefixes `lean_uint8_`, …, `lean_usize_`,
`lean_bool_to_`, `lean_float_` and `lean_float32_` that have no `Computes` theorem and no compared
table body, which the script lists (among them `lean_usize_to_nat`, `lean_uint64_to_nat` and the
two `size_t` shifts). The script's extraction of the definitions and of the declarations of the
slice, its readers of the two outputs, its `SimplLocals` step and its naming of the called
function and the structure tag are trusted.
