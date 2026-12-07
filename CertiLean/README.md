# CertiLean

CertiLean connects the Clight programs that LeanCodegen checks to CompCert4Lean, a Lean port of CompCert
3.17, and states what the x86-64 assembly that CompCert produces from them computes.

## The theorem

`CertiLean.computes` (CertiLean/Computes.lean) is stated at the Lean definition, for every pipeline input
`input`, every Lean function `f` whose result is an integer row of at most 32 bits, every argument `a`,
every list `extra` of fresh definitions and every checked program of the entry program that calls the
function of `input` on the scalars `enc a`. Suppose the call of the function on `enc a` returns the scalar
of `f a` for every `a` (`Returns`, the statement of `f.codegen.returnsValue` that LeanCodegen's
`certify_codegen` proves from the level-3 total), the Boolean check `Computes.check` passes (the function
is defined, the entry name is new, the parameter types are those of the arguments, the return type is an
integer type), `extra` is fresh (`Declarations.freshCheck`), the program passes the initial-state check
(`initialCheck`), its Clight translates to the CompCert4Lean Clight program `q` (`Translate.program`), and
CompCert compiles `q` to the assembly program `tp` (`transf_clight_program`, at every configuration and
oracle). Then, at every external-call model, the behaviours of `tp` are exactly
`Terminates E0 (Translate.int32 (word (f a)))`. At a `UInt32` result (and a `Char` result, as its `UInt32`
value) this is `CertiLean.computes_uint32`: the behaviours of `tp` are exactly
`Terminates E0 (Translate.int32 (f a))`, the Lean definition applied. At a `UInt8`, `UInt16`, `Bool` or
enumeration result `word` is the zero extension to 32 bits (`Bool` and enumerations through their byte;
this holds only at the enumerations that Lean represents by a byte: `impureTypeForEnum` in Lean's
`ToImpureType.lean` represents an enumeration with one constructor as a tagged scalar, with 2 to 255 as a
`uint8`, up to `2 ^ 16 - 1` as a `uint16` and up to `2 ^ 32 - 1` as a `uint32`).
No run of the LCNF gives the value: it comes from the proof of `returns`. The compile equation stays a
premise for each program, as in CompCert's own theorem; the initial-state check does not depend on the
arguments of the entry (`initialCheck_callEntry`), so one kernel check of it covers every argument.
At a `UInt64` or `USize` result, whose Clight return type is `long`, `CertiLean.computes_uint64` and
`CertiLean.computes_usize` conclude `Terminates E0 (Translate.int32 (f a).toUInt32)`: the entry returns an
`int`, so the assembly returns the low 32 bits of the Lean definition. All four are corollaries of
`CertiLean.computesAt`, whose return-type test (`Computes.isInt`, `Computes.isLong`) is part of its Boolean
check, and that is `CertiLean.behaves_of_returns`, which takes one `Returns` of the call.

`CertiLean.computesEvery` (CertiLean/Every.lean) is `computesAt` at every argument, from the checks at one
argument. It is stated for every pipeline input `input`, every Lean function `f` with an integer result row
and its return-type test, every list `extra` of fresh definitions and every argument `a₀`. Suppose the call
of the function of `input` on `enc a` returns the scalar of `f a` for every `a` (`Returns`), the Clight
types of `enc a` are those of `enc a₀` for every `a` (`rfl` at every encoding by fixed scalar rows), and at
`a₀` the Boolean check `Computes.checkAt` passes, `extra` is fresh, and a checked program of the entry
program at `enc a₀` passes the initial-state check and translates. Then, at every argument `a`, the entry
program at `enc a` translates to some `q`, and every assembly program `tp` that CompCert compiles from `q`
(at every configuration and oracle) has, at every external-call model, exactly the behaviours
`Terminates E0 (Translate.int32 (word (f a)))`. The kernel checks run once, at `a₀`; the compile equation
stays a premise for each argument, as in CompCert's own theorem. The Boolean check sees the arguments only
through their Clight types (`Computes.checkAt_congr`), the translation succeeds at every program input with
the same composite types, which the entry programs at all arguments share (`Computes.translates`), and the
initial-state check does not depend on the arguments (`initialCheck_callEntry`).

`CertiLean.headline` (CertiLean/Headline.lean) is the form at the entry check, which certifies the word by
running the LCNF on the arguments: it covers every entry whose check passes
(`EntryCheck.check … = true`), every list `extra` of definitions with distinct names that the program of
the entry does not define and that are not the entry (`Declarations.freshCheck … = true`), and every
checked program of its entry program with `extra` appended (`Declarations.extend`). Suppose the program
passes the initial-state check, translates to `q` and compiles to `tp`. Then, at every external-call
model, the behaviours of `tp` are exactly `Terminates E0 (Translate.int32 w)`: `tp` terminates with the
empty trace and the result `w` that the check certified. At `extra := []` the entry program is that of
the check.

`CertiLean.headlineCalls` is the same theorem for the entries whose function calls internal functions of
the lowered file (`EntryCheck.Calls.check … = true`, with a fuel), for every such entry. Both are
corollaries of `CertiLean.behaves_of_runs`, for every checked program: if every initial state runs to a
final state with the result `w`, the program passes the initial-state check, translates to `q` and
compiles to `tp`, then the only behaviour of `tp` is `Terminates E0 (Translate.int32 w)`.

The step from Clight to assembly is CompCert4Lean's proof (`ClightAsm.transf_clight_program_correct`,
from `SimplLocalsproof` to `Asmgenproof`), with Asm determinacy. The compile equation
`transf_clight_program … q = OK tp` is a premise, as in CompCert's own correctness theorem.

`extra` is there because LeanCodegen's Clight calls the initializers of the imported modules (for
example `initialize_Init`) without declaring them, and CompCert4Lean's `Unusedglob` rejects a program that
references an undefined global. `Declarations.initializers` gives, for every recording, the external
declarations that Lean's C emitter writes for them (one `uint8_t` argument, the result `lean_object *`),
lowered as LeanCodegen lowers its runtime headers.

All the premises of `computes`, `computes_uint32`, `computes_uint64` or `computes_usize` hold together at
twenty-five examples (twenty-five examples, not a family), each by one call of the command `computes_witness`
(`Entry`) at a certified function. The statement of each is fixed by the call: the command computes the
result scalar and the word from the call and its type alone, by one table (LeanCodegen's
`LeanScalar.ofType?` and `LeanScalar.encode`), and takes the first of `f.codegen.returnsValue` and
`f.codegen.returns` whose result at the arguments is that scalar, independently of the route that
certified the function; at a call without arguments the argument is `a := ()`. Nine are functions of LeanCodegen's examples that `certify_codegen`
certifies: with a `UInt32` result, `Examples.answer 3` and `Examples.identity 7` (`Witness.Computes`),
`choose true 3 4`, `colorCode .green` and `pick .blue 1 2 3` (`Witness.ComputesCases`),
`classify .red .green 5 7` and `mixed .red false` (`Witness.ComputesNested`); with a `USize` and a `UInt64`
result, `second 5 (USize.ofNat32 9 _)` and `mask 1 2` (`Witness.ComputesWide`). Seven are defined and
certified by `certify_codegen` in the witness modules: with a `UInt8`, `UInt16`, `Bool`, enumeration and
`Char` result, `pickByte true 7 9`, `lastShort 1 300`, `isWarm .red`, `nextShade .blue` and
`pickChar false 'a' 'b'` (`Witness.ComputesRows`); on the call route, from `f.codegen.returns`, `addPair 2 3`
and `addLong 2000000000`, whose `UInt64` value `5000000000` is at least `2 ^ 32` (`Witness.ComputesCalls`).
Nine are functions of Lean's core and standard library, certified by `certify_imported` (`Certify`):
`Bool.xor true false` and `Ordering.isEq .eq` (`Witness.CoreBool`), `Char.isUpper 'A'`, `Char.toUpper 'a'`,
`Char.isAlpha 'z'` and the constant `Char.instInhabited` of `Inhabited Char`, without arguments
(`Witness.CoreChar`), `Std.DHashMap.Internal.scrambleHash 5` and
`UInt8.toAsciiLower 65` (`Witness.CoreWord`) and `Lean.Char.utf16Size 'a'` (`Witness.CoreUtf16`).
Each `computes` theorem there states `Terminates E0 (Translate.int32 w)` with `w` the Lean definition
applied, unreduced, through the cast of its row: `f a` at `UInt32`, `(f a).val` at `Char`,
`(f a).toUInt32` at `UInt8`, `UInt16`, `UInt64` and `USize`, `(f a).toUInt8.toUInt32` at `Bool` and
`(f a).ctorIdx.toUInt8.toUInt32` at byte-represented enumerations, and that of the field at a structure
with one such field (`default.val` at `Char.instInhabited`). In each of the twenty-five namespaces the
command also adds `every`, `computesEvery` at the same return theorem, row and checks: for every argument
`x₁ … xₖ`, the entry program at the scalar arguments of the return theorem at them translates to some `q`,
and every assembly program compiled from `q` has, at every external-call model, exactly the behaviours
`Terminates E0 (Translate.int32 w)` with `w` the same cast of the Lean definition applied at `x₁ … xₖ`. No
kernel check runs again; the compile equation stays a premise at each argument.

A declared corpus measures how far these commands reach on functions we did not write. It is generated by
`scripts/corpus.py` from a declared list, and every rejection is kept (`scripts/corpus.md`); each
instance is at one argument tuple chosen by type, with `every` at every argument. `scripts/corpus.tsv`
declares the 72 functions of Lean's `Init` and `Std` with scalar arguments and a scalar result that
LeanCodegen certifies at level 3, all 61 constants with a scalar value that it certifies at level 3
(`Std.Format.defUnicode`, `System.FilePath.extSeparator`, `Lean.idBeginEscape`, `Lean.idEndEscape`, the
`System.Uri.UriEscape` letters and digits, 28 `Inhabited` instances, `Char.instInhabited` among them,
and 23 of their `.default` definitions), and three boundary cases: `computes` holds at all 72 functions
(65 instances in `Witness.Corpus`, two of them at `private` functions of `Std.Time`, 7 earlier ones)
and at all 61 constants (60 instances in `Witness.Corpus.ConstInit`, `ConstUri`, `ConstMeta`,
`ConstPrelude`, `ConstIO`, `ConstHttp` and `ConstTime1` to `ConstTime4`, `Char.instInhabited` in
`Witness.CoreChar`). `certify_imported` rejects one boundary case (`hash64`, which calls the opaque
extern `mixHash`) and `computes_witness` the other two (an `Option Char` result and a boxed
`Option UInt32` argument). The corpus does not cover all of `Init` or `Std`: not functions with object
arguments or results, nor constants with object values. These counts are at Lean 4.35, the toolchain of
the package, where the list declares 72 functions and 61 constants. Lean 4.36 has no
`ByteArray.utf8DecodeChar?.isInvalidContinuationByte`: the list marks it absent at 4.36 (its column
`absent`), its module `Witness.Corpus.Decode4` is left out there (`scripts/corpus.py excluded 4.36`
prints the modules to leave out; a row absent at 4.35, the toolchain of the package, is refused),
and at Lean 4.36 the list declares 71 functions and the same 61 constants and, with the same
phases, `computes` holds there at all 71 functions and all 61 constants (`scripts/corpus.md`
gives the counts per version). The generator records the outcomes of its commands at both versions
(`scripts/corpus.py --lean 4.36`) and compares them: where only the count of the `#assert_axioms`
report of `certify_imported` differs, the module drops the infos of that command and fails on any
error or warning; any other difference is refused.
The names of the generated modules follow the groups and limits of the declared list (the group
`Decode` gives `Witness.Corpus.Decode1` to `Decode7`) and may change when the list changes; they are
not an import interface: import the modules that `scripts/corpus.py` prints for the current list.

All the premises of `headline` or `headlineCalls` hold together at fifteen examples (fifteen examples,
not a family), each with its imported initializers declared. Six are entries of LeanCodegen's own examples and tests: `Examples.answer`
(`answer 3 = 42`, `Witness`), `Examples.identity` (`Witness.Identity`), `Examples.classify`
(`Witness.Classify`, a `switch` on constructor tags) and `ToneOf.tone` (`Witness.Tone`) for `headline`,
and `Examples.addOne` (`Witness.AddOne`, an entry with calls) and `LeanCodegenTest.Codegen.Calls.usePick`
(`Witness.UsePick`, two calls of a function of the same C file) for `headlineCalls`. Nine are functions of
Lean's core and standard library, for `headline`: `System.FilePath.extSeparator` (`Witness.ExtSeparator`),
the six `System.Uri.UriEscape` constants `letterA`, `lettera`, `letterF`, `letterf`, `nine`, `zero`
(`Witness.UpperA`, `LowerA`, `UpperF`, `LowerF`, `Nine`, `Zero`) and `Std.Time.TimeZone.convertUt` and
`convertWall` (`Witness.ConvertUt`, `ConvertWall`, a `switch`). The command `entry_witness` (`Entry`)
generates every premise from the certificate data, and the kernel checks the entry check, the agreement
of the certificate with the recording, the freshness of `extra`, the initial-state check, the translation
and the compile equation; each `behaves` is the headline there, for example `Witness.behaves`: the
assembly of `answer` terminates with the result `42`. The recordings come from Lean's compiler:
`record_codegen` for declarations of LeanCodegen's own modules, and `recordImported` (`Record`; run by
`record_imported`, and by `certify_imported` in `Witness.Corpus` for the nine functions of Lean's core and
standard library) for the others, which elaborates their module again from its source and refuses unless the
recording passes the bridge check against Lean's C emitter there, the kernel declarations and compiled code
(IR) of the recorded declarations are those of the imported build, and so are the environment answers that
the emitter reads for them, except the two about the main module (`usesModuleFrom` of `Lean`, the type of
`main`). `certify_imported f` (`Certify`) certifies a function `f` of an imported module from that recording
as `certify_codegen` certifies a local one. A smaller compile equation, for `int main(void) { return 42; }`
with the external declarations of CompCert's runtime helpers, is `Compiled.compile`. That the premises hold
at every checked entry is not proved; at every argument of a function with a `computes` instance, `every`
proves all of them but the compile equation, and at `answer` the initial-state check holds at every argument
(`Computes.answer.initial_at`).

The Clight part is `CertiLean.Hypotheses`, proved for every checked program
(`Lockstep.hypotheses`), and `headline` takes it from that proof.

`#print axioms CertiLean.computes` and `#print axioms CertiLean.headline`: `propext`, `Classical.choice`,
`Quot.sound`.

## H1 discharged

H1 is discharged; the checks, the program identity, the translation and the successful compilation
remain premises of `headline`. The floating-point agreement that the proof of H1 uses is proved:
`CertiLean.IEEE.Round` proves the 6 equalities between our conversions to floating point and
CompCert4Lean's (double to single, single to double, `int` to double and to single, and `long` to double
and to single), at every bit pattern, word and signedness. The other 19 floating-point equalities (the
truth values, addition, subtraction, multiplication, division, negation, the absolute value, the six
comparisons and the conversions to integers, at both widths) are theorems of IEEE, IEEE.Compare and
IEEE.ToInt.

`Hypotheses` (CertiLean/Hypotheses.lean), the Clight part of `headline`, is a structure with one field:

- H1 `ClightAgrees`: if our Clight program translates to the CompCert4Lean Clight program `q`, has an
  initial state, and every initial state of our Clight semantics runs to the result `w` (with no external
  calls), then `q` terminates with the empty trace and the result `Translate.int32 w`, at every
  external-call model.
  - Proved for every checked program: `Lockstep.clightAgrees` (CertiLean/Lockstep.lean).
    An earlier worked instance for one program, `int main(void) { return 42; }`: `answer_clightAgrees`
    (CertiLean/Answer.lean).
  - The proof, in order:
    1. the operators: done in Cast (casts, truth values, all unary and binary operators, pointer cases
       included), carrying successful evaluations of ours to CompCert4Lean's, given `Valid` and a
       composite environment whose `sizeof` is ours;
    2. the floating-point operations: done in IEEE, IEEE.Compare and IEEE.ToInt (19 equalities, for
       every bit pattern) and IEEE.Round (the 6 conversions to floating point, for every bit pattern and
       word);
    3. the composite environment: done in Composites (for every checked program, the translated
       composite environment agrees with ours: `sizeof`, alignments, ranks and field offsets);
    4. the memory relation: done in Memory and Memory.Store for valid pointers, loads, stores,
       allocation and freeing (forward: when ours succeeds, CompCert4Lean's succeeds with agreeing
       memories); `malloc` and `free` as external calls are not proved (H1 has no external calls);
    5. the global environment and the initial memory: done in Globals (for every checked program, the
       global environments agree, our initial memory gives CompCert4Lean's with agreeing memories, and
       every initial state of ours gives an initial state of CompCert4Lean's);
    6. expressions: done in Expr (`eval_expr`, `eval_lvalue`, forward, given the environment relation
       `Expr.Agrees`);
    7. statements: done in Assign, Assign.Entry, Step, Step.Call and Step.Frame (the state relation
       `Match`; from matching states every step of ours at the runtime `closed` is one `Clight.step1`
       with the empty trace to matching states: plain steps, assignments, calls, function entry and the
       three returns; builtins and external functions have no step at `closed`);
    8. the simulation: Simulation reduces H1 to a lockstep simulation (`Simulation.clightAgrees`), and
       Lockstep proves one for every checked program and translation (`Lockstep.lockstep`).

## Modules

| Module | Content |
|---|---|
| Translate | `Translate.program`: our V318 Clight programs to CompCert4Lean Clight programs |
| Initial | `initialCheck` and `initialCheck_sound`: a checked program has an initial state |
| Determinate | Asm determinacy at every configuration and external-call model |
| ClightAsm | `transf_clight_program_correct` and `asm_behaves_iff` |
| Classify | the classifiers of `Cop` (`classify_cast`, ..., `classify_switch`) and `typeconv` commute with the translation of types, for every type |
| Words | `word`: our `w`-bit words to CompCert4Lean's, for every width; it commutes with every integer operation of Clight, and the guards of division, remainder and the shifts agree |
| Values | `val`: our Clight values to CompCert4Lean's; the integer conversions of casts are CompCert4Lean's, for every word; `Translate.ident` and `val` are injective; `comparison`: our six comparisons as CompCert4Lean's |
| IEEE | the bit fields of Lean's float model at every format (`fields`, `isNaN_unpack`, `pack_unpack`); for every bit pattern (every pair for the binary operations), NaNs included, our negation and absolute value and our addition, subtraction, multiplication and division at both widths are CompCert4Lean's (`floatNeg`, `singleNeg`, `floatAbs`, `floatAdd`, ..., `singleDiv`), through `binary64` and `binary32` for every operation of Lean's model |
| IEEE.Decode | for every bit pattern, Flocq's decoding (`decode64`, `decode32`) and Lean's `unpack` give the same specification float (`sf_decode64`, `sf_decode32`) |
| IEEE.Compare | for every pair of patterns, CompCert4Lean's comparison of floats is Lean's (`compare64`, `compare32`); so our six comparisons and our truth values are CompCert4Lean's at both widths (`floatCompare`, `singleCompare`, `floatTruth`, `singleTruth`) |
| IEEE.ToInt | for every bit pattern and signedness, our conversions of doubles and singles to `int` and `long` are CompCert4Lean's, both undefined at NaNs, infinities and out of range (`floatToInt`, `singleToInt`, `floatToLong`, `singleToLong`) |
| IEEE.Widen | two unpacked floats with the same specification float are equal off the NaN (`toSF_inj`); Lean's rounding to binary64 of `±m · 2 ^ e` is exact for `0 < m < 2 ^ 53` and `-1074 ≤ e + log₂ m - 52` (`round_exact`), and every finite single meets these bounds (`finite32`) |
| IEEE.Round | Flocq's rounding to nearest, ties to even (`binary_round`, `binary_normalize`) is Lean's `UnpackedFloat.round` and `normalize`, by a discrete argument on mantissas, exponents and the round and sticky bits (`round_sf`, `normalize_sf`); for every codec of a format (`Codec`; CompCert4Lean's `codec64`, `codec32`), the encoding of `binary_normalize` and of `BofZ` is Lean's packing (`encode_normalize`, `encode_ofInt`); so, for every word and bit pattern, our conversions of `int` and `long` to doubles and singles, of doubles to singles and of singles to doubles (NaN payloads included) are CompCert4Lean's (`intToFloat`, `intToSingle`, `longToFloat`, `longToSingle`, `toSingle`, `ofSingle`) |
| Cast | our casts and usual arithmetic conversions are CompCert4Lean's (`sem_cast_val`, `sem_binarith_val`), and all sixteen binary operators agree on successful evaluations (`sem_binary_val`: if ours gives `r`, CompCert4Lean's gives `val r`), for every value and pair of types, pointer cases of `+`, `-` and the comparisons included, given the pointer validity of ours (`Valid`) and a composite environment whose `sizeof` is ours; so do the unary operators, the truth values, `<<` and `>>` |
| Composites | for every checked program, the composite environment of its translation agrees with ours (`Composites.agree`): `sizeof`, `alignof`, `rank_type`, field offsets and access modes, for every type |
| Memory | `Memory.Agrees`: CompCert4Lean's memory is ours, cell for cell, with the same permissions and next block (the empty memories agree); for every agreeing pair, pointer validity and permissions are ours (`valid` gives the `Valid` premise of Cast), and a load of ours that succeeds succeeds in CompCert4Lean with the translated value; a range permission of ours is the permission at every offset (`rangePermission_iff`) |
| Memory.Store | for every agreeing pair, a store, `storebytes`, allocation, `free` or `drop_perm` of ours that succeeds succeeds in CompCert4Lean, and the results agree |
| Expr | for every checked program and expression, given `Expr.Agrees` (composites, locals, temporaries, symbols, memory; satisfiable): an evaluation of ours to a value or location gives CompCert4Lean's `eval_expr` or `eval_lvalue` of the translation to the translated value or location |
| Assign | for every agreeing pair of composite environments and memories, an assignment of ours that succeeds (by value, by copy or to a bitfield) is CompCert4Lean's `assign_loc`, to agreeing memories |
| Assign.Entry | for every checked program and runtime and agreeing memories: our function entry (`FunctionEntry1` at `allocator`) is CompCert4Lean's `function_entry1` of the translated function (`alloc_variables`, `bind_parameters`, `create_undef_temps`), to agreeing environments and memories; freeing our locals gives `Mem.free_list` of `blocks_of_env` (`free_locals`), since a list of frees depends only on its multiset of ranges (`freeList_perm`) |
| Globals | for every checked program and translation: the global environments agree (`globalenv`), and so do `find_symbol`, `find_funct` and `type_of_fundef`; our initial memory gives CompCert4Lean's, agreeing (`init_mem`), and every initial state of ours gives one of CompCert4Lean's (`initial_state`) |
| Step | the continuation and state relations `Cont` and `Match`; for every checked program, runtime and global environment, every step of ours out of a `Plain` state is matched by one `Clight.step1` with the empty trace (`step`) |
| Step.Call | from matching states: an assignment of ours is one `step_assign` (`assign`), a call one `step_call` at `Clight.globalenv q` (`call`), the arguments by `eval_exprlist`; no builtin or external step at `closed` (`external`) |
| Step.Frame | from matching states: entering an internal function (`internalFunction`) and the returns (`returnNone`, `returnSome`, `skipCall`) are one `Clight.step1` each |
| Simulation | `Lockstep`: a lockstep simulation of ours by `Clight.semantics1`; it gives H1 (`clightAgrees`) |
| Lockstep | for every checked program `p` and translation: final and initial states agree (`final`, `initial`), `Step.Match` is a lockstep simulation (`lockstep`), and so H1 holds (`clightAgrees`) and `Hypotheses p` (`hypotheses`) |
| Hypotheses | `ClightAgrees` (H1) and the structure `Hypotheses`, the Clight part of `headline` |
| Answer | two premises of `headline` and H1 witnessed at `int main(void) { return 42; }`; not a complete instance |
| Declarations | for every program: `extend` appends definitions, `freshCheck` decides that their names are new, `initializers` declares the imported module initializers of a recording; appending fresh definitions is an identity step relocation (`relocation`), and an entry whose check passes runs in the extended program (`runs_of_returns`, from the return of its function; `runs` and `runsCalls` at the two entry checks, `EntryCheck.check_sound` and `EntryCheck.Calls.check_sound` at `extra := []`) |
| Computes | for every pipeline input: `behaves_of_returns` (an entry whose call returns `result` compiles to assembly that returns its word), `computesAt` (the assembly returns the word of the Lean definition applied, from `f.codegen.returnsValue`), its rows `computes` (results of at most 32 bits: `UInt8`, `UInt16`, `UInt32`, `Bool`, enumerations), `computes_uint32` (`UInt32`, `Char`), `computes_uint64` and `computes_usize`, the Boolean checks `Computes.checkAt` and `Computes.check` with their soundness `Computes.of_checkAt` and `Computes.of_check`, the word facts at every `int` and `long` return type (`Computes.wordCheck_of_isInt`, `Computes.wordCheck_of_isLong`); for every program input, the initial-state check of an entry program does not depend on the arguments of its call (`initialCheck_entry`, `initialCheck_callEntry`) |
| Every | for every pipeline input, Lean function with an integer result row and argument: `computesEvery`, `computesAt` at every argument from the checks at one argument (`Computes.checkAt_congr`, `Computes.translates`); the compile equation remains a premise at each argument |
| Headline | `behaves_of_runs` (a checked program that runs to `w` compiles to assembly that returns `w`), and its corollaries `headline` and `headlineCalls` at the two entry checks: H1 discharged (from `Lockstep.hypotheses`); the checks, the program identity, the translation and the successful compilation remain premises |
| Eval | tools for any concrete program: `Lean.ToExpr` for CompCert4Lean's Clight, LTL and x86 programs; `def_eval n : T := e`, which adds the definition `n` of the closed term of the value of `e`, computed by compiled code, with no equation; `#kernel_variant f`, which adds a copy `f.kernel` of `f` whose well-founded recursions the kernel unfolds (through `Kernel.gen`, the padding of the patch's `accGen` for Lean's `WellFounded`) and the theorem `f.kernel_eq : f = f.kernel` |
| Oracles | for every program and configuration: the RTL program before register allocation (`rtl`), tables of the answers of the allocation and enumeration oracles (`allocations`, `orders`) and the oracles that look them up (`allocation`, `enumeration`); the kernel variants of `tunnel_program` and `transf_clight_program` |
| Compiled | one example, not a complete instance: for `int main(void) { return 42; }` with the 19 runtime helpers of CompCert's C frontend, `Translate.program` gives `q` (`translate`), and CompCert4Lean compiles `q` to `tp` (`compile`, checked by the kernel), with the oracles of `Oracles` |
| Names | for any command: `resolveConst`, the constant that an identifier names (the global constant of ordinary resolution, with its errors, an ambiguity among them; only when ordinary resolution has no candidate, the `private` declaration of the one imported module that declares the name, `privateConst?`, with an error naming the modules when several do), which `certify_imported` and `computes_witness` certify; `privateConst?` is also the lookup of `private%`; `freeze ns es`, `given% i` and `given% i at x₁ … xₖ`: terms elaborated where a command is written, recorded for the commands it adds in the namespace `ns` and used there as elaborated (with their implicit and instance arguments), or with the head applied at new explicit arguments; `computes_witness` freezes its call, entry, temporary and the explicit arguments of the call this way before it opens its namespace, and `entry_witness` the terms it is given, so that no binder, declaration, scoped instance or notation of that namespace changes them |
| Entry | for every entry certificate: the pipeline input computed by computable definitions (`target`), its Clight and assembly programs (`clight`, `assembly`); the command `entry_witness`, which adds every premise of `headline` (or, with `type`, `check` and `headline` given, of `headlineCalls`) at one certificate, each checked by the kernel, and the headline there; the command `computes_witness`, which adds every premise of the row of the result of a certified function (`computes`, `computes_uint32`, `computes_uint64` or `computes_usize`, read from the result scalar; `(row := r)` checks it) at one argument, from `f.codegen.input` and the first of `f.codegen.returnsValue` and `f.codegen.returns` whose result at the arguments is the result scalar of the call (independently of the route), and `computes` there, its statement fixed by the call and its type (`word%`, LeanCodegen's `LeanScalar`), and `every`, `computesEvery` at the same theorems at every argument; CompCert4Lean's switch oracle equals a variant that the kernel evaluates (`normalizeSwitch_eq`, `selection_eq`, for every table) |
| Witness | one example, a complete instance: every premise of `headline` at the checked entry of `Examples.answer` with its imported initializers declared (`checked`, `fresh`, `entryProgram`, `initial`, `translated`, `compiled`, all checked by the kernel), and `behaves`, `headline` there, by `entry_witness` |
| Record | the command `record_imported f …`, which adds `f.codegen.record`, the recording that `record_codegen f …` adds at the end of the module of `f`, an imported module, by elaborating that module again from its source; it refuses unless `bridgeCheck` passes there (Lean's compiler, the preparation, the environment answers and Lean's C emitter compute the recording) and the kernel declarations, the IR (`codeDifference?`) and the emitter's environment answers (`answerDifferences`) of the recorded declarations are those of the imported build; not checked: the impure LCNF beyond its IR, the Lake `leanOptions` of the imported package and the two answers about the main module; the kernel checks every statement about the recording |
| Certify | the command `certify_imported f`, which adds the declarations under `f.codegen` that `certify_codegen f` adds (`input`, `refines` or on the call route `computes`, `returns`, `total`, `returnsValue`, ..., whichever the route of `f` adds), for a function `f` of an imported module, from the recording of `record_imported`; tests at eight functions of Lean's `Init` and `Std` (`Char.isUpper`, `Char.toUpper`, `Char.isAlpha`, `Bool.xor`, `Bool.and'`, `Ordering.isEq`, `UInt8.toAsciiLower`, `Std.DHashMap.Internal.scrambleHash`), each for all its arguments |
| Witness.Identity, Witness.Classify, Witness.Tone, Witness.AddOne, Witness.UsePick | one example each, complete instances by `entry_witness`: `Examples.identity`, `Examples.classify` and `ToneOf.tone` for `headline`, `Examples.addOne` and the test `Calls.usePick` (`usePick true 5 = 5`) for `headlineCalls` |
| Witness.Computes, Witness.ComputesCases, Witness.ComputesNested, Witness.ComputesWide | one example each, complete instances of `computes_uint32`, `computes_usize` and `computes_uint64` by `computes_witness`: `Examples.answer 3`, `identity 7`, `choose true 3 4`, `colorCode .green`, `pick .blue 1 2 3`, `classify .red .green 5 7`, `mixed .red false`, `second 5 (USize.ofNat32 9 _)`, `mask 1 2`, and `every` at each, at every argument; `Computes.answer.initial_at`: the initial-state check of the entry of `answer` at every argument |
| Witness.ComputesRows, Witness.ComputesCalls | one example each, complete instances by `computes_witness` at functions certified there by `certify_codegen`: of `computes` at a `UInt8`, `UInt16`, `Bool` and enumeration result and of `computes_uint32` at a `Char` result (`pickByte true 7 9`, `lastShort 1 300`, `isWarm .red`, `nextShade .blue`, `pickChar false 'a' 'b'`); on the call route, `addPair 2 3` (`computes_uint32`) and `addLong 2000000000` (`computes_uint64`, the low 32 bits of `5000000000`), and `every` at each, at every argument; three negative tests of `computes_witness` (a return theorem whose result is not the scalar of the call, a result type outside its table, an argument list whose Clight types depend on the argument) |
| Witness.ComputesSeeds | one example each, tests of `computes_witness` at arguments of the call that are globals named like the binders of `every`: `Examples.identity x` at a global `x` and `Examples.mask x₁ 7` at a global `x₁`; `computes` is at the global and `every` at every argument (`#guard_msgs` on both statements) |
| Witness.ComputesScoped | one example, a test of `computes_witness` in a namespace that exists before the command with a scoped instance of high priority reading `7 : UInt32` as `9`: at the call `Examples.identity (7 : UInt32)` written outside it, `arguments` and `computes` are at the standard `7` |
| Witness.Ambiguous | one test of `resolveConst`: an identifier that `open A B` makes ambiguous between two public declarations and that is also the name of the private declaration of one imported module; `certify_imported` reports the ambiguity and certifies nothing |
| Witness.EntryScoped | one example, a test of `entry_witness` in a namespace that exists before the command with a scoped instance of high priority reading `3 : UInt32` as `5`: at the checked entry of `Examples.identity` with the arguments, result and word written outside it, `checked` and `behaves` are at the standard `3` |
| Witness.EntryChecks | two examples, tests of `entry_witness` at checks given as terms that are not identifiers: at the checked entry of `Examples.identity` with the argument `3 : UInt32`, the check `EntryCheck.check` in parentheses (`EntryParen`) and a function that applies it (`EntryLambda`); `checked` is at that check and `behaves` at the word `3` |
| Witness.SameNamespace | one test of `freeze`: a second `computes_witness` with the name of an earlier one in the same file is refused with one error, and the first is unchanged |
| Witness.CoreBool, .CoreChar, .CoreWord, .CoreUtf16 | one example each, complete instances by `certify_imported` and `computes_witness` at functions of Lean's core and standard library: `Bool.xor true false`, `Ordering.isEq .eq`, `Char.isUpper 'A'`, `Char.toUpper 'a'`, `Char.isAlpha 'z'`, `Char.instInhabited` (no arguments), `Std.DHashMap.Internal.scrambleHash 5`, `UInt8.toAsciiLower 65`, `Lean.Char.utf16Size 'a'` (where `certify_imported Lean.Char.utf16Size` runs), and `every` at each, at every argument |
| Witness.ExtSeparator, .UpperA, .LowerA, .UpperF, .LowerF, .Nine, .Zero, .ConvertUt, .ConvertWall | one example each, complete instances by `entry_witness` at functions of Lean's core and standard library: `System.FilePath.extSeparator` (`46`), `System.Uri.UriEscape.letterA`, `lettera`, `letterF`, `letterf`, `nine`, `zero` (`65`, `97`, `70`, `102`, `57`, `48`), `Std.Time.TimeZone.convertUt` and `convertWall` at the tag `1` (`0`, `1`); their recordings from `certify_imported` in `Witness.Corpus.ConstInit`, `Witness.Corpus.ConstUri` and `Witness.Corpus.Time` (generated modules of the current corpus list, whose names may change with it) |
| Witness.Corpus.Bool, ..., .Time, .ConstInit, .ConstUri, .ConstMeta, .ConstPrelude, .ConstIO, .ConstHttp, .ConstTime1, ..., .ConstTime4 | generated by `scripts/corpus.py` (not edited by hand): complete instances by `certify_imported` and `computes_witness`, one argument tuple each and `every` at every argument, at 65 functions and 60 constants of Lean's `Init` and `Std` (`scripts/corpus.md`), with a test of the exact message of each rejection by `certify_imported` or `computes_witness`; at Lean 4.36 without `Witness.Corpus.Decode4` (`isInvalidContinuationByte`, not in Lean 4.36); the module names follow the groups and limits of `scripts/corpus.tsv` and may change with it (not an import interface) |
| Witness.Corpus.Random, .RandomSeed9, ..., .RandomSeed16 | generated by `scripts/corpus.py` from `scripts/random.tsv` (not edited by hand): complete instances by `certify_imported` and `computes_witness`, one argument tuple each and `every` at every argument, at 80 functions of LeanCodegen's random test programs (`LeanCodegenTest.Corpus.Random`, `RandomSeed9` to `RandomSeed16`), a seeded sample of the 490 that LeanCodegen certifies at level 3 with scalar arguments and a scalar result, drawn before any run (`scripts/random.md`); one of them, `RandomSeed9.sample90`, still calls another sample (`sample83._redArg`) after compilation; at Lean 4.36, whose compiler also folds `x ^^^ x` and `&&&` with all ones, three compile differently: `Random.sample10` and `RandomSeed15.sample79` without calls (`certify_imported` proves `refines`, `returns`, `returnsValue` and `total` there, four theorems, against three at 4.35, so their modules drop the infos of these two `certify_imported` commands, the report of `#assert_axioms`, and fail on any error or warning) and `RandomSeed13.sample119` without the theorems `body_ready`, `ready` and `refines` (`scripts/random.md` lists the differences; the audit lines of each version, `scripts/corpus.py targets --lean V`, print the theorems of that version); `computes` and `every` hold at all 80 at both versions; the module names follow the groups of `scripts/random.tsv` and may change with it (not an import interface) |

## Building

CertiLean needs LeanCodegen (this repository, at `..`) and CompCert4Lean at commit 0aeaf3278af8, which is on Lean
4.33. CompCert4Lean is not part of this repository. Clone it to `deps/compcert4lean` (ignored by git, and a link to a
copy elsewhere works too), make the changes in [PORTING.md](PORTING.md) so that it builds on Lean 4.35, then build
it and CertiLean. From the root of this repository:

```bash
cd CertiLean
git clone https://github.com/fanlong/compcert4lean.git deps/compcert4lean
git -C deps/compcert4lean checkout 0aeaf3278af8
# make the changes in PORTING.md inside deps/compcert4lean, then:
(cd deps/compcert4lean && lake build CompCert4Lean)
lake build
```

The first build takes a while. CompCert4Lean alone took us a bit under an hour on one core.

## License

CertiLean's own files are under Apache-2.0 ([LICENSE](LICENSE)), apart from `CertiLean/ClightAsm.lean`. That one
adapts the proof of `transf_c_program_correct` in CompCert4Lean's `Driver/Compiler.lean`, which is under CompCert's
INRIA Non-Commercial License Agreement, so it is under that agreement too (`LICENSES/LicenseRef-INRIA-NC-CompCert.txt`
at the root of the repository). CompCert4Lean's own LICENSE puts its authors' original work under MIT and keeps
CompCert's terms for what it translates from CompCert. The compiler passes that CertiLean uses (its Backend,
Cfrontend, Driver and X86 parts, apart from a few dual-licensed modules) are under the INRIA Non-Commercial License
Agreement, so a build that includes them is for research use only. This package comes with no warranty, and I take no
responsibility for how it's used.
