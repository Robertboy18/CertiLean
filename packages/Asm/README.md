# CertiLean

CertiLean connects the Clight programs that CertiLean checks to CompCert4Lean, a Lean port of CompCert
3.17, and states what the x86-64 assembly that CompCert produces from them computes.

The [assembly toolchain](lean-toolchain) and [root toolchain](../../lean-toolchain) both pin Lean 4.37.0.
[Lake](lakefile.toml) loads CompCert4Lean from `deps/compcert4lean` with the changes in
[PORTING.md](PORTING.md). The proof ends at the x86-64 assembly semantics. Printing, assembling,
linking and running a binary are outside its scope, except in
[`certified_decide +native`](#certified_decide-native), which trusts them for one run.

## A compiled comparison for every pair of inputs

[Bubble sort](../../CertiLeanExamples/BubbleSort.lean) compares neighboring values.
For any two `UInt32` values, the x86-64 code for its comparison must return `1` if
the first value is larger and `0` otherwise. From this package, run
`lake build CertiLeanAsm.Witness.Comparison` and inspect the theorem.

```lean
import CertiLeanAsm.Witness.Comparison

open CertiLean.Computes.outOfOrder

#check allPairs
#check compares
```

[`allPairs`](CertiLeanAsm/Witness/Comparison.lean) proves that the entry with
each pair of arguments embedded compiles successfully. `compares` proves that
its only behavior is to terminate silently with the expected result.
The [whole list algorithm](../../CertiLeanExamples/BubbleSort/Correctness.lean)
has a separate source-to-C proof.

### Use the same proof for another function

Start with the `every` theorem from `computes_witness`. Use
[`Replay.call`](CertiLeanAsm/Family.lean) to package its translation and behavior
for each input. The input type can be a tuple of any arity. Prove `Valid` with
`replay_compilation` when the same register assignment and block order work for
the whole family. [`Replay.run_eq`](CertiLeanAsm/Replay.lean) proves the symbolic
check agrees with CompCert4Lean’s allocation validator, including on failure.
`Valid.linked` gives successful translation and compilation. `Valid.computes`
gives the behavior with no remaining compilation premise.

## The theorem

`CertiLean.computes` (CertiLeanAsm/Computes.lean) is stated at the Lean definition, for every pipeline input
`input`, every Lean function `f` whose result is an integer row of at most 32 bits, every argument `a`,
every list `extra` of fresh definitions and every checked program of the entry program that calls the
function of `input` on the scalars `enc a`. Suppose the call of the function on `enc a` returns the scalar
of `f a` for every `a` (`Returns`, supplied by `f.certified.returnsValue` for compatible
Lean source → C claims), the Boolean check `Computes.check` passes (the function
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
`int`, so the assembly returns the low 32 bits of the Lean definition. At a `Nat` result, a
`lean_object *` (a Clight pointer) holding the tagged word `taggedWord n = 2 * n + 1` of a small natural
number, `CertiLean.computes_nat` concludes `Terminates E0 (Translate.int32 (taggedWord (f a)).toUInt32)`:
the low 32 bits of the tagged word, which determine `f a` modulo `2 ^ 31`, not `f a` itself. All five are
corollaries of `CertiLean.computesAt`, whose return-type test (`Computes.isInt`, `Computes.isLong`,
`Computes.isWide`) is part of its Boolean check, and that is `CertiLean.behaves_of_returns`, which takes
one `Returns` of the call.

For the complete 64-bit word, use `wide_witness` in place of `computes_witness` on a closing or linked
input with a `UInt64`, `USize` or tagged `Nat` result. For example, see
[`Core.scrambleHash`](CertiLeanAsm/Witness/CoreWord.lean). The command keeps the original
`computes` and `every` and adds two theorems.

- `full` proves [`Wide.Reports`](CertiLeanAsm/Wide.lean) for the two assembly programs `tp` and
  `upper.tp`. Both entries call the same function on the same arguments. The upper entry casts
  the returned temporary to unsigned long and shifts right by 32 before returning an int.
  Each program terminates silently in the assembly semantics at every external-call model.
  `Wide.Reports.read` gives the exact equality `lo.toNat + hi.toNat * 2^32 = w.toNat` for
  their exit words. Here `w` is the Lean result at `UInt64`, its `toUInt64` at `USize`, or
  `taggedWord n` at `Nat`. The latter determines `n` when `n < 2^63`.
- `fullEvery` proves [`Wide.At`](CertiLeanAsm/Wide.lean) at every argument. Both entries
  translate. The two successful compilation equations remain premises at each argument.

These are two separate programs with 32-bit results in CompCert4Lean's model. The proof uses
one `Returns` certificate for the shared call and makes no claim about operating system exit codes.

`CertiLean.computesEvery` (CertiLeanAsm/Every.lean) is `computesAt` at every argument, from the checks at one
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

`CertiLean.headline` (CertiLeanAsm/Headline.lean) is the form at the entry check, which certifies the word by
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

`extra` is there because CertiLean's Clight calls the initializers of the imported modules (for
example `initialize_Init`) without declaring them, and CompCert4Lean's `Unusedglob` rejects a program that
references an undefined global. `Declarations.initializers` gives, for every recording, the external
declarations that Lean's C emitter writes for them (one `uint8_t` argument, the result `lean_object *`),
lowered as CertiLean lowers its runtime headers.

All the premises of `computes`, `computes_uint32`, `computes_uint64`, `computes_usize` or `computes_nat` hold
together at thirty-two examples (thirty-two examples, not a family), each by one call of the command
`computes_witness`
(`Entry`) at a certified function. The statement of each is fixed by the call: the command computes the
result scalar and the word from the call and its type alone, by one table (CertiLean's
`LeanScalar.ofType?` and `LeanScalar.encode`; at a type with one value, CertiLean's
`singleValued?`, the tagged word `lean_box(0)`), and takes the first of `f.certified.returnsValue` and
`f.certified.returns` whose result at the arguments is that scalar, independently of the route that
certified the function; at a call without arguments the argument is `a := ()`. Nine are functions of CertiLean's examples that `certilean`
certifies: with a `UInt32` result, `Examples.answer 3` and `Examples.identity 7` (`Witness.Computes`),
`choose true 3 4`, `colorCode .green` and `pick .blue 1 2 3` (`Witness.ComputesCases`),
`classify .red .green 5 7` and `mixed .red false` (`Witness.ComputesNested`); with a `USize` and a `UInt64`
result, `second 5 (USize.ofNat32 9 _)` and `mask 1 2` (`Witness.ComputesWide`). Seven are defined and
certified by `certilean` in the witness modules: with a `UInt8`, `UInt16`, `Bool`, enumeration and
`Char` result, `pickByte true 7 9`, `lastShort 1 300`, `isWarm .red`, `nextShade .blue` and
`pickChar false 'a' 'b'` (`Witness.ComputesRows`); on the call route, from `f.certified.returns`, `addPair 2 3`
and `addLong 2000000000`, whose `UInt64` value `5000000000` is at least `2 ^ 32` (`Witness.ComputesCalls`).
Four more, with a `Nat` result, are defined and certified by `certilean` in `Witness.ComputesNat`,
from `f.certified.returnsValue`: the constants `fortyTwo` and `large` (`3000000000`, above `2 ^ 31`),
`fiveOf 7` and `rankOf false`. The entry returns an `int`, so their exit word is the low 32 bits of the
tagged word `2 * n + 1` of the result `n`, which determines `n` modulo `2 ^ 31` only (`large_word`: the
word of `large` is `1705032705`).
Three more, with a result type with one value, are defined and certified by `certilean` in
`Witness.ComputesSingle`: `unitOf 7`, the constant `unitConst` and `tokenOf true`, from
`f.certified.returnsValue` with the result scalar `lean_box(0)`; their exit word is `1`, the same at every
value of such a type, so `computes` says only that the call returns. The type alone does not fix the
representation (`Unit × Token` has one value but is a constructor object with two fields): the
command refuses `pairOf 3`, which has no return theorem.
Nine are functions of Lean's core and standard library, certified by `certilean` (`Certify`):
`Bool.xor true false` and `Ordering.isEq .eq` (`Witness.CoreBool`), `Char.isUpper 'A'`, `Char.toUpper 'a'`,
`Char.isAlpha 'z'` and the constant `Char.instInhabited` of `Inhabited Char`, without arguments
(`Witness.CoreChar`), `Std.DHashMap.Internal.scrambleHash 5` and
`UInt8.toAsciiLower 65` (`Witness.CoreWord`) and `Lean.Char.utf16Size 'a'` (`Witness.CoreUtf16`).
Each `computes` theorem there states `Terminates E0 (Translate.int32 w)` with `w` the Lean definition
applied, unreduced, through the cast of its row: `f a` at `UInt32`, `(f a).val` at `Char`,
`(f a).toUInt32` at `UInt8`, `UInt16`, `UInt64` and `USize`, `(f a).toUInt8.toUInt32` at `Bool` and
`(f a).ctorIdx.toUInt8.toUInt32` at byte-represented enumerations, `(taggedWord (f a)).toUInt32` at `Nat`,
and that of the field at a structure with one such field (`default.val` at `Char.instInhabited`). In each
of the thirty-two namespaces the
command also adds `every`, `computesEvery` at the same return theorem, row and checks: for every argument
`x₁ … xₖ`, the entry program at the scalar arguments of the return theorem at them translates to some `q`,
and every assembly program compiled from `q` has, at every external-call model, exactly the behaviours
`Terminates E0 (Translate.int32 w)` with `w` the same cast of the Lean definition applied at `x₁ … xₖ`. No
kernel check runs again; the compile equation stays a premise at each argument.

A declared corpus measures how far these commands reach on functions we did not write. The counts below
were measured with Lean 4.35 and 4.36. The witness modules remain build targets on 4.37.
The corpus is generated by
`scripts/corpus.py` from a declared list, and every rejection is kept (`scripts/corpus.md`); each
instance is at one argument tuple chosen by type, with `every` at every argument. `scripts/corpus.tsv`
declares the 72 functions of Lean's `Init` and `Std` with scalar arguments and a scalar result that
CertiLean certifies from Lean source to C, all 61 constants with a scalar value that it certifies from Lean source to C
(`Std.Format.defUnicode`, `System.FilePath.extSeparator`, `Lean.idBeginEscape`, `Lean.idEndEscape`, the
`System.Uri.UriEscape` letters and digits, 28 `Inhabited` instances, `Char.instInhabited` among them,
and 23 of their `.default` definitions), and three boundary cases: `computes` holds at all 72 functions
(65 instances in `Witness.Corpus`, two of them at `private` functions of `Std.Time`, 7 earlier ones)
and at all 61 constants (60 instances in `Witness.Corpus.ConstInit`, `ConstUri`, `ConstMeta`,
`ConstPrelude`, `ConstIO`, `ConstHttp` and `ConstTime1` to `ConstTime4`, `Char.instInhabited` in
`Witness.CoreChar`). It also declares the 64 functions and constants of `Init` and `Std` that
CertiLean certifies from Lean source to C with a `Nat` result in its scope `tagged Nat < 2^63` and scalar
arguments or none (source `level3-nat`): `Bool.toNat`, `Char.toNat`, `Std.Time.Weekday.toNat`, the
private `ByteArray.utf8DecodeChar?.FirstByte.utf8ByteSize`, the `ctorIdx` of 41 enumerations (two of
them private) and 19 constants. `computes` holds at 63 of these 64 (`Witness.Corpus.NatInit1` to
`NatInit3`, `NatStd1` to `NatStd3`, `NatTime1` to `NatTime4` and `NatConst1` to `NatConst4`), at the
word of the row `nat`: the low 32 bits of the tagged word `2 * n + 1`, which determine `n` modulo
`2 ^ 31` only. Not at `Char.toNat`: `certilean Char.toNat` adds no return theorem, so
`computes_witness` rejects it before any kernel check. It also declares the 52 constants of `Init`
and `Std` that CertiLean certifies from Lean source to C with a result type with one value, whose code returns
`lean_box(0)` (source `level3-single`): 29 syntax categories `Lean.Parser.Category.*`, 17 instances
`instReprAtom*`, `Unit.unit`, `Std.WP.EStackEnd.mk`, 2 `Inhabited` instances and 2 definitions named
`default`. `computes` holds at all 52 (`Witness.Corpus.SingleCat1` to `SingleCat5`, `SingleRepr1` to
`SingleRepr3` and `SingleOther`), at the word of the row `single`, `1`, the same at every value of
such a type, so it says only that the call returns. With these the list declares every one of the
249 functions and constants of `Init` and `Std` that CertiLean certified from Lean source to C in the recorded baseline.
The 4.37 source retains **246 distinct Init and Std witness targets**. Of the 248 baseline successes,
`Lean.Grind.CommRing.hugeFuel` is absent and `markerOfExtendedDayPeriod` is retired because its
`.night` path calls `lean_obj_once_cold`. The manifest marks both changes. There are 238 primary
generated corpus targets and eight existing instances outside those modules. This is a source count.
The 57 baseline rows whose arguments are one value
of an enumeration other than `Bool` (whose argument `true` is its last constructor), 40 `ctorIdx`
among them, have a second instance, `<N>.last`, at the last constructor of that enumeration, but
`Ordering.isEq`, whose instance in `Witness.CoreBool` is written by hand; `computes` holds at all 56.
`computes_witness` rejects the three boundary cases: an `Option Char` result, a boxed
`Option UInt32` argument, and `hash64`, which calls the opaque extern `mixHash`, so that `certilean`
adds the refinement of its compiled code and no return theorem (at the baseline `certilean` rejected
it). The corpus does not cover all of `Init` or `Std`: not functions with object
arguments, nor functions or constants with an object result other than a tagged `Nat` or the `lean_box(0)` of
a type with one value. These counts are from the Lean 4.35 baseline, where
the list declares 117 functions and 132 constants (72 and 61 with a scalar
result, 45 and 19 with a `Nat` result, 52 constants with a result type with one value) and the three
boundary cases, 252 rows. Lean 4.36 has no
`ByteArray.utf8DecodeChar?.isInvalidContinuationByte`: the list marks it absent at 4.36 (its column
`absent`), its module `Witness.Corpus.Decode4` is left out there (`scripts/corpus.py excluded 4.36`
prints the modules to leave out; a row absent at the 4.35 baseline is refused),
and at Lean 4.36 the list declares the other 251 rows. Lean 4.36 implements `T.ctorIdx` of every
enumeration by `T.ctorIdx._impl`, a call of `getObjTagNat` (`implemented_by`), so `recordImported`
finds no compiled code of `T.ctorIdx` there and `certilean` rejects the 41 `ctorIdx` rows: the
list marks them rejected at 4.36 (its column `rejected`; a rejection at the baseline is refused),
they count as rejections there, and `scripts/corpus.py excluded 4.36` prints their eight modules. At
Lean 4.36 the evidence is the build of the package there, with every other corpus module kept there
(each module fails to build if one of its witnesses fails): `computes` holds there at all 71
functions and all 61 constants with a scalar result and at 22 of the 23 rows with a `Nat` result
that are not `ctorIdx` (not at `Char.toNat`, rejected there with the same message) and at all 52 with a result type with
one value, and the second
instance `.last` at the 16 of the 56 that are not `ctorIdx`. `scripts/corpus.md` counts a generated
row at a version only from the outcome of its witness recorded at that version (`scripts/corpus.py
read --lean 4.36` of a one-module check: here the `lake build` of each module kept there) and reports
a row with no such outcome as pending there, and a row in no module kept there as `untested`, with its
phase at 4.35 in its reason (no row of the current list); it counts the 8 `existing` rows, whose instances are in hand-written modules of
`Witness`, from the build of the package at each version. The generator records the
outcomes of its commands at both versions (`scripts/corpus.py --lean 4.36`) and compares those of
`certilean` and of the probe: where only the count of the `#assert_axioms` report of
`certilean` differs, the module drops the infos of that command and fails on any error or
warning; any other difference of these outcomes is refused, as is a `computes_witness` rejected at
a comparison version with another or no outcome at the baseline, or accepted at a comparison version and
rejected at the baseline (`scripts/corpus_test.py` tests both directions and the phases at the
other version).
The names of the generated modules follow the groups and limits of the declared list (the group
`Decode` gives `Witness.Corpus.Decode1` to `Decode7`) and may change when the list changes; they are
not an import interface: import the modules that `scripts/corpus.py` prints for the current list.

All the premises of `headline` or `headlineCalls` hold together at fifteen examples (fifteen examples,
not a family), each with its imported initializers declared. Six are entries of CertiLean's own examples and tests: `Examples.answer`
(`answer 3 = 42`, `Witness`), `Examples.identity` (`Witness.Identity`), `Examples.classify`
(`Witness.Classify`, a `switch` on constructor tags) and `ToneOf.tone` (`Witness.Tone`) for `headline`,
and `Examples.addOne` (`Witness.AddOne`, an entry with calls) and `CertiLeanTest.Certify.Calls.usePick`
(`Witness.UsePick`, two calls of a function of the same C file) for `headlineCalls`. Nine are functions of
Lean's core and standard library, for `headline`: `System.FilePath.extSeparator` (`Witness.ExtSeparator`),
the six `System.Uri.UriEscape` constants `letterA`, `lettera`, `letterF`, `letterf`, `nine`, `zero`
(`Witness.UpperA`, `LowerA`, `UpperF`, `LowerF`, `Nine`, `Zero`) and `Std.Time.TimeZone.convertUt` and
`convertWall` (`Witness.ConvertUt`, `ConvertWall`, a `switch`). The command `entry_witness` (`Entry`)
generates every premise from the certificate data, and the kernel checks the entry check, the agreement
of the certificate with the recording, the freshness of `extra`, the initial-state check, the translation
and the compile equation; each `behaves` is the headline there, for example `Witness.behaves`: the
assembly of `answer` terminates with the result `42`. The recordings come from Lean's compiler:
`certilean_record` for declarations of CertiLean's own modules, and for the others `recordImported`
(CertiLean's `Tactic.Certify.Imported`; run by `certilean_record` at a declaration of an imported module, and by
`certilean` in `Witness.Corpus` for the nine functions of Lean's core and standard library), which elaborates their module again from its source and refuses unless the
recording passes the bridge check against Lean's C emitter there, the kernel declarations and compiled code
(IR) of the recorded declarations are those of the imported build, and so are the environment answers that
the emitter reads for them, except the two about the main module (`usesModuleFrom` of `Lean`, the type of
`main`). At a function `f` of an imported module, `certilean f` certifies `f` from that recording
(tests in `Certify`) as it certifies a local one. A smaller compile equation, for `int main(void) { return 42; }`
with the external declarations of CompCert's runtime helpers, is `Compiled.compile`. That the premises hold
at every checked entry is not proved; at every argument of a function with a `computes` instance, `every`
proves all of them but the compile equation, and at `answer` the initial-state check holds at every argument
(`Computes.answer.initial_at`).

The Clight part is `CertiLeanAsm.Hypotheses`, proved for every checked program
(`Lockstep.hypotheses`), and `headline` takes it from that proof.

The build of the package checks with `#assert_axioms` (`CertiLeanAsm.Axioms`) that H1, the headline forms, the
`computes` forms and `computesEvery` use only `propext`, `Classical.choice` and `Quot.sound`.

## H1 discharged

H1 is discharged; the checks, the program identity, the translation and the successful compilation
remain premises of `headline`. The floating-point agreement that the proof of H1 uses is proved:
`CertiLeanAsm.IEEE.Round` proves the 6 equalities between our conversions to floating point and
CompCert4Lean's (double to single, single to double, `int` to double and to single, and `long` to double
and to single), at every bit pattern, word and signedness. The other 19 floating-point equalities (the
truth values, addition, subtraction, multiplication, division, negation, the six comparisons and the
conversions to integers, at both widths, and the absolute value of doubles) are theorems of IEEE, IEEE.Compare and
IEEE.ToInt.

`Hypotheses` (CertiLeanAsm/Hypotheses.lean), the Clight part of `headline`, is a structure with one field:

- H1 `ClightAgrees`: if our Clight program translates to the CompCert4Lean Clight program `q`, has an
  initial state, and every initial state of our Clight semantics runs to the result `w` (with no external
  calls), then `q` terminates with the empty trace and the result `Translate.int32 w`, at every
  external-call model.
  - Proved for every checked program: `Lockstep.clightAgrees` (CertiLeanAsm/Lockstep.lean).
    An earlier worked instance for one program, `int main(void) { return 42; }`: `answer_clightAgrees`
    (CertiLeanAsm/Answer.lean).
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
    8. the simulation: Simulation reduces H1 to a lockstep simulation (`ClightSimulation.clightAgrees`), and
       Lockstep proves one for every checked program and translation (`Lockstep.lockstep`).

## Supporting another backend

[Target.Correct](../../CertiLean/EndToEnd/Backend.lean) relates the source claim
and the evidence for a compilation to the exact set of target behaviors.
[CompCert4Lean](CertiLeanAsm/Headline.lean) uses a checked Clight program with
a nonempty set of initial states. [Meta’s port](../MetaAsm/CertiLeanMeta/Decision.lean)
uses an entry with a C correspondence proof and a checked compiler certificate.

For a new backend, define its artifacts, environments, possible outcomes
and silent return. Prove `Target.Correct` for its compilation relation.
`Correct.family` then lifts individual compilation witnesses to an entire
input family. For another step such as linking, `Target.Extension` requires
existence of a target behavior in each environment, a matching earlier
behavior for every target behavior and preservation of the returned word.
`Correct.extend` composes these proofs.

## `certified_decide +native`

`CertiLeanAsm.Native` adds the option `+native` of `certified_decide`. For a closed goal `p`:
1. the decision function `g` of `p` takes the fixed-width literals of `p` as parameters (as for the
   run route of `certified_decide`), and certify proves total correctness from Lean source to C for it: its C function computes
   `g` at every input;
2. `computes_witness` in the namespace `g.native` compiles the C entry that calls `g` on the
   literals with CompCert4Lean's verified compiler: the kernel checks the compile equation and
   `g.native.computes`, that the only behaviour of the x86-64 program `g.native.tp` is to terminate
   with the word of `decide p`;
3. `Native.text` (`CertiLeanAsm.Native.Print`) prints `tp` as GNU assembler text, expanding the
   pseudo-instructions as CompCert's `Asmexpand` does, with a trap (`ud2`) at every instruction
   where the semantics is stuck and at every external function; `as` and `ld -static` make an
   executable, and the tactic runs it once. It exits with status `40` when the program returns `0`,
   and with `41` when it returns `1`;
4. the status `41` gives the axiom `g.native.observed : Native.Exits image tp 1`, with the
   SHA-256 `image` of the executable, and `Native.of_exits` (every program, every proposition)
   proves `p` from `computes` and that axiom;
5. the status `40` gives no axiom. The kernel checks the theorem `g.native.refuted :
   Native.Exits image tp 0 → ¬p`, by `Native.not_of_exits`, for this `p` and the instance that
   decides it, and the tactic audits its axioms. Only then does the error say that `p` is false. If
   the check or the audit fails, the error says that the program answers `false` and that this is
   no refutation.

Any other status is an error, `0` and `1` included: a trap, a signal or a failed start gives no answer.
So is a run that writes output, changes its executable or takes longer than `(timeout := n)` seconds
(`certified.timeout`, 600 by default). Each program that the tactic starts has this limit, and it ends
when the elaboration is cancelled. The executables need x86-64 Linux.

### Cross-check a native decision with Rattle

Build [Anthropic’s x86-run](https://github.com/anthropics/rattle/tree/main/x86-model/x86-run)
with its own toolchain and put the resulting executable on `PATH`. For a trusted
project on x86-64 Linux 6.7 or later, enable the extra check locally.

```lean
set_option certified.rattle true in
example : (7 : UInt32) < 9 := by certified_decide +native
```

CertiLean runs the same static ELF on the host and in Rattle’s x86 model.
Both runs must finish silently with the same exit status. A missing runner,
a timeout, or a changed binary also stops the tactic. The check is off by
default. It keeps the observed-exit axiom of `+native`. Use only trusted
inputs because the runner can perform host system calls.


So `#print axioms` of the theorem shows `g.native.observed` and at most `propext`,
`Classical.choice` and `Quot.sound`. Before the tactic closes the goal, it checks that the finished
proof depends on nothing else (`Decide.closeGoal`). A proof without `+native` depends on at most
these three. The axiom is trusted, with the printer, the assembler, the
linker, the loader and the processor between `tp` and the bytes that run, which are not checked
([TRUST.md](../../docs/TRUST.md#what-is-trusted)). `Native.observe` is the only function that adds the
axiom: it runs the executable itself and adds the axiom only at exit status `41`. On
the 6 goals of the benchmark in [`audit/decide/native`](../../audit/decide/native) that `+native`
proved, a goal took 27.8 to 30.2 s of CPU time: the tactic and the check of its theorem, without the
imports and the rest of the file before the goal. In the profile of `2 + 3 = 5`, 22.5 s of 35.7 s
were the kernel's check of the compilation of the C program of `g`, the whole program with the
runtime helpers.
`(links := n)` bounds the functions of other modules linked into the C file, as in the run route;
`+native` goes with neither `+fast` nor `+complete`.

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
| Computes | for every pipeline input: `behaves_of_returns` (an entry whose call returns `result` compiles to assembly that returns its word), `computesAt` (the assembly returns the word of the Lean definition applied, from `f.certified.returnsValue`), its rows `computes` (results of at most 32 bits: `UInt8`, `UInt16`, `UInt32`, `Bool`, enumerations), `computes_uint32` (`UInt32`, `Char`), `computes_uint64` and `computes_usize`, `computes_nat` (`Nat`, the low 32 bits of its tagged word), the Boolean checks `Computes.checkAt` and `Computes.check` with their soundness `Computes.of_checkAt` and `Computes.of_check`, the word facts at every return type of its test (`Computes.wordCheck_of_isInt` at `int`, `Computes.wordCheck_of_isLong` at `long`, `Computes.wordCheck_of_isWide` at `long` or a pointer); for every program input, the initial-state check of an entry program does not depend on the arguments of its call (`initialCheck_entry`, `initialCheck_callEntry`) |
| Every | for every pipeline input, Lean function with an integer result row and argument: `computesEvery`, `computesAt` at every argument from the checks at one argument (`Computes.checkAt_congr`, `Computes.translates`); the compile equation remains a premise at each argument |
| Axioms | the check, in the build of the package, that H1, the headline forms, the `computes` forms and `computesEvery` use only `propext`, `Classical.choice` and `Quot.sound` (`#assert_axioms`, 12 theorems); no module imports it |
| Headline | `behaves_of_runs` (a checked program that runs to `w` compiles to assembly that returns `w`), and its corollaries `headline` and `headlineCalls` at the two entry checks: H1 discharged (from `Lockstep.hypotheses`); the checks, the program identity, the translation and the successful compilation remain premises |
| Eval | tools for any concrete program: `Lean.ToExpr` for CompCert4Lean's Clight, LTL and x86 programs; `def_eval n : T := e`, which adds the definition `n` of the closed term of the value of `e`, computed by compiled code, with no equation; `#kernel_variant f`, which substitutes a kernel-reducible fixed point and proves `f.kernel_eq : f = f.kernel` when a substitution is needed |
| Oracles | for every program and configuration: the RTL program before register allocation (`rtl`), tables of the answers of the allocation and enumeration oracles (`allocations`, `orders`) and the oracles that look them up (`allocation`, `enumeration`); the compile equation uses `transf_clight_program` itself |
| Compiled | one example, not a complete instance: for `int main(void) { return 42; }` with the 19 runtime helpers of CompCert's C frontend, `Translate.program` gives `q` (`translate`), and CompCert4Lean compiles `q` to `tp` (`compile`, checked by the kernel), with the oracles of `Oracles` |
| Names | the import of CertiLean's `resolveConst` (`CertiLean.Base.Names`), the constant that an identifier names (the global constant of ordinary resolution, with its errors, an ambiguity among them; only when ordinary resolution has no candidate, the `private` declaration of the one imported module that declares the name, `privateConst?`, with an error naming the modules when several do), which `certilean` and `computes_witness` certify; `privateConst?` is also the lookup of `private%`; `freeze ns es`, `given% i` and `given% i at x₁ … xₖ`: terms elaborated where a command is written, recorded for the commands it adds in the namespace `ns` and used there as elaborated (with their implicit and instance arguments), or with the head applied at new explicit arguments; `computes_witness` freezes its call, entry, temporary and the explicit arguments of the call this way before it opens its namespace, and `entry_witness` the terms it is given, so that no binder, declaration, scoped instance or notation of that namespace changes them |
| Entry | for every entry certificate: the pipeline input computed by computable definitions (`target`), its Clight and assembly programs (`clight`, `assembly`); the command `entry_witness`, which adds every premise of `headline` (or, with `type`, `check` and `headline` given, of `headlineCalls`) at one certificate, each checked by the kernel, and the headline there; the command `computes_witness`, which adds every premise of the row of the result of a certified function (`computes`, `computes_uint32`, `computes_uint64`, `computes_usize` or `computes_nat`, read from the result scalar or, at a `Nat` result, from the type; `(row := r)` checks it) at one argument, from `f.certified.input` and the first of `f.certified.returnsValue` and `f.certified.returns` whose result at the arguments is the result scalar of the call (independently of the route), and `computes` there, its statement fixed by the call and its type (`word%`, CertiLean's `LeanScalar`), and `every`, `computesEvery` at the same theorems at every argument; CompCert4Lean's switch oracle equals a variant that the kernel evaluates (`normalizeSwitch_eq`, `selection_eq`, for every table) |
| Witness | one example, a complete instance: every premise of `headline` at the checked entry of `Examples.answer` with its imported initializers declared (`checked`, `fresh`, `entryProgram`, `initial`, `translated`, `compiled`, all checked by the kernel), and `behaves`, `headline` there, by `entry_witness` |
| Certify | tests of `certilean f` at a function `f` of an imported module: it adds the declarations under `f.certified` that it adds at a local one (`input`, `refines` or on the call route `computes`, `returns`, `total`, `returnsValue`, ..., whichever the route of `f` adds), from the recording of `recordImported`, and the header route at an `extern` function (`Bool.toUInt32`); tests at eight functions of Lean's `Init` and `Std` (`Char.isUpper`, `Char.toUpper`, `Char.isAlpha`, `Bool.xor`, `Bool.and'`, `Ordering.isEq`, `UInt8.toAsciiLower`, `Std.DHashMap.Internal.scrambleHash`), each for all its arguments |
| Witness.Identity, Witness.Classify, Witness.Tone, Witness.AddOne, Witness.UsePick | one example each, complete instances by `entry_witness`: `Examples.identity`, `Examples.classify` and `ToneOf.tone` for `headline`, `Examples.addOne` and the test `Calls.usePick` (`usePick true 5 = 5`) for `headlineCalls` |
| Witness.Computes, Witness.ComputesCases, Witness.ComputesNested, Witness.ComputesWide | one example each, complete instances of `computes_uint32`, `computes_usize` and `computes_uint64` by `computes_witness`: `Examples.answer 3`, `identity 7`, `choose true 3 4`, `colorCode .green`, `pick .blue 1 2 3`, `classify .red .green 5 7`, `mixed .red false`, `second 5 (USize.ofNat32 9 _)`, `mask 1 2`, and `every` at each, at every argument; `Computes.answer.initial_at`: the initial-state check of the entry of `answer` at every argument |
| Witness.ComputesRows, Witness.ComputesCalls | one example each, complete instances by `computes_witness` at functions certified there by `certilean`: of `computes` at a `UInt8`, `UInt16`, `Bool` and enumeration result and of `computes_uint32` at a `Char` result (`pickByte true 7 9`, `lastShort 1 300`, `isWarm .red`, `nextShade .blue`, `pickChar false 'a' 'b'`); on the call route, `addPair 2 3` (`computes_uint32`) and `addLong 2000000000` (`computes_uint64`, the low 32 bits of `5000000000`), and `every` at each, at every argument; three negative tests of `computes_witness` (a return theorem whose result is not the scalar of the call, a result type outside its table, an argument list whose Clight types depend on the argument) |
| Witness.ComputesNat | one example each, complete instances of `computes_nat` by `computes_witness` at functions with a `Nat` result certified there by `certilean`, from `f.certified.returnsValue`: the constants `fortyTwo` and `large` (`3000000000`), `fiveOf 7` and `rankOf false`; each `computes` states the low 32 bits of the tagged word `2 * n + 1` of the result, which determine it modulo `2 ^ 31` only (`large_word`: the word of `large` is `1705032705`, not `2 * large + 1`) |
| Witness.ComputesSingle | one example each, complete instances of `computes_nat` at the tagged index `0` (the row `single`) by `computes_witness` at functions with a result type with one value certified there by `certilean`, from `f.certified.returnsValue` at `lean_box(0)`: `unitOf 7`, the constant `unitConst` and `tokenOf true` (a structure without fields), and `every` at each, at every argument; two negative tests (`Lean.instInhabitedName`, `lean_box(0)` at a type with more than one value, has no row; `pairOf 3`, a type with one value represented by a constructor object, has no return theorem) |
| Witness.ComputesSeeds | one example each, tests of `computes_witness` at arguments of the call that are globals named like the binders of `every`: `Examples.identity x` at a global `x` and `Examples.mask x₁ 7` at a global `x₁`; `computes` is at the global and `every` at every argument (`#guard_msgs` on both statements) |
| Witness.ComputesScoped | one example, a test of `computes_witness` in a namespace that exists before the command with a scoped instance of high priority reading `7 : UInt32` as `9`: at the call `Examples.identity (7 : UInt32)` written outside it, `arguments` and `computes` are at the standard `7` |
| Witness.Ambiguous | two tests of `resolveConst` check that `certilean` refuses a private name shared by two imported modules and reports an ordinary ambiguity between two public declarations even when an imported module also has a private declaration of that name |
| Witness.EntryScoped | one example, a test of `entry_witness` in a namespace that exists before the command with a scoped instance of high priority reading `3 : UInt32` as `5`: at the checked entry of `Examples.identity` with the arguments, result and word written outside it, `checked` and `behaves` are at the standard `3` |
| Witness.EntryChecks | two examples, tests of `entry_witness` at checks given as terms that are not identifiers: at the checked entry of `Examples.identity` with the argument `3 : UInt32`, the check `EntryCheck.check` in parentheses (`EntryParen`) and a function that applies it (`EntryLambda`); `checked` is at that check and `behaves` at the word `3` |
| Witness.Switch | four tests of `compileSwitch_kernel` (`Entry`), each one table checked by `decide +kernel`: the dense table of 6 cases compiles to a decision tree, those of 8, 22 and 40 cases to jump tables with their targets in order |
| Native.Print | `Native.text`: a CompCert4Lean x86-64 program as GNU assembler text for a static ELF64 executable whose `_start` calls `main` and exits with status 40 for the result 0 and 41 for 1 (trusted, not checked against the program) |
| Native | `certified_decide +native`: `Native.Exits`, `Native.of_exits` and `Native.not_of_exits` (for every program and proposition), the run of `as`, `ld -static` and the executable, and the tactic, which adds the axiom of the observed exit status `41`, and at `40` the theorem that this status refutes the goal (`Native.refute`) |
| Witness.Native | tests of `certified_decide +native`, one example each: goals with an `Int8`, `UInt8`, `UInt16` or no fixed-width literal proved with exactly the axiom of their run beyond the three, a false goal refuted by a theorem with the run as its premise, no refutation when the decision instance uses another axiom, `+native +fast` refused, the outcomes of short programs that are no answer (other statuses, a trap, output, a changed executable, a loop past the time limit, a cancelled run), and `certified_decide` without `+native` with no axiom beyond the three |
| Witness.SameNamespace | one test of `freeze`: a second `computes_witness` with the name of an earlier one in the same file is refused with one error, and the first is unchanged |
| Witness.CoreBool, .CoreChar, .CoreWord, .CoreUtf16 | one example each, complete instances by `certilean` and `computes_witness` at functions of Lean's core and standard library: `Bool.xor true false`, `Ordering.isEq .eq`, `Char.isUpper 'A'`, `Char.toUpper 'a'`, `Char.isAlpha 'z'`, `Char.instInhabited` (no arguments), `Std.DHashMap.Internal.scrambleHash 5`, `UInt8.toAsciiLower 65`, `Lean.Char.utf16Size 'a'` (where `certilean Lean.Char.utf16Size` runs), and `every` at each, at every argument |
| Witness.ExtSeparator, .UpperA, .LowerA, .UpperF, .LowerF, .Nine, .Zero, .ConvertUt, .ConvertWall | one example each, complete instances by `entry_witness` at functions of Lean's core and standard library: `System.FilePath.extSeparator` (`46`), `System.Uri.UriEscape.letterA`, `lettera`, `letterF`, `letterf`, `nine`, `zero` (`65`, `97`, `70`, `102`, `57`, `48`), `Std.Time.TimeZone.convertUt` and `convertWall` at the tag `1` (`0`, `1`); their recordings from `certilean` in `Witness.Corpus.ConstInit`, `Witness.Corpus.ConstUri` and `Witness.Corpus.Time` (generated modules of the current corpus list, whose names may change with it) |
| Witness.Corpus.Bool, ..., .Time, .ConstInit, .ConstUri, .ConstMeta, .ConstPrelude, .ConstIO, .ConstHttp, .ConstTime1, ..., .ConstTime4, .NatInit1, ..., .NatConst4, .SingleCat1, ..., .SingleCat5, .SingleRepr1, ..., .SingleRepr3, .SingleOther | generated by `scripts/corpus.py` (not edited by hand): complete instances by `certilean` and `computes_witness`, one argument tuple each and `every` at every argument (the compile equation stays a premise), at 65 functions and 60 constants of Lean's `Init` and `Std` with a scalar result and 44 functions and 19 constants with a `Nat` result (the row `nat`, the low 32 bits of the tagged word) and 52 constants with a result type with one value (the row `single`, word `1`) (`scripts/corpus.md`), and a second instance `.last` at the last constructor at 56 rows whose arguments are one value of an enumeration other than `Bool`, with a test of the exact message of each rejection by `certilean` or `computes_witness`; at Lean 4.36 without `Witness.Corpus.Decode4` (`isInvalidContinuationByte`, not in Lean 4.36) and the eight modules of the 41 `ctorIdx` rows, which `certilean` rejects there (`scripts/corpus.py excluded 4.36`); the module names follow the groups and limits of `scripts/corpus.tsv` and may change with it (not an import interface) |
| Witness.Corpus.Random, .RandomSeed9, ..., .RandomSeed16 | generated by `scripts/corpus.py` from `scripts/random.tsv` (not edited by hand): complete instances by `certilean` and `computes_witness`, one argument tuple each and `every` at every argument (the compile equation stays a premise), at 80 functions of CertiLean's random test programs (`CertiLeanTest.Corpus.Random`, `RandomSeed9` to `RandomSeed16`), a seeded sample of the 490 that CertiLean certifies from Lean source to C with scalar arguments and a scalar result, drawn before any run (`scripts/random.md`); one of them, `RandomSeed9.sample90`, still calls another sample (`sample83._redArg`) after compilation; at Lean 4.36, whose compiler also folds `x ^^^ x` and `&&&` with all ones, three compile differently: `Random.sample10` and `RandomSeed15.sample79` without calls (`certilean` proves `refines`, `returns`, `returnsValue` and `total` there, four theorems, against three at 4.35, so their modules drop the infos of these two `certilean` commands, the report of `#assert_axioms`, and fail on any error or warning) and `RandomSeed13.sample119` without the theorems `body_ready`, `ready` and `refines` (`scripts/random.md` lists the differences; the audit lines of each version, `scripts/corpus.py targets --lean V`, print the theorems of that version); `computes` and `every` hold at all 80 at both versions (the evidence at 4.36 is the build of the package there, recorded in `scripts/random.md` by the `lake build` of each module); the module names follow the groups of `scripts/random.tsv` and may change with it (not an import interface) |
| FrontEnd.Render | for every unit: `TranslationUnit.renderChars`, the characters of the text that `TranslationUnit.render` prints, one function per renderer of `EmitC.Surface`, and `TranslationUnit.toList_render`, `u.render.toList = u.renderChars` (likewise for every other renderer); the kernel evaluates it without the `String` operations of the renderers (it decodes only the names and literals stored in the tree), and function bodies are built in front of the rest of the text (`Statement.renderAllOnto`), so each character of a nested statement is built once |
| FrontEnd.Read, .Read.Lex, .Read.Parse | the reader of the C text that Lean's emitter prints: `parseChars` (the form the kernel evaluates), `parse`, which keeps a result only if it prints back as the text (`render_of_parse`, for every text), `parse_render` (for every unit: `parse u.render = .ok reading` from `u.renderChars = chars`, `parseChars chars = .ok reading` and `reading.renderChars = chars`), `read`, the trusted reader and elaborator (`parse`, then `Elab.program`), and `readFile`, a whole emitted C file (header, function section, initialization functions, footer) read the same way (`render_of_readFile`); a file with a `main` entry point is not read; trusted as CompCert's parser is |
| FrontEnd.ReadTest | tests of the reader at whole C files emitted by Lean 4.35 for modules of this repository, each read and printed back byte for byte, and the rejections of a `main` entry point and of the initialization functions on their own, with their messages |
| FrontEnd.Elab | `Elab.program`: a C unit (the reader's reading of a text) as a CompCert C program (`Csyntax`), construct by construct as CompCert's elaborator gives it, with C block scopes and `Rename`'s fresh names; trusted, nothing is proved; the functions the unit does not define (runtime helpers, lean.h bodies, the entry wrapper) are ToClight's Clight, embedded under a checked read-once condition (`embedFunction`) |
| FrontEnd.ElabTest | tests of `Elab` at readings of C texts, by compiled code (one example each): precedence as C reads it, block scopes with fresh names (`swapTwice`, two tail-call blocks that each declare `_tmp_0`), a name declared twice in one block rejected, the embedding's accepted and rejected shapes, and the 6 of the 10 reader-corpus functions that elaborate |
| FrontEnd.Split | for every program: `transf_c_program` is SimplExpr followed by `transf_clight_program` (`compiles_iff`), which runs the passes up to RTL generation (`generated`) and then `transf_rtl_program` (`transf_clight_program_eq`); a CompCert C program whose SimplExpr image generates the RTL program of `q` compiles as `q` does (`compiles_eq`, `compiles_of`) |
| FrontEnd.Headline | for every CompCert C program `p`: `FrontEnd.behaves_of_runs`, `FrontEnd.headline`, `FrontEnd.headlineCalls` and `FrontEnd.computesAt`, the forms whose compile premise is `transf_c_program … ctx p = .OK tp`, with the premises `simplified` (the SimplExpr image `q'` of `p`), `lowered` (`q'` generates the RTL program of `q`) and `readSource` (`p` is what `FrontEnd.read` gives from a C text within `q`) |
| FrontEnd.Witness | the commands `front_end_witness n [calls]` (in the namespace of an `entry_witness`: the unit of the recording, the characters of its text, the reader's reading of them, its elaboration `source`, `readSource`, the SimplExpr image, `lowered`, `compiledC`, each checked by the kernel, and `behavesC`) and `front_end_checks n` (the same premises in the namespace of a `computes_witness`) |
| FrontEnd.Witness.Identity, ..., .Zero, .Computes | one example each, complete instances of the front-end forms at 17 of the 18 `entry_witness` instances above (all but `CertiLeanAsm.Witness`) in 16 modules (`Witness.EntryChecks` has two; `behavesC` by `front_end_witness`) and at `Computes.identity` (`computesC` by `front_end_computes`); the program `source` is the elaboration of the reader's reading of the printed text of the emitter's unit (`read`, `readSource`) |
| FrontEnd.Corpus | the command `front_end_computes n`, for the namespace of every `computes_witness`: `front_end_checks n` (with `readSource`) and `computesC`, the statement of `computes` proved by its own proof with the compile premise `compiled` replaced by `compiles_of compiledC simplified lowered`, checked by the kernel; a test of its error at a namespace without `computes` |
| FrontEnd.Witness.Corpus.Bool, ..., .RandomSeed16 | generated by `scripts/corpus.py` (not edited by hand), one beside each corpus module above with a `computes` instance (65 of the 67; `Hash` and `Option` have none): one `front_end_computes` per `computes` instance of its corpus module, 373 in Lean 4.37, one program each; at Lean 4.36 without the front-end modules of the corpus modules left out there (`scripts/corpus.py excluded 4.36`) |
| FrontEnd.Header, .HeaderTest | the bodies of 27 `lean.h` functions that Lean's emitter calls and doesn't print, read from a verbatim excerpt of the toolchain's `lean.h` (`HeaderTest` compares each block with the toolchain's file) by the reader, with the header's macros expanded, and elaborated like the emitted C; `agrees`, the per-program check that they are the functions of the Clight program |
| FrontEnd.Emitted | the forms of `FrontEnd.Headline` with the text fixed to the function section that Lean's emitter prints for the recording (`(unitOf recording c).render`), the `lean.h` bodies read from `lean.h`'s text (`readText`), and the premise `covered`, a check evaluated by the kernel: the unit defines at least one function, the reading defines exactly the functions of the unit at the same identifiers, the Clight program has a definition at each of them and no two are the same, and the `lean.h` bodies agree with it, so every other internal function of the program is one the unit doesn't define (`helper_of_covers`); the commands `emitted_witness n [calls]` and `emitted_computes n` |
| FrontEnd.Emitted.Identity, ..., .Computes, FrontEnd.Emitted.Corpus.Bool, ..., .RandomSeed16 | generated by `scripts/emitted.py` (not edited by hand), one beside each front-end module above: `covered` and `behavesE` at the 17 `entry_witness` instances, `covered` and `computesE` (an instance of `Emitted.computesAt`) at `Computes.identity` and the 373 corpus instances, 391 programs in Lean 4.37, one program each |

## Building

CertiLean needs CertiLean (this repository, `..`) and CompCert4Lean at commit
`0aeaf3278af87ba5b50c7c033ef3127d13a3315d` (github.com/fanlong/compcert4lean),
ported to Lean 4.37.0 as described in [PORTING.md](PORTING.md). CompCert4Lean is not part of this repository. Put a built copy at `deps/compcert4lean` (a link or
a directory, ignored by git), then run `lake build` here:

```
git clone https://github.com/fanlong/compcert4lean.git deps/compcert4lean
git -C deps/compcert4lean checkout 0aeaf3278af87ba5b50c7c033ef3127d13a3315d
# Apply the changes in PORTING.md to this clone before building.
(cd deps/compcert4lean && lake build)
lake build
```

The changes pin the dependency's toolchain and updates its Lake manifest. The proof changes
include the bit extractions and NaN tests in `Lib/Floats.lean`, dependent matches in the
tunneling proofs, and the simplifications used in the C front end and the x86 back end.

Two changes let the kernel evaluate the compiler:
- `Backend/RTLgen.lean`: `transl_stmt` and `reserve_labels` lose their `termination_by` clauses. Their
  recursion is structural.
- `Foundation/KernelFix.lean`: `kernelFix` unfolds the recursive body up to `2^40` times along
  each path, then calls the original `WellFounded.fix`. Its fixed-point equation proves equality
  for every argument, regardless of depth. The recursion combinators, union-find lookup and
  tunneling use this definition; compiled evaluation uses the original fixed point via `csimp`.

## License

CertiLean's own files are under Apache-2.0 ([LICENSE](LICENSE)), apart from two. `CertiLeanAsm/ClightAsm.lean` adapts
the proof of `transf_c_program_correct` in CompCert4Lean's `Driver/Compiler.lean`, and
`CertiLeanAsm/Entry/Switch.lean` adapts the switch compilation of CompCert4Lean's `Prototype/RuntimeHelpers.lean`
(from CompCert's `Switchaux.ml` and `Selectionaux.ml`). Both originals are under CompCert's INRIA Non-Commercial
License Agreement, so these two files are under that agreement too (`LICENSES/LicenseRef-INRIA-NC-CompCert.txt` at the
root of the repository). CompCert4Lean's own LICENSE puts its authors' original work under MIT and keeps CompCert's
terms for what it translates from CompCert. The compiler passes that CertiLean uses (its Backend, Cfrontend, Driver
and X86 parts, apart from a few dual-licensed modules, the allocator adaptations in Allocator/ and the
CompCert-derived parts of Prototype/) are under the INRIA Non-Commercial License Agreement, so a build that includes
them is for research use only. This package comes with no warranty, and I take no responsibility for how it's used.
