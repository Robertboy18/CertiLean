/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Ground.Arguments
import CertiLean.Simulation.Concrete.Body.Ground
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Record
import CertiLean.Base.Kernel

/-!
# Tests for the emission of simple ground declarations

Each declaration below is, or uses, a simple ground declaration of Lean 4.35's compiler:
a string, a constructor with object and scalar fields, a name literal of three
components, an array, a byte array, an array of partial applications and a reference to
another ground declaration. `check_bridge` accepts each recording, so the transparent emitter
prints the static object literals of `emitGroundDecl` exactly. The lowering to Clight lowers the
static `lean_string_object` values, whose flexible array member is initialized
(`ToClight.StringObject`), and the pointer globals that hold their addresses
(`ToClight.objectInitializer?`).

Reads that certify: `certilean answer` certifies `answer`, whose body reads the ground strings
`answer._closed_0` and `answer._closed_1` from their pointer globals and calls no function, on the
ground route (`Tactic.Certify.Statics`, fragment `ground`): the table of the statics that the body
reads (`answer.certified.statics`), the body certified at that table by one kernel evaluation of the
validator (`answer.certified.body_ready`), and `answer.certified.refines`
(`EndToEnd.GroundStringInitialRefines`), compiler IR → C refinement at the initial memory of
`answer.certified.program` with the values of the statics, with no `total` and no premise. The claim
proves the placement of the statics at that program and a source state it starts from: the initial
memory of `answer.certified.program` exists and places the table at valid pointer blocks, in a world
at its frontier that avoids them, and the source state `GroundStatics.initialSource` of that world
is in `AllocationStateRelation` with it (`AllocationStateRelation.ofInitialSource`); at the address
of `answer._closed_0` it holds `HeapObject.groundString "no"` and at the address of
`answer._closed_1` `HeapObject.groundString "yes"`, the strings that the declarations of the two in
`answer.certified.record` denote (`EndToEnd.stringLiteral?`), and the block of each address holds the
bytes `StringObject.bytes` of a ground string object with that string (`answer_refines_strings`);
the call refines from every source state in that relation
(`Closing.Input.CalleeEntryReady.groundStringInitialRefines`, after the kernel's checks of the
pointer globals of the statics, `Closing.Input.groundReadCheck`, and of their strings,
`Closing.Input.groundStringCheck`). `EndToEnd.GroundInitialRefines`, the claim with an uncounted
object of any text at each address, follows (`GroundStringInitialRefines.groundInitialRefines`).
For `answer`, a terminating run of the body from that state stays a premise of the claim
(`EndToEnd.GroundCallRefinesFrom`); `answer_run` below is a run of the body for every `b`, under
`Primitives.withGroundStatics` of every primitives, at a state that holds an uncounted object at
the address of each closed term, but not under the closed calls of the claim and not for every
argument of the parameter types (a `UInt8` other than 0 and 1 has no arm).
A body that reads a closed term and returns it has no run premise: `certilean greet`
certifies `greet`, whose body is `let _x := greet._redArg._closed_0; inc[persistent] _x; return _x`
(`EndToEnd.readReturn?`), with `greet.certified.refines` of type `EndToEnd.GroundStringInitialRuns`
(`greet_runs`): from the source state that holds `HeapObject.groundString "hello"` at the address
of `greet._redArg._closed_0`, for every argument of the parameter types and every Clight argument
values related to it and cast to the parameter types, the Clight function of `greet` runs from the
initial memory of `greet.certified.program` and returns a value related to that address
(`EndToEnd.GroundReadReturnFrom`, by `GroundCallRefinesFrom.groundReadReturnFrom`). For immediate
arguments (`Source.Claim.Immediate`: a scalar of the five integer rows `UInt8`, `UInt16`,
`UInt32`, `UInt64` and `USize`, or a natural number below the small-`Nat` bound as `lean_box(n)`)
those Clight argument values are constructed (`EndToEnd.GroundStringInitialRuns.immediates`):
`greet_returns_hello` below gives, for every `n` below that bound, a run of the Clight function of
`greet` from the initial memory of `greet.certified.program` on `lean_box(n)` that returns the pointer
to a valid block that holds, in that memory and in the final memory of the run, the bytes of a
ground string object of `"hello"` (the block is that of a `const` global, without writable byte,
and the runtime `EndToEnd.dispatcher` preserves such blocks: `EndToEnd.RunsKeepBytes`).
Open there: a heap argument (a `Nat` at or above the bound).
A body that reads constructor statics gets their objects: `certilean pickPair` certifies
`pickPair`, whose body reads `pickPair._closed_0` or `pickPair._closed_1`, the pairs `(5, 6)` and
`(3, 4)`, with `pickPair.certified.refines` of type `EndToEnd.GroundConstructorInitialRuns`
(`pickPair_refines`): the pointer global of each static points to a `const lean_ctor_object`
static with `m_rc = 0`, `m_cs_sz = 24` and two boxed scalar words, which the kernel checks
(`ToClight.flatConstructorStatics`), the source state `GroundStatics.initialSourceOf` holds at
the address of each static the uncounted constructor object with the tag and the tagged object
fields of its static, which the block of that address represents in the initial memory
(`EmbeddedConstructorBlockRelation`, `Closing.Input.CalleeEntryReady.groundConstructorObjects`),
and that object is the object of the constructor literal of the recorded declaration of the static
(`EndToEnd.constructorLiteral?`, tag `0` and payloads `[5, 6]` or `[3, 4]`), which the kernel also
checks (`Closing.Input.constructorLiteralCheck`,
`Closing.Input.CalleeEntryReady.groundConstructorInitialRuns`); the claim also states the run of
the body on immediate arguments, which `CertiLeanTest.Certify.GroundCases` takes on each
`Bool`.
`answer_placed_initialMemory` and `answer_placed_avoids_initialMemory` below are regressions of the
general placement theorems at the program of `answer.certified.groundCertificate`.

Reads that still stop: the ground route takes only a body that calls no function, so the reads of
a body that also calls one stay holes of the body validator, and certify stops the function with
the phase-G reason "a hole reads a constant": `describe` calls the header function
`lean_uint32_dec_eq` for `n == 0` before it reads `describe._closed_0` or `describe._closed_1`,
and its verdict is that reason under phase V, since `describe.certified.record` is named like a
certificate that certify does not generate.
A simple ground declaration itself, such as `farewell`, has no C function; certify certifies it on
the ground route (`Tactic.Certify.groundVerdict?`, fragment `groundConstant`) with
`farewell.certified.groundRefines`, and rejects it in phase S when that route does not certify it.

CompCert 3.18 rejects the C of these declarations as well: `ccomp` and `clightgen` stop with
"initializer element is not a compile-time constant (Assertion failed)" at every static object
literal that is used and initializes its flexible array member (`m_data` of
`lean_string_object` and `lean_array_object`, `m_objs` of `lean_ctor_object` and
`lean_closure_object`), which ISO C11 does not allow and GCC accepts as an extension, and with
a syntax error at an empty initializer such as `.m_objs = {}`. The same literal over a structure
type whose last member is an array of fixed length compiles.
-/

namespace CertiLean.Tactic.GroundTests

open Lean

/-- A string constant. -/
def greeting : String := "hello, \"world\"\n"

certilean_record greeting
check_bridge greeting.certified.record

/-- A constant that names another ground constant. -/
def greetingAgain : String := greeting

certilean_record greetingAgain
check_bridge greetingAgain.certified.record

/-- A pair of natural numbers. -/
def pairConstant : Nat × Nat := (1, 2)

certilean_record pairConstant
check_bridge pairConstant.certified.record

/-- A structure with object, `USize` and scalar fields. -/
structure Mixed where
  label : String
  word : USize
  small : UInt32
  flag : UInt8

/-- A constant with object, `USize` and scalar fields. -/
def mixedConstant : Mixed := ⟨"m", 7, 70000, 3⟩

certilean_record mixedConstant
check_bridge mixedConstant.certified.record

/-- A name literal of three components. -/
def nameConstant : Name := `alpha.beta.gamma

certilean_record nameConstant
check_bridge nameConstant.certified.record

/-- An array constant. -/
def arrayConstant : Array String := #["a", "b"]

certilean_record arrayConstant
check_bridge arrayConstant.certified.record

/-- A byte array constant. -/
def bytesConstant : ByteArray := ⟨#[1, 2, 255]⟩

certilean_record bytesConstant
check_bridge bytesConstant.certified.record

/-- Addition of two natural numbers, applied partially below. -/
def addBoth (a b : Nat) : Nat := a + b

/-- An array of partial applications, each a closure object. -/
def functions : Array (Nat → Nat) := #[addBoth 1, addBoth 2]

certilean_record functions
check_bridge functions.certified.record

/-- A function whose results are closed terms of the module. -/
def describe (n : UInt32) : String :=
  if n == 0 then "zero" else "other"

certilean_record describe
check_bridge describe.certified.record

/--
The bytes of the static `lean_string_object` of `"yes"` on the LP64 target: the header
(`m_rc` 0, `m_cs_sz` 0, `m_other` 0, `m_tag` 249), `m_size` 4, `m_capacity` 4, `m_length` 3, and
the flexible array member `m_data` sized to the literal.
-/
example :
    (EmitC.ToClight.StringObject.bytes
      { referenceCount := 0, compactSize := 0, other := 0, tag := 249, size := 4, capacity := 4,
        length := 3, data := "yes" }) =
      [0, 0, 0, 0, 0, 0, 0, 249, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0,
        3, 0, 0, 0, 0, 0, 0, 0, 121, 101, 115, 0] := by
  decide

/--
A function whose results are ground strings, which its body reads from the pointer globals of its
closed terms `answer._closed_0` and `answer._closed_1`. `certilean` certifies it on the ground
route: the table `answer.certified.statics` of the two closed terms, the body certified at that table
by one kernel evaluation of the validator (`answer.certified.body_ready`), and the claim
`answer.certified.refines` at the initial memory of the program with the values of the statics
(`EndToEnd.GroundStringInitialRefines`, compiler IR → C refinement), whose two pointer globals and strings the
kernel checks (`Closing.Input.groundReadCheck`, `Closing.Input.groundStringCheck`).
-/
def answer (b : Bool) : String :=
  if b then "yes" else "no"

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean answer
#assert_axioms answer.certified.refines answer.certified.total

/--
A function that ignores its argument and returns a ground string: its body reads the closed term
`greet._redArg._closed_0` and returns it (`EndToEnd.readReturn?`). `certilean` certifies it
on the ground route with the run of the body proved: `greet.certified.refines` is
`EndToEnd.GroundStringInitialRuns` (`greet_runs`).
-/
def greet (_n : Nat) : String := "hello"

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean greet

/-- For every input, the checked global read has the source value and the
closed string graph. The stronger conclusion also audits the C execution. -/
example (n : Nat) : EmitC.GroundLoad.Computes greet.certified.input
    "lp_certiLean_CertiLean_Tactic_GroundTests_greet___redArg___closed__0"
    (.string "hello") (EndToEnd.Cached.text []) (greet n) :=
  greet.certified.total n

/-- The claim of `greet` at the initial memory of `greet.certified.program`, with the value
`"hello"` of its closed term and the run of its body proved: the source state
`GroundStatics.initialSource` of a world at the frontier of that memory holds
`HeapObject.groundString "hello"` at the address of `greet._redArg._closed_0`, the string its
declaration in `greet.certified.record` denotes, whose ground string object the block of that
address holds as bytes, and for every argument of the parameter types and every Clight argument
values related to it and cast to the parameter types, the Clight function of `greet` runs from
that memory and returns a value related to that address, with a final memory related to that
state (`EndToEnd.GroundReadReturnFrom`). -/
theorem greet_runs :
    EndToEnd.GroundStringInitialRuns greet.certified.program
      greet.certified.record.internalized.declarations.toList greet.certified.statics
      [(`CertiLean.Tactic.GroundTests.greet._redArg._closed_0, "hello")]
      greet.certified.function greet.certified.declaration greet.certified.code :=
  greet.certified.refines

/-- Pair a caller argument with a closed constructor object. -/
def tagResult (n : Nat) : Nat × Option Nat × Bool := (n, none, false)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tagResult

-- Check that the ground proof stays at its own name and the covered read
-- is checked from reached memories with the inline-closure header.
run_meta do
  let ground := (← Lean.getConstInfo ``tagResult.certified.refines).type
  unless ground.isAppOf ``EndToEnd.GroundConstructorInitialRuns do
    throwError "missing constructor startup claim for tagResult"
  let reached := (← Lean.getConstInfo ``tagResult.certified.refines_reached).type
  unless (reached.find? (·.isConstOf
      ``CertiLean.CompCert.V318.Concrete.Runtime.ReadCallReached)).isSome do
    throwError "missing reached read claim for tagResult"

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms tagResult.certified.refines tagResult.certified.again.read.refines
  tagResult.certified.refines_reached

/--
A function whose results are constructor statics, which its body reads from the pointer globals of
its closed terms `pickPair._closed_0` and `pickPair._closed_1`. `certilean` certifies it on
the ground route with the constructor literals of the statics and the run of its body:
`pickPair.certified.refines` is `EndToEnd.GroundConstructorInitialRuns` (`pickPair_refines`).
-/
def pickPair (b : Bool) : Nat × Nat :=
  if b then (3, 4) else (5, 6)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickPair
#assert_axioms pickPair.certified.refines pickPair.certified.total

/-- The claim of `pickPair` at the initial memory of `pickPair.certified.program` with the
constructor literals of its closed terms: the source state `GroundStatics.initialSourceOf` of a
world at the frontier of that memory holds at the address of each closed term the uncounted
constructor object (`EndToEnd.constructorLiteralObject`) of the constructor literal of its
recorded declaration (`EndToEnd.constructorLiteral?`), which the block of that address represents
(`EmbeddedConstructorBlockRelation`), the Clight function of `pickPair` refines its body over the
table from that world (`EndToEnd.GroundCallRefinesFrom`), and its call on immediate arguments
whose selecting argument has the tag of an arm returns the pointer to the block of the static of
that arm. -/
theorem pickPair_refines :
    EndToEnd.GroundConstructorInitialRuns pickPair.certified.program
      pickPair.certified.record.internalized.declarations.toList pickPair.certified.statics
      pickPair.certified.function pickPair.certified.declaration pickPair.certified.code :=
  pickPair.certified.refines

/-- The claim of `pickPair` without the run and the literals: the object at the address of each
closed term is an uncounted constructor object with tagged object fields
(`EndToEnd.GroundConstructorInitialRuns.groundConstructorInitialRefines`), and without the objects:
some source state in `AllocationStateRelation` with the world holds an uncounted object at the
address of each closed term (`EndToEnd.GroundConstructorInitialRefines.groundInitialRefines`). -/
example :
    EndToEnd.GroundInitialRefines pickPair.certified.program pickPair.certified.statics
      pickPair.certified.function pickPair.certified.declaration pickPair.certified.code :=
  pickPair_refines.groundConstructorInitialRefines.groundInitialRefines

/-- A string constant, a simple ground declaration: the C file has no function for it. -/
def farewell : String := "goodbye"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean farewell

/-- `certilean farewell` certifies it on the ground route (`Tactic.Certify.groundVerdict?`,
fragment `groundConstant`): in the initial memory of the program reconstructed from the recording,
the global of `farewell` points to a static object graph that represents the value that every run
of its body in the closed source semantics of the recording returns. -/
example (globals : CertiLean.GlobalInfo) :
    CertiLean.EmitC.ToClight.GroundRefines farewell.certified.groundCertificate.program
      "lp_certiLean_CertiLean_Tactic_GroundTests_farewell" globals
      farewell.certified.record.localDeclarations.toList ``farewell :=
  farewell.certified.groundRefines globals

/-! ## The ground statics of `answer`

`answer` reads its closed terms `answer._closed_0` (`"no"`) and `answer._closed_1` (`"yes"`) from
their pointer globals. The shared declarations of the ground route on the recording
`answer.certified.record` that `certilean answer` adds (`certifyGroundRecorded` with no target)
give the complete-program certificate `answer.certified.groundCertificate`. In the initial memory of
its program the table of the two pointer globals is placed (`GroundStatics.Placed`), by
`BlockAllocation.identity`, with the pointer blocks reserved: `answer_placed_initialMemory`. A world
at the frontier of the initial memory that avoids the pointer blocks, as the root of a framed body
simulation requires, places it as well: `answer_placed_avoids_initialMemory`. The source model `Source.Model.prims` has no step
for these names (`answer_closed_not_prims`), and under `Primitives.withGroundStatics` of the table
the body of `answer` has a run through its reads (`answer_run`).
-/

run_elab discard <| CertiLean.Tactic.Certify.certifyGroundRecorded ``answer.certified.record #[]

open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Global (GroundRepresents initialMemory)

/-- The closed terms of `answer`, each with the identifier of its pointer global. -/
def answerPointers : List (Name × CompCert.V318.Clight.Ident) :=
  [(`CertiLean.Tactic.GroundTests.answer._closed_0,
      EmitC.LP64ClightContext.sourceIdentifier
        "lp_certiLean_CertiLean_Tactic_GroundTests_answer___closed__0"),
    (`CertiLean.Tactic.GroundTests.answer._closed_1,
      EmitC.LP64ClightContext.sourceIdentifier
        "lp_certiLean_CertiLean_Tactic_GroundTests_answer___closed__1")]

/-- The table of ground statics that `certilean answer` computes from the unit of `answer`
(`answer.certified.statics`) is `answerPointers`. -/
theorem answer_statics : answer.certified.statics = answerPointers := rfl

/-- The claim of `answer` over its nonempty table, at the initial memory of its program
`answer.certified.program`, with the values of its closed terms: the program has an initial memory in
which, for some source address of each closed term and some world at the frontier of that memory
that avoids the pointer globals of the table, the table `answerPointers` is placed
(`GroundStatics.Placed`), its pointer globals are valid blocks, and the source state
`GroundStatics.initialSource` of that world is in `AllocationStateRelation` with it; that state
holds `HeapObject.groundString "no"` at the address of `answer._closed_0` and
`HeapObject.groundString "yes"` at the address of `answer._closed_1`, the strings their
declarations in `answer.certified.record` denote, whose ground string objects the blocks of the two
addresses hold as bytes; and the Clight function of `answer` refines its body over the table from
that world (`EndToEnd.GroundCallRefinesFrom`), for every source state in `AllocationStateRelation`
with it. -/
theorem answer_refines_strings :
    EndToEnd.GroundStringInitialRefines answer.certified.program
      answer.certified.record.internalized.declarations.toList answerPointers
      [(`CertiLean.Tactic.GroundTests.answer._closed_0, "no"),
        (`CertiLean.Tactic.GroundTests.answer._closed_1, "yes")]
      answer.certified.function answer.certified.declaration answer.certified.code :=
  answer_statics ▸ answer.certified.refines

/-- The claim of `answer` without the values: some source state in `AllocationStateRelation` with
the world holds an uncounted object at the address of each closed term
(`EndToEnd.GroundStringInitialRefines.groundInitialRefines`). -/
example :
    EndToEnd.GroundInitialRefines answer.certified.program answerPointers
      answer.certified.function answer.certified.declaration answer.certified.code :=
  answer_refines_strings.groundInitialRefines

/-- The reader reads the string `"no"` from the pointer global of `answer._closed_0` among the
items of the translation unit of `answer.certified.groundCertificate`, checked by the kernel. -/
theorem answer_closed_0_groundRead :
    EmitC.ToClight.pointerGroundValue? answer.certified.groundCertificate.surfaceUnit.items 4
        "lp_certiLean_CertiLean_Tactic_GroundTests_answer___closed__0" =
      some (.string "no") := by
  kernel_rfl

/-- The reader reads the string `"yes"` from the pointer global of `answer._closed_1` among the
items of the translation unit of `answer.certified.groundCertificate`, checked by the kernel. -/
theorem answer_closed_1_groundRead :
    EmitC.ToClight.pointerGroundValue? answer.certified.groundCertificate.surfaceUnit.items 4
        "lp_certiLean_CertiLean_Tactic_GroundTests_answer___closed__1" =
      some (.string "yes") := by
  kernel_rfl

/-- The pointer global of `answer._closed_0` holds the address of the static value
`answer._closed_0` points to, among the items of the translation unit of
`answer.certified.groundCertificate`, checked by the kernel. -/
theorem answer_closed_0_pointerTarget :
    EmitC.ToClight.pointerTarget? answer.certified.groundCertificate.surfaceUnit.items
        "lp_certiLean_CertiLean_Tactic_GroundTests_answer___closed__0" =
      some "lp_certiLean_CertiLean_Tactic_GroundTests_answer___closed__0_value" := by
  kernel_rfl

/-- The pointer global of `answer._closed_1` holds the address of the static value
`answer._closed_1` points to, among the items of the translation unit of
`answer.certified.groundCertificate`, checked by the kernel. -/
theorem answer_closed_1_pointerTarget :
    EmitC.ToClight.pointerTarget? answer.certified.groundCertificate.surfaceUnit.items
        "lp_certiLean_CertiLean_Tactic_GroundTests_answer___closed__1" =
      some "lp_certiLean_CertiLean_Tactic_GroundTests_answer___closed__1_value" := by
  kernel_rfl

/-- The identifier of each entry of `answerPointers` is the source identifier of a C name whose
pointer global holds the address of a global (`answer_closed_0_pointerTarget`,
`answer_closed_1_pointerTarget`) whose source identifier is the identifier of no entry. -/
theorem answer_pointerTargets :
    ∀ entry ∈ answerPointers, ∃ cName target,
      entry.2 = EmitC.LP64ClightContext.sourceIdentifier cName ∧
        EmitC.ToClight.pointerTarget? answer.certified.groundCertificate.surfaceUnit.items cName =
          some target ∧
        ∀ other ∈ answerPointers, other.2 ≠ EmitC.LP64ClightContext.sourceIdentifier target := by
  intro entry member
  simp only [answerPointers, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · refine ⟨_, _, rfl, answer_closed_0_pointerTarget, ?_⟩
    intro other otherMember same
    simp only [answerPointers, List.mem_cons, List.not_mem_nil, or_false] at otherMember
    rcases otherMember with rfl | rfl <;>
      exact absurd (EmitC.LP64ClightContext.sourceIdentifier_injective same) (by decide)
  · refine ⟨_, _, rfl, answer_closed_1_pointerTarget, ?_⟩
    intro other otherMember same
    simp only [answerPointers, List.mem_cons, List.not_mem_nil, or_false] at otherMember
    rcases otherMember with rfl | rfl <;>
      exact absurd (EmitC.LP64ClightContext.sourceIdentifier_injective same) (by decide)

/-- A word that represents a ground string is the pointer to offset 0 of a valid block:
`GroundRepresents.pointer`, as a string is not a boxed scalar. -/
example {memory : Memory.State} {environment : Global.Environment} {word : Value} {data : String}
    (represents : GroundRepresents memory environment word (.string data)) :
    ∃ target, memory.validBlock target ∧ word = .pointer target (Offset.ofInt 0) :=
  represents.pointer (fun _ h => nomatch h)

/-- The program of `answer.certified.groundCertificate` is its C file alone, so it has the initial
memory of that file. A certificate can also speak about a larger program that contains the file. -/
theorem answer_unit_eq_program :
    answer.certified.groundCertificate.unit = answer.certified.groundCertificate.program := rfl

/--
In the initial memory of the program of `answer.certified.groundCertificate`, for some source address
of each closed term of `answer`, the table `answerPointers` is placed by
`BlockAllocation.identity`, with its pointer blocks as the reserved set: `placed_initialMemory`
with the pointer targets `answer_pointerTargets`.
-/
theorem answer_placed_initialMemory :
    ∃ memory, initialMemory answer.certified.groundCertificate.program = some memory ∧
      ∃ address : Name → SourceAddress,
        (GroundStatics.mk answerPointers address).Placed answer.certified.groundCertificate.program
          ((GroundStatics.mk answerPointers address).PointerBlock
            answer.certified.groundCertificate.program)
          (BlockAllocation.identity memory) memory := by
  obtain ⟨memory, initialized⟩ :=
    EmitC.Program.Certificate.lp64_initialMemory_exists answer.certified.groundCertificate []
      EndToEnd.Config.lp64InlineClosureFacts.header_eq
  rw [answer_unit_eq_program] at initialized
  exact ⟨memory, initialized, GroundStatics.placed_initialMemory _ initialized (by decide)
    answer_pointerTargets⟩

/--
In the initial memory of the program of `answer.certified.groundCertificate`, for some source address
of each closed term of `answer`, the table `answerPointers` is placed by a world at the frontier of
that memory that avoids its pointer blocks, with the pointer blocks as the reserved set, and the
pointer blocks are valid blocks of that memory: `placed_avoids_initialMemory` with the pointer
targets `answer_pointerTargets`.
-/
theorem answer_placed_avoids_initialMemory :
    ∃ memory, initialMemory answer.certified.groundCertificate.program = some memory ∧
      ∃ (address : Name → SourceAddress) (allocation : BlockAllocation),
        (GroundStatics.mk answerPointers address).Placed answer.certified.groundCertificate.program
            ((GroundStatics.mk answerPointers address).PointerBlock
              answer.certified.groundCertificate.program) allocation memory ∧
          (∀ block, (GroundStatics.mk answerPointers address).PointerBlock
              answer.certified.groundCertificate.program block → memory.validBlock block) ∧
          allocation.embedding.Avoids
            ((GroundStatics.mk answerPointers address).PointerBlock
              answer.certified.groundCertificate.program) ∧
          allocation.targetNext = memory.nextBlock := by
  obtain ⟨memory, initialized⟩ :=
    EmitC.Program.Certificate.lp64_initialMemory_exists answer.certified.groundCertificate []
      EndToEnd.Config.lp64InlineClosureFacts.header_eq
  rw [answer_unit_eq_program] at initialized
  obtain ⟨address, allocation, placed, valid, avoids, frontier, -⟩ :=
    GroundStatics.placed_avoids_initialMemory _ initialized (by decide) answer_pointerTargets
  exact ⟨memory, initialized, address, allocation, placed, valid, avoids, frontier⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms answer_placed_initialMemory answer_placed_avoids_initialMemory

/-! ### A source run of `answer` through its reads

Under `Primitives.withGroundStatics` of the table, the body of `answer` has a run that reads a
closed term: the model of a claim with the ground scope is not vacuous for `answer`.
-/

open Lean.Compiler.LCNF (Code Decl)

/-- The internalized declaration of `answer`. -/
abbrev answerDeclaration : Decl .impure :=
  answer.certified.record.internalized.declarations[2]!

/-- The impure LCNF body of `answer`, with the parameter `b.3` (`_uniq.3`): `cases b.3` with the
arm `let _x.4 := answer._closed_0; inc[persistent] _x.4; return _x.4` for `Bool.false` and the
arm `let _x.5 := answer._closed_1; inc[persistent] _x.5; return _x.5` for `Bool.true`. -/
abbrev answerCode : Code .impure :=
  .cases (.mk ``UInt8 (.const `obj []) (uniqFVarId 3) #[
    .ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
      (.let ⟨uniqFVarId 4, .num `_x 4, .const `obj [],
          .fap `CertiLean.Tactic.GroundTests.answer._closed_0 #[]⟩
        (.inc (uniqFVarId 4) 1 false true (.return (uniqFVarId 4)))),
    .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }
      (.let ⟨uniqFVarId 5, .num `_x 5, .const `obj [],
          .fap `CertiLean.Tactic.GroundTests.answer._closed_1 #[]⟩
        (.inc (uniqFVarId 5) 1 false true (.return (uniqFVarId 5))))])

/-- The value of `answerDeclaration` is the body `answerCode`. -/
theorem answerValue_eq : answerDeclaration.value = .code answerCode := by
  kernel_rfl

/--
For every primitives, every source address of the closed terms of `answer` and every `b`, at a
state whose local `_uniq.3` holds the byte of `b` and whose heap holds an uncounted object at the
address of each closed term, the body of `answer` has a run in the model of
`withGroundStatics` of the table `answerPointers`. It returns the address of `answer._closed_1`
if `b` holds and of `answer._closed_0` otherwise.
-/
theorem answer_run (primitives : CertiLean.Runtime.Primitives)
    (address : Name → SourceAddress) (b : Bool) {state : CertiLean.Runtime.State}
    (argument : state.read (uniqFVarId 3) = some (.scalar (.uint8 b.toUInt8)))
    (no : ∃ object, state.heap (address `CertiLean.Tactic.GroundTests.answer._closed_0) =
      some object ∧ object.header.references = .uncounted)
    (yes : ∃ object, state.heap (address `CertiLean.Tactic.GroundTests.answer._closed_1) =
      some object ∧ object.header.references = .uncounted) :
    ∃ finalState, Exec
      (CertiLean.Runtime.model
        (primitives.withGroundStatics (GroundStatics.mk answerPointers address).staticAddress))
      JoinEnv.empty state answerCode
      (.returned (.heap (address (if b then `CertiLean.Tactic.GroundTests.answer._closed_1
        else `CertiLean.Tactic.GroundTests.answer._closed_0))) finalState) := by
  cases b with
  | false =>
      obtain ⟨object, lookup, uncounted⟩ := no
      exact ⟨_, Exec.cases (tag := 0) argument (Runtime.Value.readTag?_uint8 _ _ _) rfl
        (.letStep (.fullApply .nil (GroundStatics.withGroundStatics_read primitives
          (statics := GroundStatics.mk answerPointers address) (List.mem_cons_self ..) lookup
          uncounted))
          (.increment (by simp [CertiLean.Runtime.model, CertiLean.Runtime.State.read,
            CertiLean.Runtime.State.write]; rfl) (.persistent _ _ _ _)
            (.return (by simp [CertiLean.Runtime.model, CertiLean.Runtime.State.read,
              CertiLean.Runtime.State.write]))))⟩
  | true =>
      obtain ⟨object, lookup, uncounted⟩ := yes
      exact ⟨_, Exec.cases (tag := 1) argument (Runtime.Value.readTag?_uint8 _ _ _) rfl
        (.letStep (.fullApply .nil (GroundStatics.withGroundStatics_read primitives
          (statics := GroundStatics.mk answerPointers address)
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)) lookup uncounted))
          (.increment (by simp [CertiLean.Runtime.model, CertiLean.Runtime.State.read,
            CertiLean.Runtime.State.write]; rfl) (.persistent _ _ _ _)
            (.return (by simp [CertiLean.Runtime.model, CertiLean.Runtime.State.read,
              CertiLean.Runtime.State.write]))))⟩

/-- The source addresses `0` of `answer._closed_0` and `1` of `answer._closed_1`. -/
def answerAddress (name : Name) : SourceAddress :=
  if name = `CertiLean.Tactic.GroundTests.answer._closed_0 then 0 else 1

/-- The table `answerPointers` of the closed terms of `answer`, at the addresses `answerAddress`. -/
abbrev answerStatics : GroundStatics :=
  ⟨answerPointers, answerAddress⟩

/-- The entry state of `answer` at `b`: the local `_uniq.3` holds the byte of `b`, and the heap
holds the static strings `"no"` at address 0 and `"yes"` at address 1. -/
def answerState (b : Bool) : CertiLean.Runtime.State where
  locals := fun fvarId =>
    if fvarId.name = (uniqFVarId 3).name then some (.scalar (.uint8 b.toUInt8)) else none
  heap := fun address =>
    if address = 0 then some (.groundString "no")
    else if address = 1 then some (.groundString "yes") else none
  next := 2

/-- The hypotheses of `answer_run` hold at `answerAddress` and `answerState b`: a run of the body of
`answer` from `answerState b` exists in the model of
`withGroundStatics answerStatics.staticAddress`. -/
example (primitives : CertiLean.Runtime.Primitives) (b : Bool) :
    ∃ finalState, Exec
      (CertiLean.Runtime.model (primitives.withGroundStatics answerStatics.staticAddress))
      JoinEnv.empty (answerState b) answerCode
      (.returned (.heap (if b then 1 else 0)) finalState) := by
  have run := answer_run primitives answerAddress b (state := answerState b)
    (by simp [answerState, CertiLean.Runtime.State.read])
    ⟨.groundString "no", by simp [answerState, answerAddress], rfl⟩
    ⟨.groundString "yes", by simp [answerState, answerAddress], rfl⟩
  cases b <;> simpa [answerAddress] using run

/-- `Source.Model.prims` has no step for the closed terms of `answer`. -/
theorem answer_closed_not_prims :
    ∀ entry ∈ answerPointers, ∀ arguments state finalState result,
      ¬ Source.Model.prims.call entry.1 arguments state finalState result := by
  intro entry member arguments state finalState result step
  have notClosed := Source.Model.prims_call_not_closedTermName step
  simp only [answerPointers, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> revert notClosed <;> decide +kernel

/-! ## The arguments of `greet`

`greet` takes a `Nat` (`tobj`), an object parameter, and on every small natural number `n` the
tagged value `lean_box(n)` is an immediate argument of it: `greet_typed` gives its source typing,
and `greet_returns_hello` the run of the Clight function of `greet` from the initial memory of
`greet.certified.program` with the Clight value of that argument
(`EndToEnd.GroundStringInitialRuns.immediates` at `greet_runs`). `greet_keeps_hello` gives that
every Clight run from that memory over the generated runtime over a base whose external calls
preserve the read-only blocks keeps the bytes of the static (`EndToEnd.RunsKeepBytes.generatedRuntime`).
-/

/-- The parameter `_n` of `greet`, of type `tobj`, has the generated type of every tagged argument
`lean_box(n)`. -/
theorem greet_typed (n : Nat) :
    ParametersTyped greet.certified.declaration.params.toList [.tagged n] := by
  have parameterTypes :
      greet.certified.declaration.params.toList.map (·.type) = [.const `tobj []] := by
    kernel_rfl
  obtain ⟨parameter, parameters, typeEq⟩ := List.map_eq_singleton_iff.mp parameterTypes
  rw [parameters]
  exact .cons (.tagged n _ (by rw [typeEq]; rfl)) .nil

/-- `greet` on every small natural number `n`, from the initial memory of `greet.certified.program`
(`EndToEnd.GroundStringInitialRuns.immediates` at `greet_runs`): the call of the Clight function
of `greet` with the tagged value `lean_box(n)` of `n` returns the pointer to a valid block that
holds, in that memory and in the final memory of the call, the bytes of a ground string object of
`"hello"`. -/
theorem greet_returns_hello (n : Nat)
    (fits : n < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (caller : CompCert.V318.Clight.Function)
    (callerLocals : CompCert.V318.ClightSemantics.LocalEnvironment
      (clightModel greet.certified.program (EndToEnd.dispatcher greet.certified.program)))
    (callerTemps : CompCert.V318.ClightSemantics.TempEnvironment
      (clightModel greet.certified.program (EndToEnd.dispatcher greet.certified.program)))
    (continuation : CompCert.V318.ClightSemantics.Continuation
      (clightModel greet.certified.program (EndToEnd.dispatcher greet.certified.program)))
    (temporary : CompCert.V318.Clight.Ident) :
    ∃ memory, initialMemory greet.certified.program.input = some memory ∧
      ∃ (object : EmitC.ToClight.StringObject) (block : Block), object.isGround = true ∧
        object.data = "hello" ∧ memory.validBlock block ∧
        Global.BytesReadback memory block object.bytes ∧
        ∃ finalMemory traces,
          CompCert.V318.ClightSemantics.Steps
            (clightModel greet.certified.program (EndToEnd.dispatcher greet.certified.program))
            (Laws.Clight1FunctionEntry greet.certified.program
              (EndToEnd.dispatcher greet.certified.program))
            (.calling (.internal greet.certified.function) [.long (taggedWord n)]
              (.call (some temporary) caller callerLocals callerTemps continuation) memory)
            traces
            (.executing caller .skip continuation callerLocals
              (callerTemps.set temporary (.pointer block Offset.zero)) finalMemory) ∧
          Global.BytesReadback finalMemory block object.bytes := by
  obtain ⟨_, ready⟩ := greet.certified.ready.toCalleeEntryReady.parametersReady
    (EndToEnd.Closing.Input.nonvoid_of_nonvoidCheck (by kernel_rfl))
  obtain ⟨memory, initialized, entry, -, -, string, stringMember, -, object, block, ground, data,
    valid, readback, finalMemory, traces, steps, kept⟩ :=
    greet_runs.immediates ready (arguments := [.tagged n])
      (by simpa [Source.Claim.Immediate.Fits] using fits) (greet_typed n) caller callerLocals
      callerTemps continuation temporary
  simp only [List.mem_singleton, Prod.mk.injEq] at stringMember
  rw [stringMember.2] at data
  exact ⟨memory, initialized, object, block, ground, data, valid, readback, finalMemory, traces,
    steps, kept⟩

/-- Every Clight run of `greet.certified.program` from its initial memory, over the generated runtime
over a base `base` whose external calls preserve the read-only blocks (with the empty interface,
`EndToEnd.preservesReadOnlyBlocks_empty`, the runtime `EndToEnd.dispatcher`), ends in a memory whose
block of the static of `greet` holds the bytes of a ground string object of `"hello"`
(`EndToEnd.RunsKeepBytes.generatedRuntime` at `greet_runs`). -/
theorem greet_keeps_hello {base : CompCert.V318.Concrete.Runtime.Interface}
    (preserves : base.PreservesReadOnlyBlocks) (ids : EmitC.ProjectionHeaderClight.Identifiers) :
    ∃ memory, initialMemory greet.certified.program.input = some memory ∧
      ∃ (object : EmitC.ToClight.StringObject) (block : Block), object.isGround = true ∧
        object.data = "hello" ∧
        ∀ (source target : CompCert.V318.ClightSemantics.State
            (clightModel greet.certified.program (GeneratedRuntime base greet.certified.program ids)))
          (traces : List (clightModel greet.certified.program
            (GeneratedRuntime base greet.certified.program ids)).Trace),
          source.memory = memory →
          CompCert.V318.ClightSemantics.Steps
            (clightModel greet.certified.program (GeneratedRuntime base greet.certified.program ids))
            (Laws.Clight1FunctionEntry greet.certified.program
              (GeneratedRuntime base greet.certified.program ids))
            source traces target →
          Global.BytesReadback target.memory block object.bytes := by
  obtain ⟨memory, initialized, _, _, _, ⟨-, -, -, -, -, values, -⟩, entry, member, -, -⟩ :=
    greet_runs
  obtain ⟨string, stringMember, -, -, object, ground, data, -, -, keep⟩ := values entry member
  simp only [List.mem_singleton, Prod.mk.injEq] at stringMember
  rw [stringMember.2] at data
  exact ⟨memory, initialized, object, _, ground, data,
    fun _ _ _ memory_eq steps => keep.generatedRuntime preserves _ ids memory_eq steps⟩

end CertiLean.Tactic.GroundTests
