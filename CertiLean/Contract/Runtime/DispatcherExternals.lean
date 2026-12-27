/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Runtime.ReleaseFunctional

import all Init.Data.String.Pattern.Memcmp
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice.Pattern
import all Init.Data.String.TakeDrop

/-!
# The external functions of a total correctness claim at the dispatcher

A body at the dispatcher (`EndToEnd.dispatcher`) may call three kinds of external functions whose
calls are functional there, the `ExternalsFunctional` premise of total correctness
(`Tactic.Header.totalCorrect_of_computes_calledExternalsCheck`):

* the payload of the generated runtime (`GeneratedRuntime.Payload`,
  `externalsFunctional_dispatcher`);
* the release calls `lean_dec`, `lean_dec_ref` and `lean_dec_ref_known` (`ReleaseExternal`,
  `externalsFunctional_dispatcher_release`);
* the big-number functions of `lean.h` (`BignumExternal`: an `EF_external` function whose C name
  starts with `lean_nat_big_`, `lean_int_big_` or `lean_big_` or ends with `_of_big_nat` or
  `_of_big_int`, `bignumName`), such as the slow path `lean_big_size_t_to_int` of
  `lean_nat_to_int`, `lean_int_big_eq` of `lean_int_dec_eq`, `lean_uint64_of_big_nat` of
  `lean_uint64_of_nat` and `lean_int8_of_big_int` of `lean_int8_of_nat`. No layer
  of the dispatcher has a rule for them (`bignumName_eq_false_of_externalCall`, by cases on the six
  layers, `externalCall_dispatcher_iff`), so the dispatcher has no call of them
  (`not_externalCall_dispatcher_of_bignum`) and they are functional there for want of a call
  (`externalsFunctional_dispatcher_bignum`). A run that reaches such a call is stuck at the
  dispatcher; a `Computes` theorem of a function that calls one in a branch is about the arguments
  that do not take that branch (`Tactic.Header.NatToInt.computes_natToInt_small`).

`externalsFunctional_dispatcher_payloadReleaseBignum` joins the three. `dispatcherExternals` lists
the payload and release externals of the LP64 context that the call route at the dispatcher allows
(`Tactic.Certify.Calls.layeredTotal`), and `functional_of_mem_dispatcherAllowed` gives the premise
for that list followed by big-number externals that `bignumExternal` accepts.
`dispatcher_taggedDec` is the call of `lean_dec` on a tagged scalar at the dispatcher, the premise
`hcall` of `Runtime.Header.Inline.CallsReturn.external` (`RefCountRuntimeLayer.Call.taggedDec`).

Proof scope: facts of the runtime model, no claim about a source function.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- Whether `name` is the C name of a big-number function of `lean.h`: it starts with
`lean_nat_big_`, `lean_int_big_` or `lean_big_`, or it ends with `_of_big_nat`
(`lean_uint8_of_big_nat` to `lean_usize_of_big_nat`, `lean.h` lines 2251, 2289, 2326, 2364 and
2442) or with `_of_big_int` (`lean_int8_of_big_int` to `lean_isize_of_big_int`, lines 2499, 2640,
2780, 2920 and 3062) (a definition of the runtime model, no compilation claim). -/
def bignumName (name : String) : Bool :=
  name.startsWith "lean_nat_big_" || name.startsWith "lean_int_big_" ||
    name.startsWith "lean_big_" || name.endsWith "_of_big_nat" || name.endsWith "_of_big_int"

section Names

variable {base : Runtime.Interface} {program : CheckedProgram}
  {external : Clight.ExternalFunction} {arguments : List Value}
  {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
  {name : String} {signature : Clight.Signature}

set_option hygiene false in
/-- Close a goal `bignumName name = false` for a case of a layer's call whose external function is
the hypothesis `named : external = .external name signature`: unfold the layer's external
functions (`distinct_externals`), then substitute the name (one name, or one of two) and evaluate
`bignumName` on it in the kernel. -/
local macro "bignum_name" : tactic =>
  `(tactic| distinct_externals <;>
    first
      | (obtain ⟨rfl, -⟩ := named; decide +kernel)
      | (obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := (‹name = _ ∧ _ ∨ name = _ ∧ _›) <;>
          decide +kernel))

private theorem closure_bignumName (named : external = .external name signature)
    (call : ClosureRuntimeLayer.Call base external arguments memory trace result
      finalMemory) : bignumName name = false := by
  cases call <;> bignum_name

private theorem constructor_bignumName {ids : ProjectionHeaderClight.Identifiers}
    (named : external = .external name signature)
    (call : ConstructorRuntimeLayer.Call base program ids external arguments
      memory trace result finalMemory) : bignumName name = false := by
  cases call <;> bignum_name

private theorem scalarBoxing_bignumName (named : external = .external name signature)
    (call : ScalarBoxingRuntimeLayer.Call base external arguments memory trace
      result finalMemory) : bignumName name = false := by
  cases call
  · bignum_name
  · cases ‹AllocatingBoxedScalar› <;> bignum_name

private theorem isScalar_bignumName (named : external = .external name signature)
    (call : IsScalarRuntimeLayer.Call base external arguments memory trace
      result finalMemory) : bignumName name = false := by
  cases call <;> bignum_name

private theorem scalarSet_bignumName (named : external = .external name signature)
    (call : ScalarSetRuntimeLayer.Call base program external arguments memory
      trace result finalMemory) : bignumName name = false := by
  cases call
  · cases ‹Correspondence.ScalarFieldType› <;> bignum_name
  all_goals bignum_name

private theorem refCount_bignumName (named : external = .external name signature)
    (call : RefCountRuntimeLayer.Call base external arguments memory trace
      result finalMemory) : bignumName name = false := by
  cases call <;> bignum_name

end Names

/-- **The dispatcher calls no big-number function**: every call of `dispatcher program` at an
`EF_external` function is at a function whose C name is not a `bignumName`, by cases on the six
data layers over the closure layer (`externalCall_dispatcher_iff`). -/
theorem bignumName_eq_false_of_externalCall {program : CheckedProgram} {name : String}
    {signature : Clight.Signature} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : Unit} {result : Value}
    (call : (dispatcher program).externalCall (.external name signature) arguments memory
      trace result finalMemory) : bignumName name = false := by
  rcases externalCall_dispatcher_iff.mp call with call | call | call | call | call | call
  · exact closure_bignumName rfl call
  · exact constructor_bignumName rfl call
  · exact scalarBoxing_bignumName rfl call
  · exact isScalar_bignumName rfl call
  · exact scalarSet_bignumName rfl call
  · exact refCount_bignumName rfl call

/-- An `EF_external` function whose C name is a `bignumName`, a big-number function of `lean.h`
(a definition of the runtime model, no compilation claim). -/
def BignumExternal (external : Clight.ExternalFunction) : Prop :=
  ∃ name signature, external = .external name signature ∧ bignumName name = true

/-- The Boolean test of `BignumExternal`: an `EF_external` function with a `bignumName`. -/
def bignumExternal : Clight.ExternalFunction → Bool
  | .external name _ => bignumName name
  | _ => false

/-- An external function that `bignumExternal` accepts is a `BignumExternal`. -/
theorem bignumExternal_of_eq_true {external : Clight.ExternalFunction}
    (accepted : bignumExternal external = true) : BignumExternal external := by
  unfold bignumExternal at accepted
  split at accepted
  · exact ⟨_, _, rfl, accepted⟩
  · cases accepted

/-- The dispatcher has no call at a big-number external of `lean.h`, for any arguments, memory,
trace or result (`bignumName_eq_false_of_externalCall`). -/
theorem not_externalCall_dispatcher_of_bignum {program : CheckedProgram}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : Unit} {result : Value}
    (bignum : BignumExternal external) :
    ¬ (dispatcher program).externalCall external arguments memory trace result
      finalMemory := by
  obtain ⟨name, signature, rfl, big⟩ := bignum
  intro call
  rw [bignumName_eq_false_of_externalCall call] at big
  exact Bool.false_ne_true big

/-- **The big-number calls of the dispatcher are functional**, for want of a call: in
`clightModel program' (dispatcher program)` a `BignumExternal` has no call
(`not_externalCall_dispatcher_of_bignum`; a runtime-model fact, no compilation claim). -/
theorem externalsFunctional_dispatcher_bignum (program' program : CheckedProgram) :
    ClightSemantics.ExternalsFunctional (clightModel program' (dispatcher program))
      BignumExternal := fun bignum h _ =>
  absurd h (not_externalCall_dispatcher_of_bignum bignum)

/-- **The payload, release and big-number calls of the dispatcher are functional.** In
`clightModel program' (dispatcher program)`, two calls of an external function of
`GeneratedRuntime.Payload`, of `lean_dec`, `lean_dec_ref` or `lean_dec_ref_known` (`ReleaseExternal`) or of a big-number
function of `lean.h` (`BignumExternal`, which has none) on the same arguments and memory have the
same trace, result and final memory (a runtime-model fact, no compilation claim). -/
theorem externalsFunctional_dispatcher_payloadReleaseBignum (program' program : CheckedProgram) :
    ClightSemantics.ExternalsFunctional (clightModel program' (dispatcher program))
      fun external => GeneratedRuntime.Payload external ∨ ReleaseExternal external ∨
        BignumExternal external := by
  intro _ _ _ _ _ _ _ _ _ external h h'
  rcases external with payload | release | bignum
  · exact externalsFunctional_dispatcher_payloadRelease program' program (.inl payload) h h'
  · exact externalsFunctional_dispatcher_payloadRelease program' program (.inr release) h h'
  · exact externalsFunctional_dispatcher_bignum program' program bignum h h'

/-- The payload and release externals of the LP64 context that a total correctness claim at the
dispatcher may call (`Tactic.Certify.Calls.layeredTotal`): the reference-count calls `lean_inc`,
`lean_inc_ref`, `lean_inc_n`, `lean_inc_ref_n`, `lean_dec_ref_cold` and `lean_del_object`, the
constructor allocation and setter, the adapted `lean_is_scalar`, the `uint32_t` boxing, and the
release calls `lean_dec`, `lean_dec_ref` and `lean_dec_ref_known`. -/
def dispatcherExternals : List Clight.ExternalFunction :=
  [RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc",
    RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc_ref",
    RefCountRuntimeLayer.countedExternal LP64ClightContext.context "lean_inc_n",
    RefCountRuntimeLayer.countedExternal LP64ClightContext.context "lean_inc_ref_n",
    RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec_ref_cold",
    RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_del_object",
    ConstructorAllocation.external LP64ClightContext.context,
    ObjectSet.setterExternal LP64ClightContext.context,
    AdaptedHeader.isScalar,
    ScalarBoxing.boxExternal LP64ClightContext.context .uint32,
    RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec",
    RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec_ref",
    RefCountRuntimeLayer.knownExternal LP64ClightContext.context]

/-- Every member of `dispatcherExternals` is a payload or a release call. -/
theorem payloadRelease_of_mem_dispatcherExternals :
    ∀ external ∈ dispatcherExternals,
      GeneratedRuntime.Payload external ∨ ReleaseExternal external := by
  intro external member
  simp only [dispatcherExternals, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [GeneratedRuntime.Payload, RefCountRuntimeLayer.Payload, ReleaseExternal]

/-- **The premise `allowedFunctional` at the dispatcher's externals and big-number externals.**
Every member of `dispatcherExternals ++ bignums`, where `bignumExternal` accepts every member of
`bignums`, is a payload, a release call or a big-number external of `lean.h`. -/
theorem functional_of_mem_dispatcherAllowed {bignums : List Clight.ExternalFunction}
    (check : bignums.all bignumExternal = true) :
    ∀ external ∈ dispatcherExternals ++ bignums,
      GeneratedRuntime.Payload external ∨ ReleaseExternal external ∨
        BignumExternal external := by
  intro external member
  rcases List.mem_append.mp member with member | member
  · rcases payloadRelease_of_mem_dispatcherExternals external member with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr (bignumExternal_of_eq_true (List.all_eq_true.mp check external member)))

/-- **`lean_dec` on a tagged scalar at the dispatcher.** From every memory, the call of `lean_dec`
on `lean_box n` (`taggedWord n`, an odd word) has a transition of the dispatcher that returns no
value and leaves the memory unchanged (`RefCountRuntimeLayer.Call.taggedDec`, which the dispatcher
stacks, `dataRuntimeIncludes_dispatcher`): the premise `hcall` of
`Runtime.Header.Inline.CallsReturn.external` at `lean_dec`, for every program and every `n`. -/
theorem dispatcher_taggedDec (program : CheckedProgram) (n : Nat) (memory : Memory.State) :
    ∃ trace callMemory, memory.PreservesExistingBlocks callMemory ∧
      (clightModel program (dispatcher program)).externalCall
        (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec")
        [.long (taggedWord n)] memory trace .undefined callMemory :=
  ⟨_, memory, Memory.State.PreservesExistingBlocks.refl memory,
    (dataRuntimeIncludes_dispatcher program).refCount.call
      (.taggedDec (IsScalarRuntimeLayer.taggedWord_odd n))⟩

end CertiLean.EndToEnd
