/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Runtime.Includes

/-!
# The fixed runtime of the closed theorems

`dispatcher program` is the external-call interface of the closed end-to-end
theorems: the five data runtime layers of `DataRuntime` (constructor
allocation and object setters, scalar boxing, `lean_is_scalar`, the scalar
setters, and the reference-count calls `lean_inc`, `lean_inc_ref`,
`lean_inc_n`, `lean_inc_ref_n` and `lean_dec_ref_cold`) over the closure
layer (`lean_alloc_closure`, `lean_closure_set`) over
`Runtime.Interface.empty`, the interface without external calls.

`externalCall_dispatcher_iff` lists its calls: a call of the dispatcher is a
rule of one of the six layers. `dispatcherName_of_externalCall`: every call of
the dispatcher at an `EF_external` function is at one whose C name starts with
`lean_` and is not `lean_internal_panic_unreachable` (`DispatcherName`), so the
dispatcher has no call of `lean_internal_panic_unreachable`
(`not_externalCall_dispatcher_unreachable`) or of a function of a compiled Lean
module (`not_externalCall_dispatcher_of_startsWith`). The calls of the five layers
below the reference-count layer are at a `NonReleaseName`, outside the
release calls (`closure_nonReleaseName`, `constructor_nonReleaseName`,
`scalarBoxing_nonReleaseName`, `isScalar_nonReleaseName`,
`scalarSet_nonReleaseName`; used by `Contract.Runtime.ReleaseFunctional`).
The dispatcher is the generated runtime over the empty interface
(`dispatcher_eq_generatedRuntime`), so its payload calls are functional
(`externalsFunctional_dispatcher`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Interface

/-- The interface without external calls; its trace type is `Unit`. -/
def empty : Interface where
  Trace := Unit
  emptyTrace := ()
  externalCall _ _ _ _ _ _ := False

end CertiLean.CompCert.V318.Concrete.Runtime.Interface

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/--
The projection-helper identifiers of the dispatcher, all `1`. The object
setter `lean_ctor_set` stores through a pointer to the structure that
`objectComposite` names.
-/
def dispatcherIds : ProjectionHeaderClight.Identifiers :=
  ⟨⟨.one, .one, .one, .one, .one, .one⟩, .one, .one, .one, .one, .one, .one, .one, .one,
    .one, .one, .one, .one, .one, .one, .one, .one⟩

/-- The base of the data layers of the dispatcher: the closure layer over the empty interface. -/
abbrev dispatcherBase : Runtime.Interface :=
  ClosureRuntimeLayer.extend Runtime.Interface.empty

/--
The runtime of the closed theorems: the data runtime layers over the closure layer over the empty
interface.
-/
def dispatcher (program : CheckedProgram) : Runtime.Interface :=
  DataRuntime dispatcherBase program dispatcherIds

/-- The dispatcher is the generated runtime `GeneratedRuntime` over the empty interface. -/
theorem dispatcher_eq_generatedRuntime (program : CheckedProgram) :
    dispatcher program = GeneratedRuntime Runtime.Interface.empty program dispatcherIds :=
  rfl

/-- The empty interface has no transition for a payload of the generated runtime. -/
theorem excludesOn_empty : GeneratedRuntime.ExcludesOn Runtime.Interface.empty :=
  ⟨fun _ call => call⟩

/-- **The payload calls of the dispatcher are functional.** In
`clightModel program' (dispatcher program)`, two calls of an external function of
`GeneratedRuntime.Payload` on the same arguments and memory have the same trace, result and final
memory: the `ExternalsFunctional` premise of total correctness (a runtime-model fact, no compilation claim). -/
theorem externalsFunctional_dispatcher (program' program : CheckedProgram) :
    ClightSemantics.ExternalsFunctional (clightModel program' (dispatcher program))
      GeneratedRuntime.Payload :=
  GeneratedRuntime.externalsFunctional excludesOn_empty

/-- Every rule of the five data layers is a call of the dispatcher. -/
theorem dataRuntimeIncludes_dispatcher (program : CheckedProgram) :
    DataRuntimeIncludes (dispatcher program) program dispatcherIds :=
  DataRuntimeIncludes.dataRuntime _ _ _

/-- Every closure rule (`lean_alloc_closure`, `lean_closure_set`) is a call of the dispatcher. -/
theorem closureRuntimeIncludes_dispatcher (program : CheckedProgram) :
    ClosureRuntimeLayer.Includes (dispatcher program) :=
  ClosureRuntimeLayer.includes_generatedRuntime _ _ _

/--
A call of the dispatcher is a rule of exactly the layers it stacks: a
closure allocation or closure setter, a constructor allocation or object
setter, a scalar boxing, a `lean_is_scalar` test, a scalar setter, or a
reference-count call (an increment or `lean_dec_ref_cold`), each with the
transition its layer's `Call` relation gives.
-/
theorem externalCall_dispatcher_iff
    {program : CheckedProgram}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : Unit}
    {result : Value} :
    (dispatcher program).externalCall external arguments memory trace result
        finalMemory ↔
      ClosureRuntimeLayer.Call Runtime.Interface.empty external arguments memory trace
          result finalMemory ∨
        ConstructorRuntimeLayer.Call dispatcherBase program
          dispatcherIds external arguments memory trace result finalMemory ∨
        ScalarBoxingRuntimeLayer.Call
          (ConstructorRuntimeLayer.extend dispatcherBase program
            dispatcherIds)
          external arguments memory trace result finalMemory ∨
        IsScalarRuntimeLayer.Call
          (ScalarBoxingRuntimeLayer.extend
            (ConstructorRuntimeLayer.extend dispatcherBase program
              dispatcherIds))
          external arguments memory trace result finalMemory ∨
        ScalarSetRuntimeLayer.Call
          (IsScalarRuntimeLayer.extend
            (ScalarBoxingRuntimeLayer.extend
              (ConstructorRuntimeLayer.extend dispatcherBase program
                dispatcherIds)))
          program external arguments memory trace result finalMemory ∨
        RefCountRuntimeLayer.Call
          (ScalarSetRuntimeLayer.extend
            (IsScalarRuntimeLayer.extend
              (ScalarBoxingRuntimeLayer.extend
                (ConstructorRuntimeLayer.extend dispatcherBase program
                  dispatcherIds)))
            program)
          external arguments memory trace result finalMemory := by
  show (((((False ∨ _) ∨ _) ∨ _) ∨ _) ∨ _) ∨ _ ↔ _
  simp only [false_or, or_assoc]

/-- A C name of a function of the Lean runtime that the dispatcher implements: it starts with
`lean_` and is not `lean_internal_panic_unreachable`. Every call of the dispatcher at an
`EF_external` function is at a function of such a name (`dispatcherName_of_externalCall`). -/
def DispatcherName (name : String) : Prop :=
  name.startsWith "lean_" = true ∧ name ≠ "lean_internal_panic_unreachable"

/-- A `DispatcherName` outside `lean_dec`, `lean_dec_ref` and `lean_dec_ref_known`, the release calls of the
reference-count layer (`RefCountRuntimeLayer.Call.taggedDec`, `RefCountRuntimeLayer.Call.heapDec`):
every call at an `EF_external` function of the closure, constructor, scalar boxing,
`lean_is_scalar` and scalar setter layers is at such a name (`closure_nonReleaseName`,
`constructor_nonReleaseName`, `scalarBoxing_nonReleaseName`, `isScalar_nonReleaseName`,
`scalarSet_nonReleaseName`). -/
def NonReleaseName (name : String) : Prop :=
  DispatcherName name ∧ name ≠ "lean_dec" ∧ name ≠ "lean_dec_ref" ∧ name ≠ "lean_dec_ref_known"

section Names

variable {base : Runtime.Interface} {program : CheckedProgram}
  {external : Clight.ExternalFunction} {arguments : List Value}
  {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
  {name : String} {signature : Clight.Signature}

set_option hygiene false in
/-- Close a goal `DispatcherName name` or `NonReleaseName name` for a case of a layer's call whose
external function is the hypothesis `named : external = .external name signature`: unfold the
layer's external functions (`distinct_externals`), then substitute the name (one name, or one of
two). -/
local macro "dispatcher_name" : tactic =>
  `(tactic| distinct_externals <;>
    first
      | (obtain ⟨rfl, -⟩ := named; simp [NonReleaseName, DispatcherName]; done)
      | (obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := (‹name = _ ∧ _ ∨ name = _ ∧ _›) <;>
          simp [NonReleaseName, DispatcherName]))

/-- Every call of the closure layer at an `EF_external` function is at a `NonReleaseName`
(`lean_alloc_closure`, `lean_closure_set`). -/
theorem closure_nonReleaseName (named : external = .external name signature)
    (call : ClosureRuntimeLayer.Call base external arguments memory trace result
      finalMemory) : NonReleaseName name := by
  cases call <;> dispatcher_name

/-- Every call of the constructor layer at an `EF_external` function is at a `NonReleaseName`
(`lean_alloc_ctor`, `lean_ctor_set`). -/
theorem constructor_nonReleaseName {ids : ProjectionHeaderClight.Identifiers}
    (named : external = .external name signature)
    (call : ConstructorRuntimeLayer.Call base program ids external arguments
      memory trace result finalMemory) : NonReleaseName name := by
  cases call <;> dispatcher_name

/-- Every call of the scalar boxing layer at an `EF_external` function is at a `NonReleaseName`
(`lean_box_uint32` and the allocating boxings). -/
theorem scalarBoxing_nonReleaseName (named : external = .external name signature)
    (call : ScalarBoxingRuntimeLayer.Call base external arguments memory trace
      result finalMemory) : NonReleaseName name := by
  cases call
  · dispatcher_name
  · cases ‹AllocatingBoxedScalar› <;> dispatcher_name

/-- Every call of the `lean_is_scalar` layer at an `EF_external` function is at a
`NonReleaseName`. -/
theorem isScalar_nonReleaseName (named : external = .external name signature)
    (call : IsScalarRuntimeLayer.Call base external arguments memory trace
      result finalMemory) : NonReleaseName name := by
  cases call <;> dispatcher_name

/-- Every call of the scalar setter layer at an `EF_external` function is at a
`NonReleaseName`. -/
theorem scalarSet_nonReleaseName (named : external = .external name signature)
    (call : ScalarSetRuntimeLayer.Call base program external arguments memory
      trace result finalMemory) : NonReleaseName name := by
  cases call
  · cases ‹Correspondence.ScalarFieldType› <;> dispatcher_name
  all_goals dispatcher_name

private theorem refCount_dispatcherName (named : external = .external name signature)
    (call : RefCountRuntimeLayer.Call base external arguments memory trace
      result finalMemory) : DispatcherName name := by
  cases call <;> dispatcher_name

end Names

/-- A named external call of the generated runtime either comes from its base unchanged or has a
dispatcher name, for any choice of projection identifiers. -/
theorem baseCall_or_dispatcherName {base : Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {name : String} {signature : Clight.Signature}
    {arguments : List Value} {memory finalMemory : Memory.State} {trace : base.Trace}
    {result : Value} (call : (GeneratedRuntime base program ids).externalCall
      (.external name signature) arguments memory trace result finalMemory) :
    base.externalCall (.external name signature) arguments memory trace result finalMemory ∨
      DispatcherName name := by
  rcases call with (((((baseCall | closure) | constructor) | boxing) | scalar) | setter) | count
  · exact Or.inl baseCall
  · exact Or.inr (closure_nonReleaseName rfl closure).1
  · exact Or.inr (constructor_nonReleaseName rfl constructor).1
  · exact Or.inr (scalarBoxing_nonReleaseName rfl boxing).1
  · exact Or.inr (isScalar_nonReleaseName rfl scalar).1
  · exact Or.inr (scalarSet_nonReleaseName rfl setter).1
  · exact Or.inr (refCount_dispatcherName rfl count)

/-- **The dispatcher calls only runtime functions by name**: every call of `dispatcher program`
at an `EF_external` function is at a function whose C name starts with `lean_` and is not
`lean_internal_panic_unreachable`, by cases on the closure layer and the five data layers over
it (`baseCall_or_dispatcherName` over `Runtime.Interface.empty`, which has no call). -/
theorem dispatcherName_of_externalCall {program : CheckedProgram} {name : String}
    {signature : Clight.Signature} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : Unit} {result : Value}
    (call : (dispatcher program).externalCall (.external name signature) arguments memory
      trace result finalMemory) : DispatcherName name := by
  exact (baseCall_or_dispatcherName (base := Runtime.Interface.empty) call).resolve_left id

/-- The dispatcher has no call at an `EF_external` function whose C name does not start with
`lean_`, such as a function `lp_...` of a compiled Lean module. -/
theorem not_externalCall_dispatcher_of_startsWith {program : CheckedProgram} {name : String}
    {signature : Clight.Signature} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : Unit} {result : Value}
    (fresh : name.startsWith "lean_" = false) :
    ¬ (dispatcher program).externalCall (.external name signature) arguments memory trace
      result finalMemory := fun call => by
  have runtime := (dispatcherName_of_externalCall call).1
  rw [fresh] at runtime
  exact Bool.false_ne_true runtime

/--
The dispatcher has no call of `lean_internal_panic_unreachable`: no external
function carrying that emitted name has a transition, for any arguments,
memory, trace or result (`dispatcherName_of_externalCall`).
-/
theorem not_externalCall_dispatcher_unreachable
    {program : CheckedProgram}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : Unit}
    {result : Value}
    (named :
      NamedExternal LP64ClightContext.context
        "lean_internal_panic_unreachable" external) :
    ¬ (dispatcher program).externalCall external arguments memory trace result
        finalMemory := by
  obtain ⟨signature, rfl⟩ := named
  intro call
  have unfolded :
      ToClight.externalFunction LP64ClightContext.context "lean_internal_panic_unreachable"
          signature =
        .external "lean_internal_panic_unreachable" signature := by
    simp [ToClight.externalFunction_eq]
  rw [unfolded] at call
  exact (dispatcherName_of_externalCall call).2 rfl

/-! ## The entry state of a `Bool` and a `UInt8` parameter -/

/-- The source state at the entry of `FlipLoop.flipLoop` and `JoinLit.joinLit`: the parameter `b`
(`uniqFVarId 1`) holds the byte of the Boolean `b`, the parameter `x` (`uniqFVarId 2`) holds `x`,
and the heap is empty. -/
def boolByteEntryState (b : Bool) (x : UInt8) : CertiLean.Runtime.State :=
  (CertiLean.Runtime.State.empty.write (uniqFVarId 1)
      (.scalar (.uint8 b.toUInt8))).write (uniqFVarId 2) (.scalar (.uint8 x))

/-- The entry state binds the parameter `b` (`uniqFVarId 1`) to the byte `b.toUInt8` of the
Boolean `b`. -/
theorem boolByteEntryState_read_b {b : Bool} {x : UInt8} :
    (boolByteEntryState b x).read (uniqFVarId 1) = some (.scalar (.uint8 b.toUInt8)) := by
  simp [boolByteEntryState, CertiLean.Runtime.State.write,
    CertiLean.Runtime.State.read]

/-- The entry state binds the parameter `x` (`uniqFVarId 2`) to the byte `x`. -/
theorem boolByteEntryState_read_x {b : Bool} {x : UInt8} :
    (boolByteEntryState b x).read (uniqFVarId 2) = some (.scalar (.uint8 x)) := by
  simp [boolByteEntryState, CertiLean.Runtime.State.write,
    CertiLean.Runtime.State.read]

end CertiLean.EndToEnd
