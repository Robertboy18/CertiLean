/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureReached

/-!
# Closure claims at scalar arguments

At every source state reached from the initial memory by emitted closure placements and
constructor objects (`ClosureEntryReached`, a restricted class of construction histories with no
reference-count increment and no call of other emitted code), arguments that name no heap object
meet `ArgumentsReady`. So the closure-owned and spine claims at reached
memories need no premise on the heap of the caller at such arguments
(`ClosureReachedRun.of_scalars`): their runs follow from the tag, sharing, spine and typing
premises alone. A claim whose selector keeps no parameter has no kept argument, so it is stated
without the premise `ArgumentsReady` (`ModuleEntryClosureOwnedUnkeptRefines`,
`ModuleEntryClosureSpinesUnkeptRefines`, by `ModuleEntryClosureOwnedReachedRefines.unkept` and
`ModuleEntryClosureSpinesReachedRefines.unkept`).
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **The frontier of a reached state.** The source frontier of every source state reached by
emitted closure placements and constructor objects (`ClosureEntryReached`) is the source frontier of
its world. For every program and code map. -/
theorem ClosureEntryReached.next_eq {program : CheckedProgram}
    {code : Name → Value} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (reached : ClosureEntryReached program code allocation state memory) :
    state.next = allocation.sourceNext := by
  induction reached with
  | initial => rfl
  | place _ _ _ _ _ _ _ _ _ next =>
      simp only [CertiLean.Runtime.State.allocateClosure, CertiLean.Runtime.State.allocate,
        BlockAllocation.extend, next]
  | construct _ _ _ _ _ _ _ next =>
      simp only [CertiLean.Runtime.State.allocateConstructor, CertiLean.Runtime.State.allocate,
        BlockAllocation.extend, next]

/-- **Closure fields of reached states are below the frontier.** Every heap address that a fixed
argument of an object of a reached source state names is below the frontier of that state
(`State.FieldsBelowNext`): the initial source state has no objects, and each emitted closure
placement stores arguments related to values allocated below the frontier of its world. For every
program and code map. -/
theorem ClosureEntryReached.fieldsBelowNext {program : CheckedProgram}
    {code : Name → Value} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (reached : ClosureEntryReached program code allocation state memory) :
    state.FieldsBelowNext := by
  induction reached with
  | @initial memory address allocation objects _ world =>
      intro holder _ object lookup _
      simp only [GroundStatics.initialSourceOf] at lookup
      split at lookup
      · next below =>
          obtain ⟨_, member, _⟩ := world.2.2.2.2.2.2 holder below
          cases member
      · cases lookup
  | @place allocation state _ _ _ function arity fixedArgs targets _ _ reached _ _ _ lengths
      related _ _ _ ih =>
      intro holder address object lookup named
      have next : state.next = allocation.sourceNext := reached.next_eq
      simp only [CertiLean.Runtime.State.allocateClosure, CertiLean.Runtime.State.allocate]
        at lookup ⊢
      by_cases fresh : holder = state.next
      · subst fresh
        simp only [CertiLean.Runtime.Heap.insert_self, Option.some.injEq] at lookup
        subst lookup
        simp only [CertiLean.Runtime.HeapObject.initialClosure,
          CertiLean.Runtime.Payload.refsTo] at named
        obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp (List.count_pos_iff.mp named)
        have inBounds : index < targets.length := by
          rw [lengths]; exact (List.getElem?_eq_some_iff.mp atIndex).1
        have below := (related index _ _ atIndex (List.getElem?_eq_getElem inBounds)).allocated
        simp only [ValueAllocatedBelow] at below
        have belowNext : address < state.next := by rw [next]; exact below
        exact Nat.lt_succ_of_lt belowNext
      · simp only [CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh] at lookup
        exact Nat.lt_succ_of_lt (ih lookup named)
  | @construct allocation state _ _ info fields targets reached _ _ lengths related _ _ ih =>
      intro holder address object lookup named
      have next : state.next = allocation.sourceNext := reached.next_eq
      simp only [CertiLean.Runtime.State.allocateConstructor, CertiLean.Runtime.State.allocate]
        at lookup ⊢
      by_cases fresh : holder = state.next
      · subst fresh
        simp only [CertiLean.Runtime.Heap.insert_self, Option.some.injEq] at lookup
        subst lookup
        simp only [CertiLean.Runtime.HeapObject.initialConstructor,
          CertiLean.Runtime.Payload.refsTo] at named
        obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp (List.count_pos_iff.mp named)
        have inBounds : index < targets.length := by
          rw [lengths]; exact (List.getElem?_eq_some_iff.mp atIndex).1
        have below := (related index _ _ atIndex (List.getElem?_eq_getElem inBounds)).allocated
        simp only [ValueAllocatedBelow] at below
        have belowNext : address < state.next := by rw [next]; exact below
        exact Nat.lt_succ_of_lt belowNext
      · simp only [CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh] at lookup
        exact Nat.lt_succ_of_lt (ih lookup named)

/-- **Scalar arguments are ready at reached states.** Arguments of which none names a heap object
meet `ArgumentsReady` at every source state reached by emitted closure placements and constructor
objects, for both values of `closures`. For every program and code map. -/
theorem ClosureEntryReached.argumentsReady_of_scalars {program : CheckedProgram}
    {code : Name → Value} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {arguments : List CertiLean.Runtime.Value} {closures : Bool}
    (reached : ClosureEntryReached program code allocation state memory)
    (scalars : ∀ value ∈ arguments, ∀ address, value ≠ .heap address) :
    CertiLean.Runtime.ArgumentsReady arguments state closures := by
  obtain ⟨single, below⟩ := reached.singleThreaded_below
  refine ⟨fun address reaches => ?_, below, single, reached.fieldsBelowNext⟩
  exfalso
  induction reaches with
  | root member => exact scalars _ member _ rfl
  | field _ _ _ _ _ ih => exact ih
  | closureField _ _ _ _ _ ih => exact ih

/-- **Runs at reached memories from scalar arguments.** A run from every reached memory under
`ArgumentsReady kept state closures` is a run from every reached memory (`ClosureReachedRun`) when
no value of `kept` names a heap object, by `ClosureEntryReached.argumentsReady_of_scalars`. So the
closure-owned and spine claims at reached memories (`ModuleEntryClosureOwnedReachedRefines`,
`ModuleEntryClosureSpinesReachedRefines`) give their runs at such kept arguments without that
premise. For every program, function and body. -/
theorem ClosureReachedRun.of_scalars {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    {kept : List CertiLean.Runtime.Value} {closures : Bool}
    (scalars : ∀ value ∈ kept, ∀ address, value ≠ .heap address)
    (run : CertiLean.Runtime.ArgumentsReady kept state closures →
      ClosureReachedRun program runtime projectionIds code function resultTyped arguments state
        finalState result) :
    ClosureReachedRun program runtime projectionIds code function resultTyped arguments state
      finalState result :=
  fun allocation memory argumentValues reached =>
    run (reached.argumentsReady_of_scalars scalars) allocation memory argumentValues reached

/-- Every argument that a selector selecting no parameter keeps is a scalar: there is none
(`keptArguments_false`). For every parameter list and typed arguments. -/
theorem keptArguments_scalars_of_none {keep : Param .impure → Bool}
    {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
    (none : ∀ param, keep param = false) (typed : ParametersTyped params arguments) :
    ∀ value ∈ keptArguments keep params arguments, ∀ address, value ≠ .heap address := by
  rw [show keep = fun _ => false from funext none, keptArguments_false typed]
  exact fun _ member => nomatch member

/--
`ModuleEntryClosureOwnedUnkeptRefines program runtime projectionIds globals P function declaration
body code keep tagged shared room closures applyClosure`: `ModuleEntryClosureOwnedReachedRefines`
without its premise `ArgumentsReady` on the kept arguments. The closure-owned claim with its initial
witness (`ModuleEntryClosureOwnedInitialRefines`), and, at every source run of `body` that meets the
tag, sharing and typing premises on its arguments, the Clight call of `function` from every memory
reached from the initial memory by emitted closure placements and constructor objects
(`ClosureReachedRun`), with no further premise on that memory or on the heap of the source state.
-/
def ModuleEntryClosureOwnedUnkeptRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureOwnedInitialRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure ∧
    ∀ arguments state entryState result bodyState,
      (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
        ObjectTagDiscriminant state value) →
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
          state →
      ParametersTyped declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          .empty entryState body (.returned result bodyState) →
      ClosureReachedRun program runtime projectionIds code function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        state (Source.Model.leave state bodyState) result

/--
`ModuleEntryClosureSpinesUnkeptRefines program runtime projectionIds globals P function declaration
body code keep tagged shared spines room closures applyClosure`:
`ModuleEntryClosureSpinesReachedRefines` without its premise `ArgumentsReady` on the kept arguments.
The closure claim at spine arguments with its initial witness
(`ModuleEntryClosureSpinesInitialRefines`), and, at every source run of `body` that meets the tag,
sharing, spine and typing premises on its arguments, the Clight call of `function` from every memory
reached from the initial memory by emitted closure placements and constructor objects
(`ClosureReachedRun`), with no further premise on that memory or on the heap of the source state.
-/
def ModuleEntryClosureSpinesUnkeptRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat)) (room : Nat)
    (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureSpinesInitialRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure ∧
    ∀ arguments state entryState result bodyState,
      (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
        ObjectTagDiscriminant state value) →
      CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
          state →
      ParametersSpines spines state declaration.params.toList arguments →
      ParametersTyped declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
          .empty entryState body (.returned result bodyState) →
      ClosureReachedRun program runtime projectionIds code function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        state (Source.Model.leave state bodyState) result

section Unkept

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
  {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
  {body : Code .impure} {code : Name → Value} {keep tagged shared : Param .impure → Bool}
  {spines : List (FVarId × List Nat)} {room : Nat} {closures : Bool}
  {applyClosure :
    CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

/-- **The closure-owned claim keeping no parameter.** A closure-owned claim at reached memories
whose selector `keep` selects no parameter needs no `ArgumentsReady` premise, by
`ClosureReachedRun.of_scalars`. For every program, function and body. -/
theorem ModuleEntryClosureOwnedReachedRefines.unkept
    (refines : ModuleEntryClosureOwnedReachedRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared room closures applyClosure)
    (none : ∀ param, keep param = false) :
    ModuleEntryClosureOwnedUnkeptRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure :=
  ⟨refines.1, fun _ _ _ _ _ tags sharedValues typed bound execution =>
    .of_scalars (keptArguments_scalars_of_none none typed) fun ready =>
      refines.2 _ _ _ _ _ ready tags sharedValues typed bound execution⟩

/-- **The spine closure claim keeping no parameter.** A spine closure claim at reached memories
whose selector `keep` selects no parameter needs no `ArgumentsReady` premise, by
`ClosureReachedRun.of_scalars`. For every program, function and body. -/
theorem ModuleEntryClosureSpinesReachedRefines.unkept
    (refines : ModuleEntryClosureSpinesReachedRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared spines room closures applyClosure)
    (none : ∀ param, keep param = false) :
    ModuleEntryClosureSpinesUnkeptRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure :=
  ⟨refines.1, fun _ _ _ _ _ tags sharedValues spined typed bound execution =>
    .of_scalars (keptArguments_scalars_of_none none typed) fun ready =>
      refines.2 _ _ _ _ _ ready tags sharedValues spined typed bound execution⟩

end Unkept

end CertiLean.EndToEnd
