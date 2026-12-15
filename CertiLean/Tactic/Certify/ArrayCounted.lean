/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.ArrayClosing
import CertiLean.Runtime.Contract.CountedClosing

/-!
# The array route with count steps

The bodies with calls of the `Array` table whose count steps are nonpersistent increments (the
bodies certified at `counted = true` that pass `ContractLine.checkCounted`), such as the
increment of an element read out of an array, run under the tie of the array route and the counts
of every heap object (`CountedTie True`).

* `ArraysLive`: every array object of the source heap has a live count; the counts give it
  (`CountsReady.arraysLive`), and it has the laws of `TieKeeps` (`ArraysLive.keeps`).
* `ArrayCountedTie strings`: the tie of the array route with `ArraysLive`, the invariant of the
  count steps; `ArrayCountedTie.withCounts_eq`: under the counts it is `CountedTie True strings`.
* `ArraysLive.replaceObject`: a live count survives the replacement of a heap object by one with
  a live count if it is an array.
* `ArrayCountedTie.replaceObject`: the tie survives the replacement of a heap object in a memory
  that agrees at every other block (`RouteTieAt.replaceObject`, `ArraysLive.replaceObject`);
  `ArrayCountedTie.increment`: an increment of a heap object with its count write
  (`RouteTie.increment`, `RefCount.increment_live`); the laws `ArrayCountedTie.keepsIncrementZero`,
  `ArrayCountedTie.keepsReplaceStore` and `ArrayCountedTie.keepsPreserveTarget`.
* `ArrayCountedTie.bodiesRefineAt`: the bodies of a module of such callees refine under the tie
  and the counts at the primitives with the `Array` calls
  (`CalleeBodyReadyWith.countedFramedLocatedRecursive_at`, `CountedTie.arrayCallsRefineAt`).
* `EndToEnd.CountedArrayModuleCallRefines` and `EndToEnd.countedArrayModuleCallRefines`: the
  claim of the bodies of a module of such callees, whose bodies may call each other, with the calls
  of the module closed (`arrayModuleKnotRunAt`).
* `EndToEnd.CountedArrayCallRefines` and `Closing.Input.CalleeEntryReady.countedArrayCallRefines`:
  the claim of such a body with its calls closed, the module claim at `[input.declaration]`.

All results are operational refinement statements (claim level (1)) for every program.
-/

namespace CertiLean.Tactic.Certify.ArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim (stringRep)

/-- Every array object of the source heap of `state` has a live count (`RefCount.Live`). -/
def ArraysLive (state : CertiLean.Runtime.State) : Prop :=
  ∀ address object size capacity elements, state.heap address = some object →
    object.payload = .array size capacity elements → object.header.references.Live

/-- `ArraysLive` reads the source state only through its heap. -/
theorem ArraysLive.heap {state later : CertiLean.Runtime.State} (live : ArraysLive state)
    (same : later.heap = state.heap) : ArraysLive later :=
  fun address object size capacity elements found =>
    live address object size capacity elements (same ▸ found)

/-- `ArraysLive` survives the allocation of a constructor object and the write of a source
local: the new object holds a constructor payload, which is no array. -/
theorem ArraysLive.allocateConstructor {state : CertiLean.Runtime.State}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : List CertiLean.Runtime.Value}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value} (live : ArraysLive state) :
    ArraysLive ((state.allocateConstructor info fields).1.write fvarId value) := by
  intro address object size capacity elements found payload
  by_cases fresh : address = state.next
  · subst fresh
    have allocated :
        (state.allocateConstructor info fields).1.heap state.next = some object := found
    rw [CertiLean.Runtime.State.allocateConstructor_lookup] at allocated
    cases allocated
    simp [CertiLean.Runtime.HeapObject.initialConstructor] at payload
  · exact live address object size capacity elements
      ((CertiLean.Runtime.State.allocate_preserves_lookup state
        (CertiLean.Runtime.HeapObject.initialConstructor info fields) address
        fresh).symm.trans found) payload

/-- `ArraysLive` has the laws of `TieKeeps`: it reads the heap of the source state only, which
target activity and the write of a local keep, and an allocated constructor is no array. -/
theorem ArraysLive.keeps (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds fun _ state _ => ArraysLive state where
  preserve := fun _ _ _ _ _ _ live _ _ _ => live
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ live _ _ _ =>
    live.heap (CertiLean.Runtime.State.write_heap _ _ _)
  freeList := fun _ _ _ _ _ _ live _ _ _ => live
  heap := fun _ _ _ _ live same => live.heap same
  allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ live _ _ _ => live.allocateConstructor

/-- The counts of every heap object give `ArraysLive`: a count word encodes a live count. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.arraysLive {headroom : Nat}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (counts : CountsReady headroom allocation state memory) : ArraysLive state := by
  intro address object _ _ _ found _
  obtain ⟨⟨_, -, encodes⟩, -⟩ := counts address object found
  revert encodes
  cases object.header.references with
  | uncounted | stuck => exact fun _ => trivial
  | singleThreaded _ | multiThreaded _ => exact fun encodes => encodes.1

/-- `ArraysLive` survives the replacement of a heap object by one whose count is live if it is
an array (`array`). -/
theorem ArraysLive.replaceObject {state : CertiLean.Runtime.State}
    {a : CertiLean.Runtime.Address} {replacement : CertiLean.Runtime.HeapObject}
    (live : ArraysLive state)
    (array :
      ∀ size capacity elements, replacement.payload = .array size capacity elements →
        replacement.header.references.Live) :
    ArraysLive (state.replaceObject a replacement) := by
  intro address object size capacity elements found payload
  dsimp only [CertiLean.Runtime.State.replaceObject] at found
  by_cases here : address = a
  · subst here
    rw [CertiLean.Runtime.Heap.insert_self] at found
    cases found
    exact array size capacity elements payload
  · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ here] at found
    exact live address object size capacity elements found payload

/-- **The tie of the array route with count steps**: the tie of the array route at the premise
`strings` (`RouteTie`) and a live count of every array object (`ArraysLive`). -/
def ArrayCountedTie (strings : Prop) (allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (memory : Memory.State) : Prop :=
  RouteTie strings allocation state memory ∧ ArraysLive state

/-- `ArrayCountedTie strings` has the laws of `TieKeeps` (`RouteTie.keeps`, `ArraysLive.keeps`,
`TieKeeps.and`). -/
theorem ArrayCountedTie.keeps (strings : Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds (ArrayCountedTie strings) :=
  (RouteTie.keeps strings projectionIds).and (ArraysLive.keeps projectionIds)

/-- **Under the counts the tie with count steps is the tie of the array route**:
`WithCounts 0 (ArrayCountedTie strings)` is `CountedTie True strings`, since the counts give
`ArraysLive` (`CountsReady.arraysLive`). -/
theorem ArrayCountedTie.withCounts_eq (strings : Prop) :
    WithCounts 0 (ArrayCountedTie strings) = CountedTie True strings := by
  funext allocation state memory
  exact propext ⟨fun ⟨counts, tie, _⟩ => ⟨tie, fun _ => counts⟩,
    fun ⟨tie, counts⟩ => ⟨counts trivial, tie, (counts trivial).arraysLive⟩⟩

/-- **The tie with count steps survives the replacement of a heap object.** At a source heap
related to `memory`, the replacement of the object `o` at `a` by `replacement` keeps the tie in
every memory `later` that agrees with `memory` at every block other than that of `a` (`agree`),
when `replacement`, if it is an array, has a live count and is an array object of `later` at the
block of `a` with slots related to its elements (`array`), and, if it is a string, is a string
object of `later` there under `strings` (`string`), and, if it is a forced thunk, holds a word
related to its value at offset 8 of that block of `later` under `strings` (`thunk`)
(`RouteTieAt.replaceObject`, `ArraysLive.replaceObject`). -/
theorem ArrayCountedTie.replaceObject {strings : Prop} {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o replacement : CertiLean.Runtime.HeapObject}
    (tied : ArrayCountedTie strings allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block)
    (array :
      ∀ size capacity elements, replacement.payload = .array size capacity elements →
        replacement.header.references.Live ∧
          ∃ values : List Value,
            ArrayBlock later (allocation.embedding a) replacement.header.references size
              capacity values ∧
            ∀ i (he : i < elements.length) (hv : i < values.length),
              allocation.ValueRelation elements[i] values[i])
    (string :
      strings → ∀ size capacity length bytes,
        replacement.payload = .string size capacity length bytes →
          ∃ text : String, CertiLean.Runtime.stringRuntimeBytes text = bytes ∧
            stringRep.holds later text (.pointer (allocation.embedding a) Offset.zero))
    (thunk :
      strings → ∀ value closure, replacement.payload = .thunk (some value) closure →
        ∃ word, later.load .int64 (allocation.embedding a) 8 = some word ∧
          allocation.ValueRelation value word) :
    ArrayCountedTie strings allocation (state.replaceObject a replacement) later :=
  ⟨tied.1.replaceObject relation found agree
      (fun size capacity elements payload => (array size capacity elements payload).2) string
      thunk,
    tied.2.replaceObject fun size capacity elements payload =>
      (array size capacity elements payload).1⟩

/-- **The tie with count steps survives an increment** (`lean_inc_ref_n`) of the count of the
heap object `o` at `a` by `n` with its count write `IncrementMemory` at the block of `a`: the tie
of the array route survives it at the live count of an array (`RouteTie.increment`), and an array
object keeps its live count (`RefCount.increment_live`). -/
theorem ArrayCountedTie.increment {strings : Prop} {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {n : USize}
    (tied : ArrayCountedTie strings allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (effect : RefCountRuntimeLayer.IncrementMemory memory (allocation.embedding a) n later) :
    ArrayCountedTie strings allocation
      (state.replaceObject a (o.withReferences (o.header.references.increment n.toNat))) later :=
  ⟨tied.1.increment relation found
      (fun size capacity elements payload => tied.2 a o size capacity elements found payload)
      effect,
    tied.2.replaceObject fun size capacity elements payload =>
      CertiLean.Runtime.RefCount.increment_live _ _
        (tied.2 a o size capacity elements found payload)⟩

/-- The tie with count steps is an entry premise kept by the pair of a source increment by
`n ≤ LEAN_RC_INC_MAX` and its target count write (`KeepsIncrementZero`): a checked increment of a
tagged value changes nothing, and the increment of a heap object is `ArrayCountedTie.increment`. -/
theorem ArrayCountedTie.keepsIncrementZero (strings : Prop) :
    KeepsIncrementZero (ArrayCountedTie strings) := by
  intro _ _ _ _ _ _ _ _ _ _ relation _ step effect tied
  cases step with
  | taggedChecked payload =>
      have memory_eq : _ = _ := effect
      subst memory_eq
      exact tied
  | heap lookup => exact tied.increment relation lookup effect

/-- The tie with count steps is an entry premise kept by the replacement of a heap object by a
constructor object paired with a store into that object's block (`KeepsReplaceStore`,
`ArrayCountedTie.replaceObject`): the replacement is no array, string or thunk, and the store
keeps every other block. -/
theorem ArrayCountedTie.keepsReplaceStore (strings : Prop) :
    KeepsReplaceStore (ArrayCountedTie strings) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ relation lookup _ constructor _ storedEquation tied
  obtain ⟨_, _, _, replacementPayload⟩ := constructor
  exact tied.replaceObject relation lookup
    (fun _ different => Memory.State.store_agreesAt_of_ne different storedEquation)
    (fun _ _ _ payload => by rw [replacementPayload] at payload; cases payload)
    (fun _ _ _ _ _ payload => by rw [replacementPayload] at payload; cases payload)
    (fun _ _ _ payload => by rw [replacementPayload] at payload; cases payload)

/-- The tie with count steps is an entry premise kept by target-only activity that keeps every
existing block, for a world that extends the earlier one (`KeepsPreserveTarget`,
`TieKeeps.preserve`). -/
theorem ArrayCountedTie.keepsPreserveTarget (strings : Prop) :
    KeepsPreserveTarget (ArrayCountedTie strings) :=
  fun relation extension preserved tied =>
    (ArrayCountedTie.keeps strings _).preserve tied relation extension preserved

end CertiLean.Tactic.Certify.ArrayCall

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

open CertiLean.Tactic.Certify.ArrayCall in
/--
**The bodies of a module with count steps and `Array` calls refine under the tie and the counts.**

For a checked program assembled from `certified` (`checkedProgramInput`) whose definitions at the
identifiers of the C names of the operations of the table are their callees (`defines`), at a
runtime that includes the contracts of `arrayEntries` (`includes`), and a module `P` each of whose
declarations has a generated callee emitted in the context of `resolved`, whose lowered function
`functions` maps its name to, with a body certified at `counted = true` (`CalleeBodyReadyAt … true
[]`, `callees`) that passes `ContractLine.checkCounted excluded checked` (`lines`): the bodies of
`P` refine under `WithCounts 0 (ArrayCountedTie (StringsDefined program))` at the primitives
`primitives` with the `Array` calls in both argument forms (`BodiesRefineAtEntries`). The body
simulation is `CalleeBodyReadyWith.countedFramedLocatedRecursive_at` at the laws of the tie
(`ArrayCountedTie.keeps`, `.keepsIncrementZero`, `.keepsReplaceStore`, `.keepsPreserveTarget`)
and the calls of the table under the counts (`CountedTie.arrayCallsRefineAt` at `counts := True`,
`ArrayCountedTie.withCounts_eq`); the call is `ClightCallRunAt.of_locatedRecursive`: the counts
reach the entry of the callee (`CountsReady.of_bindParams`) and so does the tie
(`TieKeeps.preserve`, `TieKeeps.heap`). A body may call a declaration of `P`.
-/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.ArrayCountedTie.bodiesRefineAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
          true [] callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCounted excluded checked code = true)
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : CertiLean.Source.Model.ArrayOp) (identifier : Clight.Ident)
        (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op) :
    BodiesRefineAtEntries (WithCounts 0 (ArrayCountedTie (StringsDefined program))) program
      runtime projectionIds P primitives.withArrayCalls functions := by
  have bindParams_eq := Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives)
    primitives.withArrayCalls.call
  have keeps := ArrayCountedTie.keeps (StringsDefined program) projectionIds
  intro R closed refined entries d member code value function mapped arguments state boundState
    result bodyState typed bound execution
  have closedAt :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      closed _ _ _ _ _ called R' prim fun d member code value _ _ _ _ _ bound =>
        body d member code value _ _ _ _ _ ((bindParams_eq _ _ _).symm.trans bound)
  have arrays : ∀ directContext caller,
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 (ArrayCountedTie (StringsDefined
        program))) program runtime projectionIds P primitives directContext caller R := by
    intro directContext caller
    rw [ArrayCountedTie.withCounts_eq]
    exact CountedTie.arrayCallsRefineAt includes defines closedAt fun _ => trivial
  have entryBound := (bindParams_eq _ _ _).symm.trans bound
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, bodyReady⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  have boundHeap : boundState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams entryBound).1
  exact
    ClightCallRunAt.of_locatedRecursive callee (primitives := { primitives with call := R })
      (fun _ _ _ _ _ _ _ _ =>
        CalleeBodyReadyWith.countedFramedLocatedRecursive_at (primitives := primitives)
          checkedProgramInput baseContext_eq closedAt keeps (ArrayCountedTie.keepsIncrementZero _)
          (ArrayCountedTie.keepsReplaceStore _) (ArrayCountedTie.keepsPreserveTarget _) refined
          entries (arrays _ _) bodyReady (lines _ member _ callee.value) callee.returnTypesReady
          (StaticValues.placed_nil _ (fun _ => .erased) _ _ _) (fun _ static => nomatch static)
          (value := fun _ => .erased) (fun _ cell => nomatch cell) (fun cell => nomatch cell)
          (fun _ cell => nomatch cell))
      ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans
        entryBound)
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) entryBound)
      (fun _ _ _ _ _ relation both extension preserved =>
        ⟨both.1.of_bindParams relation entryBound extension preserved,
          keeps.heap (keeps.preserve both.2 relation extension preserved) boundHeap⟩)
      execution fun _ _ both => both

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall (ArrayCountedTie CountedTie StringsDefined arrayEntries)

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body `code`
of the declaration `declaration` with the calls of the module `P` closed at the source model with
the `Array` calls, under the tie of the array route and the counts, in the runtime interface
`runtime` at the projection identifiers `projectionIds`: `ArrayModuleCallRefinesAt` with every run
a `ClightCallRunAt (CountedTie True (StringsDefined program))` from the arguments of the parameters
that are not void (`nonvoidEntries`), from every caller world whose array objects are tied to
memory, and its string objects too when `program` defines the C function of an operation on
strings, with the count of every heap object in its block (`CountsReady 0`), to such a world.
-/
def CountedArrayModuleCallRefinesAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
        .empty entryState code (.returned result bodyState) →
    ClightCallRunAt (CountedTie True (StringsDefined program)) program runtime projectionIds
      function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- `CountedArrayModuleCallRefinesAt` at the module `[declaration]`: the claim of one declaration,
whose calls of its own name run its body. -/
def CountedArrayCallRefinesAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedArrayModuleCallRefinesAt program runtime projectionIds [declaration] function declaration
    code

/-- `CountedArrayCallRefinesAt` at `arrayRuntime program ghost` for every ghost, at the projection
identifiers `dispatcherIds`. -/
def CountedArrayCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ ghost : MpzGhost,
    CountedArrayCallRefinesAt program (arrayRuntime program ghost) dispatcherIds function
      declaration code

/-- `CountedArrayModuleCallRefinesAt` at `arrayRuntime program ghost` for every ghost, at the
projection identifiers `dispatcherIds`: the claim of the declarations of a module `P`. -/
def CountedArrayModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ ghost : MpzGhost,
    CountedArrayModuleCallRefinesAt program (arrayRuntime program ghost) dispatcherIds P function
      declaration code

/--
**The claim of the certified bodies of a module with count steps and `Array` calls.**

For a checked program assembled from `certified` (`checkedProgramInput`) whose definitions at the
identifiers of the C names of the operations of the table are their callees (`defines`), a runtime
that includes the contracts of `arrayEntries` at a ghost `ghost` (`includes`), a module `P` each of
whose declarations has a generated callee, which `functions` maps its name to, with a body certified
at `counted = true` over the top-half primitives with the partial applications at the arities of
`P` (`CalleeBodyReadyAt … true []`, `callees`) that passes `ContractLine.checkCounted excluded
checked` (`lines`), and a function map that maps no name of a modeled extern (`notExtern`) and no
name of an operation of the table (`notArray`): every declaration of `P` whose name `functions`
maps to `function` refines its body at the source model with the `Array` calls under the calls of
`P`, the tie and the counts (`CountedArrayModuleCallRefinesAt`). A body may call a declaration of
`P`. The bodies are `ArrayCountedTie.bodiesRefineAt` (`ArrayCountedTie.withCounts_eq`); the knot is
`arrayModuleKnotRunAt`.
-/
theorem countedArrayModuleCallRunAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyAt certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true []
          callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCounted excluded checked code = true)
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            fundef = Tactic.Certify.ArrayCall.callee op)
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedArrayModuleCallRefinesAt program runtime projectionIds P function declaration code := by
  refine arrayModuleKnotRunAt notExtern notArray ?_ (fun d inP _ lookup => ?_) member value mapped
  · rw [← ArrayCountedTie.withCounts_eq]
    exact ArrayCountedTie.bodiesRefineAt checkedProgramInput callees lines includes defines
  · obtain ⟨callee, rfl, -, own, -⟩ := callees d inP
    cases Option.some.inj (own.symm.trans lookup)
    exact callee.parameters_length

/-- `countedArrayModuleCallRunAt` at the runtime of `CountedArrayModuleCallRefines` at every ghost,
which includes the contracts of `arrayEntries` (`ContractLayer.includesOf_union`), when the
definitions of the program at the operations are the externals of the table
(`ArrayCallees.Externals.defines`): every declaration of the module refines its body
(`CountedArrayModuleCallRefines`). -/
theorem countedArrayModuleCallRefines
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ ghost : MpzGhost, ∀ d ∈ P,
        ∃ callee : GeneratedCallee program (arrayRuntime program ghost), callee.declaration = d ∧
          callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          CalleeBodyReadyAt certified program (arrayRuntime program ghost) dispatcherIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true []
            callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCounted excluded checked code = true)
    {nodup : (program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup program nodup).Externals)
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedArrayModuleCallRefines program P function declaration code := fun ghost =>
  countedArrayModuleCallRunAt checkedProgramInput (callees ghost) lines
    (ContractLayer.includesOf_union arrayEntries _ ghost) externals.defines notExtern notArray
    member value mapped

namespace Closing.Input

variable {input : Input}

/--
**The claim of a certified body with count steps and `Array` calls.**

`CalleeEntryReady.arrayCallRunAt` at the bodies certified at `counted = true`
(`CalleeBodyReadyAt … true []`) that pass `ContractLine.checkCounted excluded`: the body refines
at the source model with the `Array` calls under the tie of the array route and the counts
(`CountedArrayCallRefinesAt`). It is `countedArrayModuleCallRunAt` at the module
`[input.declaration]`, whose function map `input.functions` meets `notExtern` and `notArray`
(`CalleeEntryReady.functions_unmapped`).
-/
theorem CalleeEntryReady.countedArrayCallRunAt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ input.program.input.definitions →
            fundef = Tactic.Certify.ArrayCall.callee op)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program runtime projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        input.functions (ready.callee body input.program runtime) true [] input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    CountedArrayCallRefinesAt input.program runtime projectionIds input.function
      input.declaration input.code := by
  have own : input.functions input.declaration.name = some input.function := ite_eq_left rfl
  exact countedArrayModuleCallRunAt (certified := input.programCertificate) rfl
    (fun d member => by
      rw [List.mem_singleton] at member
      subst member
      exact ⟨ready.callee body input.program runtime, rfl, rfl, own, bodyReady⟩)
    (fun d member code value => by
      rw [List.mem_singleton] at member
      subst member
      cases value.symm.trans ready.value
      exact line)
    includes defines (ready.functions_unmapped notArray).1 (ready.functions_unmapped notArray).2
    (List.mem_singleton_self _) ready.value own

/-- `CalleeEntryReady.countedArrayCallRunAt` at the runtime of `CountedArrayCallRefines` at every
ghost, which includes the contracts of `arrayEntries` (`ContractLayer.includesOf_union`), when the
definitions of the program at the operations are the externals of the table
(`ArrayCallees.Externals.defines`): the body refines (`CountedArrayCallRefines`). -/
theorem CalleeEntryReady.countedArrayCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (bodyReady :
      ∀ ghost : MpzGhost,
        CalleeBodyReadyAt input.programCertificate input.program (arrayRuntime input.program ghost)
          dispatcherIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.functions (ready.callee body input.program (arrayRuntime input.program ghost))
          true [] input.code)
    {excluded : List Name}
    (line : ContractLine.checkCounted excluded [input.declaration] input.code = true) :
    CountedArrayCallRefines input.program input.function input.declaration input.code :=
  fun ghost =>
    ready.countedArrayCallRunAt body (ContractLayer.includesOf_union arrayEntries _ ghost)
      externals.defines notArray (bodyReady ghost) line

end Closing.Input

end CertiLean.EndToEnd
