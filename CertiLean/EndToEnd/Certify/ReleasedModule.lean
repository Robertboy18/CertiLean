/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Contract.ReleasedTie
import CertiLean.EndToEnd.Certify.ContractArrayModule
import CertiLean.Contract.Rows.Nat.Headers

/-!
# The contract module route with releases of owned objects of any kind

A body with a non-persistent `dec x` whose `x` holds an object of any kind refines when the heap
holds only uncounted and stuck objects and single-threaded constructor objects, closures, big
numbers, strings, scalar arrays, arrays, thunks and references (`ReleasedTie`): no multi-threaded
count and no counted task, promise or external object. The condition is on the heap, not on the
arguments: it is kept by every step of a body and holds at the memories that the emitted allocations
reach, so a claim at those memories has no premise on the arguments.

* `ReleasedTie.natArithKeepsNext`: the tie has the laws of the counted Nat arithmetic of `lean.h`.
* `CalleeBodyReadyWith.liftTails`: a body certified without self tail calls is certified with them.
* `ReleasedTie.moduleCallRunOn`: the members of a module of bodies with checked drops refine, from
  every typed arguments, under every tie that gives `ReleasedTie` and the headers of the big
  numbers, over every table of calls whose calls refine under it.
* `EndToEnd.ReleasedModuleCallRefinesOver arrays base`: the claim of the contract module route at
  the runtime `contractArrayRuntimeOver base` of the headed ghost of `MpzGhost.withMalloc`, under the
  counts, the tie of the ghost and `ReleasedTie`, at `arrays = true` over the source model with the
  calls of the `Array` table and with the read tie; and
  `Closing.Input.CalleeEntryReady.releasedModuleCallRefinesOver_linked`, its proof for every module
  whose bodies are certified on the route.

All results hold for every program and every module of such bodies.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header.NatArithRun (NatArithKeepsNext)
open CertiLean.Tactic.Certify.ArrayCall

/-- Two ties with the laws of the counted Nat arithmetic have them together. -/
theorem _root_.CertiLean.Tactic.Header.NatArithRun.NatArithKeepsNext.and
    {tie other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : NatArithKeepsNext tie) (lawsOther : NatArithKeepsNext other) :
    NatArithKeepsNext fun allocation state memory =>
      tie allocation state memory ∧ other allocation state memory where
  keeps := fun relation extension preserved both =>
    ⟨laws.keeps relation extension preserved both.1,
      lawsOther.keeps relation extension preserved both.2⟩
  grows := fun n _ _ _ _ _ _ _ both relation preserved extension =>
    ⟨laws.grows n both.1 relation preserved extension,
      lawsOther.grows n both.2 relation preserved extension⟩
  retained := fun _ _ _ _ _ _ _ _ _ _ _ step relation both extension preserved effect agrees
      frontier =>
    ⟨laws.retained step relation both.1 extension preserved effect agrees frontier,
      lawsOther.retained step relation both.2 extension preserved effect agrees frontier⟩

/-- The kinds of the heap have the laws of the counted Nat arithmetic, at every value of the other
flags when the big numbers are among them: a fresh big number is single-threaded, and an increment
keeps the kind. -/
theorem _root_.CertiLean.Runtime.State.ReleasedHeap.natArithKeepsNext
    {closures scalars arrays thunks : Bool} :
    NatArithKeepsNext fun _ state _ => state.ReleasedHeap closures true scalars arrays thunks where
  keeps := fun _ _ _ held => held
  grows := fun _ _ _ _ _ _ _ _ held _ _ _ =>
    held.insert rfl (.inr (.inr ⟨1, rfl, .inr (.inr (.inl ⟨rfl, _, rfl⟩))⟩))
  retained := fun _ _ _ _ _ _ _ _ _ _ _ step _ held _ _ _ _ _ => by
    cases step with
    | heap lookup => exact held.insert rfl ((held _ _ lookup).increment _)

/-- The facts of the heap objects at their blocks have the laws of the counted Nat arithmetic, when
they survive the count writes (`BlockFact`) and every big number has the fact at every block. -/
theorem AtBlocks.natArithKeepsNext
    {held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    (fact : BlockFact held)
    (bigs : ∀ {allocation : BlockAllocation} {object : CertiLean.Runtime.HeapObject}
      {memory : Memory.State} {block : Block} {value : Int},
        object.payload = .mpz value → held allocation object memory block) :
    NatArithKeepsNext (AtBlocks held) where
  keeps := AtBlocks.keepsPreserveTarget fact.transport
  grows := fun _ _ _ _ _ _ _ _ holds relation preserved extension =>
    holds.allocate fact.transport relation rfl extension
      (fun _ _ found => preserved.agrees _ (relation.heapBlockValid found)) (bigs rfl)
  retained := by
    intro _ address state _ _ allocation _ memory _ callMemory _ step relation holds extension
      preserved effect agrees _
    cases step with
    | heap lookup =>
    rename_i object
    intro candidate candidateObject found
    by_cases here : candidate = address
    · subst here
      simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, ↓reduceIte,
        Option.some.injEq] at found
      subst found
      rw [extension.toBlock_eq (relation.heapAddressBelow lookup)]
      have valid := relation.heapBlockValid lookup
      have moved := fact.transport (BlockAllocation.Extends.refl _) (preserved.agrees _ valid)
        (holds _ _ lookup)
      have counted : held allocation object callMemory (allocation.embedding candidate) := by
        obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := effect
        · exact fact.storeCount stored moved
        · exact moved
      exact fact.references (.inr ⟨1, rfl⟩) (fact.transport extension (agrees _ valid) counted)
    · have old : state.heap candidate = some candidateObject := by
        simpa only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, here,
          ↓reduceIte] using found
      rw [extension.toBlock_eq (relation.heapAddressBelow old)]
      have valid := relation.heapBlockValid old
      refine fact.transport extension
        ((preserved.agrees _ valid).trans (Memory.State.AgreesAt.trans ?_ (agrees _ valid)))
        (holds _ _ old)
      obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := effect
      · exact Memory.State.store_agreesAt_of_ne (fun equal => here
          (allocation.embedding.injective_below (relation.heapAddressBelow old)
            (relation.heapAddressBelow lookup) equal)) stored
      · exact Memory.State.AgreesAt.refl _ _

/-- **`ReleasedObjects` has the laws of the counted Nat arithmetic**: the kinds of the heap and the
blocks of the arrays, thunks and references have them. -/
theorem ReleasedObjects.natArithKeepsNext : NatArithKeepsNext ReleasedObjects :=
  CertiLean.Runtime.State.ReleasedHeap.natArithKeepsNext.and
    (AtBlocks.natArithKeepsNext HeldContainer.blockFact fun payload =>
      .of_elements_none (by rw [payload]; rfl))

/-- A tie at some index has the laws of the counted Nat arithmetic when the tie at each index has
them. -/
theorem _root_.CertiLean.Tactic.Header.NatArithRun.NatArithKeepsNext.exists {ι : Type}
    {tie : ι → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : ∀ index, NatArithKeepsNext (tie index)) :
    NatArithKeepsNext fun allocation state memory => ∃ index, tie index allocation state memory where
  keeps := fun relation extension preserved ⟨index, held⟩ =>
    ⟨index, (laws index).keeps relation extension preserved held⟩
  grows := fun n _ _ _ _ _ _ _ ⟨index, held⟩ relation preserved extension =>
    ⟨index, (laws index).grows n held relation preserved extension⟩
  retained := fun _ _ _ _ _ _ _ _ _ _ _ step relation ⟨index, held⟩ extension preserved effect
      agrees frontier =>
    ⟨index, (laws index).retained step relation held extension preserved effect agrees frontier⟩

/-- The closures of the heap have the laws of the counted Nat arithmetic at their own code map: a
fresh big number is no closure, and the increment of a retained argument writes only a count word. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.EmbeddedClosureHeapRelation.natArithKeepsNext
    (code : Name → Value) : NatArithKeepsNext fun allocation state memory =>
      EmbeddedClosureHeapRelation allocation.embedding code state.heap memory where
  keeps := EmbeddedClosureHeapRelation.keepsPreserveTarget code
  grows := fun n _ _ _ _ state _ _ held relation preserved extension
      address object function arity fixedArgs lookup payload => by
    by_cases fresh : address = state.next
    · subst fresh
      rw [CertiLean.Runtime.State.allocate_lookup] at lookup
      cases lookup
      simp [CertiLean.Runtime.HeapObject.initialMPZ] at payload
    · rw [CertiLean.Runtime.State.allocate_preserves_lookup state _ address fresh] at lookup
      exact held.transport (fun _ _ found => relation.heapAddressBelow found) extension preserved
        address object function arity fixedArgs lookup payload
  retained := fun _ address state _ _ allocation _ _ _ _ _ step relation held extension
      preserved effect agrees frontier => by
    have below := fun a o (found : state.heap a = some o) => relation.heapAddressBelow found
    have moved := held.transport below (BlockAllocation.Extends.refl allocation) preserved
    cases step with
    | heap lookup =>
      have grown := moved.increment below lookup
        (by rw [USize.le_iff_toNat_le, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]; simp) effect
      rw [show (1 : USize).toNat = 1 by simp] at grown
      have belowLater : ∀ (later : CertiLean.Runtime.HeapObject) a o,
          (state.replaceObject address later).heap a = some o → a < allocation.sourceNext := by
        intro later a o found
        by_cases here : a = address
        · exact here ▸ relation.heapAddressBelow lookup
        · refine relation.heapAddressBelow (address := a) (object := o) ?_
          simpa [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, here]
            using found
      refine EmbeddedClosureHeapRelation.transport (grown.ofAgreesAt frontier ?_)
        (belowLater _) extension (Memory.State.PreservesExistingBlocks.refl _)
      intro a o found
      refine agrees _ ?_
      by_cases here : a = address
      · exact here ▸ relation.heapBlockValid lookup
      · refine relation.heapBlockValid (address := a) (object := o) ?_
        simpa [CertiLean.Runtime.Heap.insert, here] using found

/-- The closures of the heap have the laws of the counted Nat arithmetic at some code map. -/
theorem ClosuresHeld.natArithKeepsNext : NatArithKeepsNext ClosuresHeld :=
  .exists EmbeddedClosureHeapRelation.natArithKeepsNext

/-- **`ReleasedTie` has the laws of the counted Nat arithmetic.** -/
theorem ReleasedTie.natArithKeepsNext : NatArithKeepsNext ReleasedTie :=
  ReleasedObjects.natArithKeepsNext.and
    ((PayloadHeaders.natArithKeeps fun _ _ => CertiLean.Runtime.Payload.ScalarOf.not_mpz).next.and
      ClosuresHeld.natArithKeepsNext)

namespace CalleeBodyReadyWith

/-- A body certified with no self call in tail position (`tails = false`) is certified at every
`tails`: `selfTail` and `selfTailBuffered` are the only steps that ask for `tails = true`, and
every other step is the same at both values. -/
theorem liftTails
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    {counted : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails drops : Bool}
    {code : Code .impure}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells false drops code) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops code := by
  induction ready with
  | «return» x1 => exact .return x1
  | unreachable x1 x2 => exact .unreachable x1 x2
  | erased x1 x2 x3 x4 _ next => exact .erased x1 x2 x3 x4 next
  | scalarConstructor x1 x2 x3 x4 x5 x6 _ next => exact .scalarConstructor x1 x2 x3 x4 x5 x6 next
  | natural x1 x2 x3 x4 x5 _ next => exact .natural x1 x2 x3 x4 x5 next
  | scalarLiteral x1 x2 x3 _ next => exact .scalarLiteral x1 x2 x3 next
  | box x1 x2 x3 x4 x5 _ next => exact .box x1 x2 x3 x4 x5 next
  | constructor x1 x2 x3 x4 _ next => exact .constructor x1 x2 x3 x4 next
  | constructorSetters x1 x2 x3 x4 x5 x6 x7 _ next =>
      exact .constructorSetters x1 x2 x3 x4 x5 x6 x7 next
  | projection x1 x2 x3 x4 x5 _ next => exact .projection x1 x2 x3 x4 x5 next
  | unboxUInt32 x1 x2 x3 x4 x5 _ next => exact .unboxUInt32 x1 x2 x3 x4 x5 next
  | call x1 x2 x3 x4 x5 _ next => exact .call x1 x2 x3 x4 x5 next
  | externCall x1 x2 x3 x4 x5 x6 _ next => exact .externCall x1 x2 x3 x4 x5 x6 next
  | persistentInc _ next => exact .persistentInc next
  | persistentDec x1 _ next => exact .persistentDec x1 next
  | scalarIf x1 x2 _ next => exact .scalarIf x1 x2 next
  | scalarSwitch x1 x2 x3 _ next => exact .scalarSwitch x1 x2 x3 next
  | inc x1 x2 x3 x4 _ next => exact .inc x1 x2 x3 x4 next
  | pap x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 _ next => exact .pap x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 next
  | groundRead x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 _ next =>
      exact .groundRead x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 next
  | onceRead x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 _ next =>
      exact .onceRead x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 next
  | arrayCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 _ next =>
      exact .arrayCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 next
  | selfTail allowed | selfTailBuffered allowed => exact absurd allowed Bool.false_ne_true
  | scalarGroundRead x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 _ next =>
      exact .scalarGroundRead x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 next
  | rowCall x1 x2 x3 x4 x5 _ next => exact .rowCall x1 x2 x3 x4 x5 next
  | isShared x1 x2 x3 x4 x5 x6 x7 x8 _ next => exact .isShared x1 x2 x3 x4 x5 x6 x7 x8 next
  | setTag x1 x2 x3 _ next => exact .setTag x1 x2 x3 next
  | objectSet x1 x2 x3 _ next => exact .objectSet x1 x2 x3 next
  | unboxNarrow x1 x2 x3 x4 x5 _ next => exact .unboxNarrow x1 x2 x3 x4 x5 next
  | checkedDec x1 x2 x3 x4 x5 x6 x7 x8 _ next => exact .checkedDec x1 x2 x3 x4 x5 x6 x7 x8 next
  | mixedDec x1 x2 x3 x4 x5 x6 x7 _ next => exact .mixedDec x1 x2 x3 x4 x5 x6 x7 next
  | externalDec x1 x2 x3 x4 x5 _ next => exact .externalDec x1 x2 x3 x4 x5 next
  | apply allowed => exact absurd allowed Bool.false_ne_true
  | ordinaryMemberCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 _ next =>
      exact .ordinaryMemberCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 next
  | natCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 _ next =>
      exact .natCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 next
  | presentedPrimitiveCall x1 x2 x3 x4 x5 x6 x7 _ next =>
      exact .presentedPrimitiveCall x1 x2 x3 x4 x5 x6 x7 next
  | exactCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 _ next =>
      exact .exactCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 next
  | runtimeCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 _ next =>
      exact .runtimeCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 next

end CalleeBodyReadyWith

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}

/-- **The members of a module whose bodies release owned objects of any kind refine from every
typed arguments.** For a module `P` of distinct names (`unique`) and parameters of distinct names
(`parameterNamesNodup`), each declaration of which has a generated callee certified at
`counted = true`, `tails` and `drops` (`callees`) on the line `checkCountedWith` (`lines`), a tie
`good` with the laws of the drops and of a self tail call (`keeps`, `jumps`) that gives
`ReleasedTie` (`released`) and the headers of the big numbers (`bigHeaders`), and a table `calls`
within the source primitives with the `Array` and `Nat` tables (`within`) that calls no member
(`stuck`), whose calls of a name with a function are calls of the source primitives (`prims`),
which refine under `WithCounts 0 good` (`primitiveRuns`), and whose calls of the two tables refine
(`tables`): every terminating run of the body of a declaration of `P`, in the model of the closed
calls of `P` over `calls`, is a `ClightCallRunAt` of its function under `WithCounts 0 good` from the
arguments of the parameters that are not void.

It is `SelfTailCallee.countedMembersArrayCallRefinesAtCalls` at the invariant and the precondition
that always hold, with every dropped local ready by `CountedDropFrees.of_released`: there is no
premise on the arguments. It holds for every program and every such module. -/
theorem ReleasedTie.moduleCallRunOn
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) (jumps : KeepsJumpUp good)
    (released : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, good allocation state memory → ReleasedTie allocation state memory)
    (bigHeaders : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, good allocation state memory → MpzHeaders allocation state memory)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (unique : ∀ d ∈ P, ∀ e ∈ P, d.name = e.name → d = e)
    {drops tails : Bool}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee
          true [] [] tails drops callee.code)
    (parameterNamesNodup :
      ∀ d ∈ P, (d.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    {calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (within :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls P)).withArrayCalls.withNatCalls.call
          name arguments state finalState result)
    (prims :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → calls name arguments state finalState result →
          Source.Model.prims.call name arguments state finalState result)
    (primitiveRuns :
      CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions
        Source.Model.prims.call)
    (tables :
      ∀ R : Source.CallRel (CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P calls
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
            projectionIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
            directContext caller R ∧
          NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) directContext caller R)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model
          (CertiLean.Runtime.Primitives.closeCalls P { Source.Model.prims with call := calls }))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model
          (CertiLean.Runtime.Primitives.closeCalls P { Source.Model.prims with call := calls }))
          .empty entryState code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 good) program runtime projectionIds function
        (GeneratedValueType · declaration.type)
        (nonvoidEntries declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result := by
  obtain ⟨fs, rfl, each⟩ :=
    CertiLean.EndToEnd.exists_preimages
      (f := fun g : SelfTailCallee program runtime => g.callee.declaration)
      (p := fun g =>
        g.callee.baseContext = resolved.context runtimeBoundary ∧
          functions g.callee.declaration.name = some g.callee.lowered.function ∧
          CalleeBodyReadyWith certified program runtime projectionIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions g.callee true
            [] [] true drops g.callee.code)
      (fun d found => by
        obtain ⟨callee, rfl, baseContext_eq, lookup, ready⟩ := callees d found
        exact ⟨⟨callee, parameterNamesNodup _ found, notExtern _ found⟩, rfl, baseContext_eq,
          lookup, by
            cases tails
            · exact ready.liftTails
            · exact ready⟩)
  obtain ⟨g, gMember, rfl⟩ := List.mem_map.1 member
  have function_eq : function = g.callee.lowered.function :=
    Option.some.inj (mapped.symm.trans (each g gMember).2.1)
  subst function_eq
  have code_eq : code = g.callee.code := by
    have same := value.symm.trans g.callee.value
    injection same
  subst code_eq
  intro arguments state entryState result bodyState typed bound execution
  exact SelfTailCallee.countedMembersArrayCallRefinesAtCalls fs
    (fun d found _ hMember named => unique d found _ (List.mem_map_of_mem hMember) named)
    checkedProgramInput (fun g' found => (each g' found).1) keeps jumps
    (functions := fun _ => functions) (drops := fun _ => drops)
    (fun g' found => (each g' found).2.2)
    (checked := fun _ => checked) (excluded := fun _ => excluded)
    (fun g' found => lines _ (List.mem_map_of_mem found) _ g'.callee.value)
    within
    (fun g' found _ _ _ _ call =>
      g'.notPrimitive (Source.Model.Prim.mem_primNames (prims (each g' found).2.1 call)))
    (invariant := fun _ _ => True) (pre := fun _ _ _ => True)
    (fun _ _ objectId _ =>
      CountedDropFrees.of_released (invariant := some fun _ => True) (after := some fun _ => True)
        keeps.decrement keeps.release released bigHeaders (fun _ _ => trivial) objectId)
    (fun _ _ => fun _ _ => trivial) (fun _ _ => fun _ _ => trivial)
    (fun _ _ => fun _ _ => trivial)
    (fun _ _ _ _ _ _ => letPreserves_true)
    (fun R closedR _ _ name arguments state finalState result typed function lookup =>
      Or.elim (Source.closedCall_cases (closedR _ _ _ _ _ typed.2.1))
        (fun call =>
          CallsRefineAt.on (pre := fun _ _ _ => True) primitiveRuns name arguments state
            finalState result ⟨typed.1, prims lookup call⟩ function lookup)
        (fun ⟨d, found, named, _⟩ => absurd named (typed.2.2 d found)))
    (fun R closedR _ _ => tables R closedR _ _)
    (fun _ _ _ _ _ _ _ _ lookup _ call => Or.inl (prims lookup call))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ h hMember _ lookup => Option.some.inj (lookup.symm.trans (each h hMember).2.1))
    (fun _ => fun holds => (released holds).2.1)
    g gMember arguments state entryState result bodyState typed trivial bound execution

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header
open CertiLean.Tactic.Certify.ArrayCall (ReadTie StringsDefined arrayEntries)

/-- The source primitives of the claim: those of the source model, at `arrays = true` with the calls
of the `Array` table. -/
def releasedPrimitives (arrays : Bool) : CertiLean.Runtime.Primitives :=
  { Source.Model.prims with
    call := bif arrays then Source.Model.prims.withArrayCalls.call else Source.Model.prims.call }

/-- The tie of the claim at the ghost `ghost` and the entry world `entry`: the big numbers of the
heap are those of the ghost (`MpzTied`), every object of the heap is uncounted, stuck, or a
single-threaded constructor object, closure, big number, string, scalar array, array, thunk or
reference (`ReleasedTie`), so no count is multi-threaded and no task, promise or external object is
counted, and at `arrays = true` the read tie of the array route. -/
def ReleasedRouteTie (arrays : Bool) (program : CheckedProgram) (ghost : MpzGhost)
    (entry allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  (MpzTied ghost entry allocation state memory ∧ ReleasedTie allocation state memory) ∧
    (arrays = true → ReadTie (StringsDefined program) allocation state memory)

/-- **The claim of the contract module route with releases of owned objects of any kind** over the
base runtime `base`: for every entry world `entry` and entry heap `entryHeap`, every terminating run
of `code`, the body of `declaration` in the module `P`, from typed arguments, in the source model
`releasedPrimitives arrays` whose calls of a declaration of `P` run its body, is a
`ClightCallRunAt` of `function` under the counts and `ReleasedRouteTie arrays` at the headed ghost
`(MpzGhost.withMalloc entry entryHeap).headed`, at the runtime `contractArrayRuntimeOver base` of that
ghost and the projection identifiers `projectionIds`, from the arguments of the parameters that are
not void (`nonvoidEntries`), the arguments of the C function. The arguments have no premise but
their types. `ReleasedRouteTie` excludes every multi-threaded count and every counted task, promise
and external object, at both values of `arrays`; it allows a counted array, thunk or reference whose
header and children are at its block (`ReleasedObjects`). -/
def ReleasedModuleCallRefinesOver (arrays : Bool) (base : Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model ((releasedPrimitives arrays).closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model ((releasedPrimitives arrays).closeCalls P)) .empty
        entryState code (.returned result bodyState) →
    ClightCallRunAt
      (WithCounts 0
        (ReleasedRouteTie arrays program (MpzGhost.withMalloc entry entryHeap).headed entry))
      program (contractArrayRuntimeOver base (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- `ReleasedModuleCallRefinesOver` at the runtime of the closed theorems `dispatcher program` and
`dispatcherIds`. -/
def ReleasedModuleCallRefines (arrays : Bool) (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ReleasedModuleCallRefinesOver arrays (dispatcher program) program dispatcherIds P function
    declaration code

/-- `ReleasedModuleCallRefinesOver` at the data runtime layers over `dispatcherBase` at the
generated-main projection identifiers: the claim at the inline-closure header. -/
def HeaderReleasedModuleCallRefines (arrays : Bool) (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ReleasedModuleCallRefinesOver arrays
    (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection)
    program Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code

/-- A tie that is asked only when a flag is set has the laws of the drops when it does. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.DropsKeeps.flagged
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds tie) (flag : Bool) :
    DropsKeeps projectionIds fun allocation state memory =>
      flag = true → tie allocation state memory where
  keeps :=
    { preserve := fun _ _ _ _ _ _ held relation extension preserved on =>
        keeps.keeps.preserve (held on) relation extension preserved
      write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held relation lookup assignment on =>
        keeps.keeps.write (held on) relation lookup assignment
      freeList := fun _ _ _ _ _ _ held relation reserved freed on =>
        keeps.keeps.freeList (held on) relation reserved freed
      heap := fun _ _ _ _ held same on => keeps.keeps.heap (held on) same
      allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ held relation extension frames on =>
        keeps.keeps.allocateConstructor (held on) relation extension frames }
  increment := fun relation small step effect held on =>
    keeps.increment relation small step effect (held on)
  replaceStore := fun relation lookup references constructor above stored held on =>
    keeps.replaceStore relation lookup references constructor above stored (held on)
  decrement := fun relation step effect held on => keeps.decrement relation step effect (held on)
  release := fun relation lookup freed held on => keeps.release relation lookup freed (held on)
  preserveTarget := fun relation extension preserved held on =>
    keeps.preserveTarget relation extension preserved (held on)

/-- A tie that is asked only when a flag is set has the laws of the counted Nat arithmetic when it
does. -/
theorem _root_.CertiLean.Tactic.Header.NatArithRun.NatArithKeepsNext.flagged
    {tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : NatArithRun.NatArithKeepsNext tie) (flag : Bool) :
    NatArithRun.NatArithKeepsNext fun allocation state memory =>
      flag = true → tie allocation state memory where
  keeps := fun relation extension preserved held on =>
    laws.keeps relation extension preserved (held on)
  grows := fun n _ _ _ _ _ _ _ held relation preserved extension on =>
    laws.grows n (held on) relation preserved extension
  retained := fun _ _ _ _ _ _ _ _ _ _ _ step relation held extension preserved effect agrees
      frontier on =>
    laws.retained step relation (held on) extension preserved effect agrees frontier

namespace Closing.Input

variable {input : Input}

/--
**The members of a module with releases of owned objects of any kind refine.**

For every base runtime `base` with the adapted `lean_is_scalar` (`isScalar`), every selection of
contracts and list `natSelected` of kinds of the Nat arithmetic (`Nat.mod` included) whose slices
are in `input.program` (`sliced`, `natSliced`), every module `members` of distinct names and
parameters of distinct names (`nodups`) that declares no modeled extern (`notExtern`), and at
`arrays = true` links and members that name no operation of the `Array` table (`unlinked`,
`notArray`, `membersNotArray`) in a program whose definitions at the operations are the externals of
the table (`externals`) and that defines no operation of the table other than the reads and the owned
reads (`changes`): if at the headed ghost of `MpzGhost.withMalloc entry entryHeap` of every entry
world and entry heap every declaration of the module has a generated callee whose body is certified
at `counted = true`, `tails` and `drops` over
`input.contractModuleFunctionsNat members links selection false intIds natSelected` (`callees`) and
passes `ContractLine.checkCountedWith drops excluded checked` (`lines`), then the function that the
map gives the name of a declaration of the module refines its body
(`ReleasedModuleCallRefinesOver`). It is `ReleasedTie.moduleCallRunOn` with the calls of the modeled
externs `CalleeEntryReady.countedNatArithPrimitivesRefineAtAnd` and, at `arrays = true`, those of the
table `ArrayCall.ReadTie.tableCallsRefineAt_of_reads`. It holds for every program.
-/
theorem CalleeEntryReady.releasedModuleCallRefinesOver_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {base : Runtime.Interface} (isScalar : IsScalarRuntimeLayer.Includes base)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup} {arrays : Bool}
    (unlinked : arrays = true → ∀ op : Source.Model.ArrayOp, links.lookup op.name = none)
    (externals : arrays = true → (ArrayCallees.ofNodup input.program nodup).Externals)
    (changes : arrays = true →
      Tactic.Certify.ArrayCall.definesOps (fun op => !Tactic.Certify.ArrayCall.readOp op)
        input.program = false)
    (notArray : arrays = true →
      input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (membersNotArray : arrays = true → ∀ member ∈ members,
      member.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {drops tails : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (contractArrayRuntimeOver base (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctionsNat members links selection false intIds natSelected
                d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (contractArrayRuntimeOver base (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsNat members links selection false intIds natSelected)
              callee true [] [] tails drops callee.code)
    (nodups :
      (members.map fun member => member.declaration.name).Nodup ∧
        ∀ member ∈ members,
          (member.declaration.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection false intIds natSelected
        declaration.name = some function) :
    ReleasedModuleCallRefinesOver arrays base input.program projectionIds
      (members.map Input.declaration) function declaration code := by
  intro entry entryHeap arguments state entryState result bodyState typed bound execution
  have framed := (MpzGhost.withMalloc_framed entry entryHeap).headed
  have union := ContractLayer.includesOf_union
    (Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries)
    base (MpzGhost.withMalloc entry entryHeap).headed
  have unmapped (on : arrays = true) (op : Source.Model.ArrayOp) :
      input.contractModuleFunctionsNat members links selection false intIds natSelected
        op.name = none :=
    contractModuleFunctionsNat_arrayOp (notArray on) (membersNotArray on)
      (List.all_eq_true.mpr fun op _ => Option.isNone_iff_eq_none.mpr (unlinked on op)) op
  have declarationsNotExtern :
      ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := fun _ found => by
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp found
    exact notExtern other otherMem
  have primitiveRuns := ready.countedNatArithPrimitivesRefineAtAnd links linked (isScalar.lift _)
    sliced natSliced notExtern (intIds := intIds) (entry := entry)
    (ghost := (MpzGhost.withMalloc entry entryHeap).headed)
    (runtime := contractArrayRuntimeOver base (MpzGhost.withMalloc entry entryHeap).headed)
    (projectionIds := projectionIds)
    (union.mono fun _ found => List.mem_append_left _ (List.mem_append_left _ found))
    (union.mono fun _ found => List.mem_append_right _ found)
    (ReleasedTie.natArithKeepsNext.and
      ((Tactic.Certify.ArrayCall.ReadTie.natArithKeeps (StringsDefined input.program)).next.flagged
        arrays))
  have tie_eq : (fun allocation state memory =>
      MpzTied (MpzGhost.withMalloc entry entryHeap).headed entry allocation state memory ∧
        ReleasedTie allocation state memory ∧
          (arrays = true → ReadTie (StringsDefined input.program) allocation state memory)) =
      ReleasedRouteTie arrays input.program (MpzGhost.withMalloc entry entryHeap).headed entry := by
    funext allocation state memory
    exact propext and_assoc.symm
  rw [tie_eq] at primitiveRuns
  have names : ((members.map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]
    exact nodups.1
  have readJumps : KeepsJumpUp fun allocation state memory =>
      arrays = true → ReadTie (StringsDefined input.program) allocation state memory :=
    fun relation same extension _ agrees held on =>
      Tactic.Certify.ArrayCall.ReadTie.keepsJump _ relation same extension agrees (held on)
  refine ReleasedTie.moduleCallRunOn
    (good := ReleasedRouteTie arrays input.program
      (MpzGhost.withMalloc entry entryHeap).headed entry)
    (certified := input.programCertificate)
    (((framed.dropsKeeps projectionIds entry).and (ReleasedTie.dropsKeeps projectionIds)).and
      ((Tactic.Certify.ArrayCall.ReadTie.dropsKeeps _ projectionIds).flagged arrays))
    (KeepsJumpUp.and
      (KeepsJumpUp.and (KeepsJump.up (framed.keepsJump entry)) ReleasedTie.keepsJumpUp) readJumps)
    (fun held => held.1.2) (fun held => MpzGhost.Ties.mpzHeaders held.1.1.2) rfl
    (fun _ found _ other named => Source.eq_of_mem_of_name_eq names found other named)
    (callees entry entryHeap)
    (fun _ found => by
      obtain ⟨other, memberFound, rfl⟩ := List.mem_map.mp found
      exact nodups.2 other memberFound)
    lines declarationsNotExtern (calls := (releasedPrimitives arrays).call) ?within ?prims
    primitiveRuns ?tables member value mapped arguments state entryState result bodyState typed
    bound execution
  case within =>
    intro _ _ _ _ _ call
    cases arrays
    · exact Or.inl (Or.inl call)
    · exact Or.inl call
  case prims =>
    intro _ _ _ _ _ _ lookup call
    cases arrays
    · exact call
    · rcases call with primitive | ⟨op, named, _⟩
      · exact primitive
      · subst named
        exact nomatch (lookup.symm.trans (unmapped rfl op) : some _ = none)
  case tables =>
    intro R closedR directContext caller
    cases arrays
    · exact
        ⟨TableCallsRefineAt.of_closedCall (T := Source.Model.ArrayOp.table)
          (fun _ _ _ _ _ call => call) closedR,
          TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
          (fun _ _ _ _ _ call => call) closedR⟩
    · have reads := Tactic.Certify.ArrayCall.ReadTie.tableCallsRefineAt_of_reads
        (directContext := directContext) (caller := caller) (projectionIds := projectionIds)
        ((framed.dropsKeeps projectionIds entry).and
          (ReleasedTie.dropsKeeps projectionIds)).increment
        (union.mono fun _ found => List.mem_append_left _ (List.mem_append_right _ found))
        (externals rfl).defines closedR (changes rfl)
      have read_eq : (fun allocation state memory =>
          (MpzTied (MpzGhost.withMalloc entry entryHeap).headed entry allocation state memory ∧
            ReleasedTie allocation state memory) ∧
              ReadTie (StringsDefined input.program) allocation state memory) =
          ReleasedRouteTie true input.program (MpzGhost.withMalloc entry entryHeap).headed
            entry := by
        funext allocation state memory
        exact propext ⟨fun held => ⟨held.1, fun _ => held.2⟩, fun held => ⟨held.1, held.2 rfl⟩⟩
      rw [read_eq] at reads
      exact ⟨reads,
        TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
          (fun op _ _ _ _ call => Source.Model.NatCallOp.call_of_withArrayCalls op call) closedR⟩

end Closing.Input

end CertiLean.EndToEnd
