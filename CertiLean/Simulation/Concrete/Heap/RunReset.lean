/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CountedJoin
import CertiLean.Simulation.Concrete.Heap.DeleteReset
import CertiLean.Runtime.RefCount.LastReference

/-!
# The counted run of a `resetjp` join point

Lean's reset expansion of an owned discriminant `x` whose cell a constructor of the same size
reuses declares a join point `resetjp t f := body` and continues with the switch
`let c := isShared x; cases c` that `Source.Ownership.resetSwitchOf?` reads: the fast arm (count
`1`) releases the fields of `x` that the reuse overwrites and jumps with `jmp resetjp x c`, the
slow arm increments the fields that the new value keeps, decrements `x` and jumps with
`jmp resetjp ◾ c`.

* `LocatedEntryRelation.countedResetJoinRecursive`: such a join declaration `.jp decl next` has a
  counted simulation at `fact`, under lexical entries anchored at `root`, from headroom
  `headroom`, when the body of the join point has one at the fact `bodyFact` from headroom
  `headroom - masked.length` (`masked`: the variables that the slow arm increments) under the join
  environment that contains `decl`, after every jump of either arm. The steps: the `jp` step
  (`CountedLocatedRecursiveWith.joinPoint`), the switch (`countedResetSwitchRecursive`), the fast
  arm (`countedReleasedFieldsRecursive`, which enters at `DeleteLive x`), the slow arm
  (`countedMaskedFieldsRecursive`, which uses one unit of headroom per increment) and the two jumps
  (`JumpStructuralEnvironment.countedJumpRecursive`, whose selected join is `decl`), the fast one
  at the smaller headroom (`CountsReady.mono`).

It holds for every program, every join point whose continuation `resetSwitchOf?` reads, every
fact along the two arms and every body of the join point; the reuse of the cell in the body (the
`oset` stores and the `reusejp` jump) is the premise `bodyRecursive`.

* `Runtime.OwnedPersistentReady.constructor_of_owned`: the object of an owned local of a run on
  owned locals is a constructor, the premise `constructor` of `countedResetJoinRecursive` at that
  fact when the discriminant `x` is owned. `Runtime.OwnedLocalsReady.isShared_write` keeps
  `OwnedLocalsReady` across the write of the `isShared` result, for the premise `kept`.
* `LocatedEntryRelation.countedMaskedFieldsOwned`: the slow arm `(inc z)*; dec x; jmp j ◾ c` of
  the reset switch, at owned locals that are `OwnedLocalsReady` with borrowed locals that hold
  every `z` (`IncrementsIn`), for every jump into the join point. Its steps are
  `MaskedOwnedFact.increment`, `MaskedOwnedFact.ready` and `MaskedOwnedFact.jump`, which are also
  the premises `increment`, `ready` and `slowReleased` of `countedResetJoinRecursive` at
  `slowFact := MaskedOwnedFact borrowed x`. `MaskedOwnedFact.entry` is the premise `slowEntry`
  when every incremented local is borrowed (`IncrementsIn.of_maskedFields`).

Scope of `projected`: the final decrement of a released field `u` must be `DecrementReady u` while
`x` still names the field. That holds of a tagged scalar, an uncounted object, a shared object
and a constructor of count `1` whose fields the release keeps (`KeptFields`). It does not hold
of a constructor of count `1` whose release frees one of its own fields: `ReleaseReady` also
counts the reference of `x` to the field (`State.heapRefs`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.Simulation
open Lean.Compiler.LCNF

namespace LocatedEntryRelation

open Lean
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The reset join point.** A join declaration `jp resetjp t f := decl.value; next` whose
continuation `next` is the switch `let c := isShared x; cases c` that `resetSwitchOf?` reads (`sw`)
has a counted simulation at `fact`, under lexical entries anchored at `root`, from `headroom`, when
the premises of `countedResetSwitchRecursive` hold for the switch (`declarationType`,
`discriminantType`, `constructor`, `kept`); the fast arm, an alternative of the switch that
`releasedFields` parses, entered at `keptFact ∧ DeleteLive x`
(`fastEntry`, from the fact `keptFact ∧ ExclusiveLive x` of the switch by
`ExclusiveLive.deleteLive`), meets those of `countedReleasedFieldsRecursive` at the facts
`fastFact` of its codes (`objectType`, `projected`, `released`); the slow arm, entered at
`keptFact` (`slowEntry`), meets
those of `countedMaskedFieldsRecursive` at the facts `slowFact` (`increment`, `ready`,
`slowReleased`) and increments at most `headroom` variables (`room`); every binding of the
parameters of `decl` by a jump of the fast arm (`fastBound`) or the slow arm (`slowBound`) gives
`bodyFact`; and the body `decl.value` has a simulation at `bodyFact` from `headroom -
sw.masked.length` under the join environment that contains `decl`, followed by the lowered join
points of each emitted lowering of the body (`bodyRecursive`). The fast arm's projection
identifiers are those of the generated inline header (`projection_eq`).
-/
theorem countedResetJoinRecursive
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
    {primitives : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {root : Option LexicalRoot} {headroom : Nat}
    {fact keptFact bodyFact : Runtime.State → Prop}
    {fastFact slowFact : Code .impure → Runtime.State → Prop}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (constructor :
      ∀ {source : Runtime.State}, fact source →
        ∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
          source.read sw.origin = some (.heap address) → source.heap address = some object →
            ∃ objectFields usizeFields scalarBytes,
              object.payload = .constructor objectFields usizeFields scalarBytes)
    (kept :
      ∀ {source : Runtime.State} {object result : Runtime.Value},
        fact source → source.read sw.origin = some object →
          CertiLean.Runtime.IsShared object source source result →
            keptFact (source.write sw.check result))
    (fastEntry :
      ∀ {code : Code .impure}, Source.Ownership.IsAlternative next code →
        Source.Ownership.releasedFields decl.fvarId sw.origin sw.check fuel code =
          some sw.released →
        ∀ {source : Runtime.State}, keptFact source →
          CertiLean.Runtime.DeleteLive sw.origin source → fastFact code source)
    (objectType :
      ∀ {declaration : LetDecl .impure} {index : Nat} {rest : Code .impure}
        {source : Runtime.State}, declaration.value = .oproj index sw.origin →
        fastFact (.let declaration (.dec declaration.fvarId 1 true false none rest)) source →
        Direct.isObjectType declaration.type = true)
    (projected :
      ∀ {declaration : LetDecl .impure} {index : Nat} {rest : Code .impure}
        {source : Runtime.State} {object result : Runtime.Value},
        declaration.value = .oproj index sw.origin →
        fastFact (.let declaration (.dec declaration.fvarId 1 true false none rest)) source →
        source.read sw.origin = some object →
        CertiLean.Runtime.ObjectProjection index object source source result →
        DecrementReady declaration.fvarId (source.write declaration.fvarId result))
    (released :
      ∀ {declaration : LetDecl .impure} {index : Nat} {rest : Code .impure}
        {source later : Runtime.State} {object result : Runtime.Value},
        declaration.value = .oproj index sw.origin →
        fastFact (.let declaration (.dec declaration.fvarId 1 true false none rest)) source →
        source.read sw.origin = some object →
        CertiLean.Runtime.ObjectProjection index object source source result →
        CertiLean.Runtime.ReferenceDecrement result 1 true false none
          (source.write declaration.fvarId result) later →
        fastFact rest later)
    (slowEntry :
      ∀ {code : Code .impure},
        Source.Ownership.maskedFields decl.fvarId sw.origin sw.check fuel code = some sw.masked →
        ∀ {source : Runtime.State}, keptFact source → slowFact code source)
    (increment :
      ∀ {z : FVarId} {rest : Code .impure} {source later : Runtime.State}
        {value : Runtime.Value},
        slowFact (.inc z 1 true false rest) source → source.read z = some value →
          CertiLean.Runtime.Increment value 1 true false source later →
            CountsFit 1 source → slowFact rest later)
    (ready :
      ∀ {args : Array (Arg .impure)} {source : Runtime.State},
        args.toList = [.erased, .fvar sw.check] →
        slowFact (.dec sw.origin 1 true false none (.jmp decl.fvarId args)) source →
          DecrementReady sw.origin source)
    (slowReleased :
      ∀ {args : Array (Arg .impure)} {source later : Runtime.State} {value : Runtime.Value},
        args.toList = [.erased, .fvar sw.check] →
        slowFact (.dec sw.origin 1 true false none (.jmp decl.fvarId args)) source →
          source.read sw.origin = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
            slowFact (.jmp decl.fvarId args) later)
    (room : sw.masked.length ≤ headroom)
    (fastBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar sw.origin, .fvar sw.check] →
        ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          fastFact (.jmp decl.fvarId args) state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) decl.params.toList values state =
            some boundState →
          bodyFact boundState)
    (slowBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.erased, .fvar sw.check] →
        ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          slowFact (.jmp decl.fvarId args) state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) decl.params.toList values state =
            some boundState →
          bodyFact boundState)
    (bodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context decl.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl) sourceResult
              resultRelation decl.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady (headroom - sw.masked.length),
                  fun _ sourceState _ => bodyFact sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.jp decl next) root := by
  -- Every jump of an arm selects `decl` in the extended join environment.
  have selected :
      ∀ {declaration : FunDecl .impure},
        sourceJoins.insert decl decl.fvarId = some declaration → declaration = decl := by
    intro declaration lookup
    have found : sourceJoins.insert decl decl.fvarId = some decl := by simp [JoinEnv.insert]
    exact Option.some.inj (lookup.symm.trans found)
  have jumpAt :
      ∀ {jumpFact : Runtime.State → Prop} {args : Array (Arg .impure)},
        (∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          jumpFact state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) decl.params.toList values state =
            some boundState →
          bodyFact boundState) →
        CountedLocatedRecursiveWith program runtime primitives ids.release.projection
          directContext lowered functionContinuation executionContinuation targetLocals
          rootAllocation reserved rootMemory (sourceJoins.insert decl) sourceResult
          resultRelation (headroom - sw.masked.length) jumpFact (.jmp decl.fvarId args) root := by
    intro jumpFact args bound
    exact structural.countedJumpRecursive argumentsEnvironment boxHeader
      (fun lookup => by obtain rfl := selected lookup; exact bound)
      (fun lookup => by obtain rfl := selected lookup; exact bodyRecursive)
  have lower :
      ∀ {jumpFact : Runtime.State → Prop} {code : Code .impure},
        CountedLocatedRecursiveWith program runtime primitives ids.release.projection
          directContext lowered functionContinuation executionContinuation targetLocals
          rootAllocation reserved rootMemory (sourceJoins.insert decl) sourceResult
          resultRelation (headroom - sw.masked.length) jumpFact code root →
        CountedLocatedRecursiveWith program runtime primitives ids.release.projection
          directContext lowered functionContinuation executionContinuation targetLocals
          rootAllocation reserved rootMemory (sourceJoins.insert decl) sourceResult
          resultRelation headroom jumpFact code root := by
    intro jumpFact code recursive valid avoids below unreserved _ _ _ _ _ located counts holds
    exact recursive valid avoids below unreserved located
      (counts.mono (Nat.sub_le headroom sw.masked.length)) holds
  refine CountedLocatedRecursiveWith.joinPoint ?_
  refine countedResetSwitchRecursive (keptFact := keptFact) switch checkedProgramInput exclusive
    objectLayout namesNodup functionNames compatibility declarationType discriminantType
    constructor kept (fun alternative parsed => ?_) (fun parsed => ?_)
  · have arm := countedReleasedFieldsRecursive (fact := fastFact) (root := root)
      (headroom := headroom) certificate composites_eq includes decrementRefinement
      checkedProgramInput decrementHeader functionNames compatibility objectType projected
      released
      (fun {args} shape => by rw [← projection_eq]; exact lower (jumpAt (fastBound shape)))
      parsed
    rw [← projection_eq] at arm
    intro valid avoids below unreserved _ _ _ _ _ located counts holds
    exact arm valid avoids below unreserved located counts
      (fastEntry alternative parsed holds.1
        (CertiLean.Runtime.ExclusiveLive.deleteLive holds.2.1))
  · have arm := countedMaskedFieldsRecursive (fact := slowFact) (root := root)
      (headroom := headroom - sw.masked.length) includes decrementRefinement checkedProgramInput
      incrementHeader decrementHeader directTarget functionNames increment ready slowReleased
      (fun {args} shape => jumpAt (slowBound shape)) parsed
    rw [Nat.sub_add_cancel room] at arm
    intro valid avoids below unreserved _ _ _ _ _ located counts holds
    exact arm valid avoids below unreserved located counts (slowEntry parsed holds.1)

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Runtime

/-- **The object of an owned local is a constructor.** At `OwnedPersistentReady owned borrowed
persistent`, the heap object of an owned local is a constructor: the owned locals reach only
single-threaded objects (`OwnedSingleThreaded`), and every object that they reach is uncounted or
a constructor (`ReleaseReady`). -/
theorem OwnedPersistentReady.constructor_of_owned {owned borrowed persistent : List Lean.FVarId}
    {state : State} {objectId : Lean.FVarId} {address : Address} {object : HeapObject}
    (ready : OwnedPersistentReady owned borrowed persistent state) (member : objectId ∈ owned)
    (read : state.read objectId = some (.heap address))
    (lookup : state.heap address = some object) :
    ∃ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes := by
  have reached := ready.reached (.inl member) read
  obtain ⟨found, foundLookup, counted⟩ := ready.1 address reached
  obtain ⟨single, references, singleLookup, singleCount⟩ := ready.2.2.2.2.2.2 address reached
  have same : found = single := Option.some.inj (foundLookup.symm.trans singleLookup)
  have object_eq : object = found := Option.some.inj (lookup.symm.trans foundLookup)
  rcases counted with uncounted | ⟨_, _, cascades, _⟩
  · rw [same, singleCount] at uncounted
    cases uncounted
  · rcases cascades with ⟨objectFields, usizeFields, scalarBytes, payload⟩ | ⟨closures, _⟩
    · exact ⟨objectFields, usizeFields, scalarBytes, object_eq ▸ payload⟩
    · cases closures

/-- **The `isShared` result keeps the owned locals ready.** Writing the result of `isShared` to a
local that is not an owned local keeps `OwnedLocalsReady`: the result is a scalar (`IsShared`), so
`OwnedLocalsReady.write` applies. -/
theorem OwnedLocalsReady.isShared_write {owned borrowed : List Lean.FVarId} {state : State}
    {checkId : Lean.FVarId} {object result : Value}
    (ready : OwnedLocalsReady owned borrowed state)
    (fresh : ∀ other ∈ owned, other.name ≠ checkId.name)
    (shared : IsShared object state state result) :
    OwnedLocalsReady owned borrowed (state.write checkId result) := by
  cases shared
  exact ready.write fresh (fun _ impossible => by cases impossible)

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.Simulation
open Lean.Compiler.LCNF

/-- `IncrementsIn borrowed x code`: `code` is a run of `inc z` of locals `z` of `borrowed` in front
of `dec x; jmp j args`. -/
inductive IncrementsIn (borrowed : List Lean.FVarId) (x : Lean.FVarId) : Code .impure → Prop
  | dec {j : Lean.FVarId} {args : Array (Arg .impure)} :
      IncrementsIn borrowed x (.dec x 1 true false none (.jmp j args))
  | inc {z : Lean.FVarId} {next : Code .impure} :
      z ∈ borrowed → IncrementsIn borrowed x next →
      IncrementsIn borrowed x (.inc z 1 true false next)

/-- The fact along the slow arm of the reset switch at owned locals: the rest of the arm is a run
of increments of borrowed locals in front of `dec x; jmp j args` (`IncrementsIn`) and `x` is one
of some owned locals that are `OwnedLocalsReady` with `borrowed`, or the rest is a jump. -/
abbrev MaskedOwnedFact (borrowed : List Lean.FVarId) (x : Lean.FVarId) (code : Code .impure)
    (source : CertiLean.Runtime.State) : Prop :=
  (IncrementsIn borrowed x code ∧
      ∃ owned, x ∈ owned ∧ CertiLean.Runtime.OwnedLocalsReady owned borrowed source) ∨
    ∃ target args, code = .jmp target args

/-- An increment `inc z` of the slow arm keeps `MaskedOwnedFact`: `z` is borrowed, and the
increment adds an owned copy of it with the room that `CountsFit 1` gives
(`OwnedLocalsReady.increment`). -/
theorem MaskedOwnedFact.increment {borrowed : List Lean.FVarId} {x z : Lean.FVarId}
    {rest : Code .impure} {source later : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (holds : MaskedOwnedFact borrowed x (.inc z 1 true false rest) source)
    (read : source.read z = some value)
    (step : CertiLean.Runtime.Increment value 1 true false source later)
    (fits : CountsFit 1 source) : MaskedOwnedFact borrowed x rest later := by
  rcases holds with ⟨typed, owned, member, ownedReady⟩ | ⟨_, _, impossible⟩
  · cases typed with
    | inc borrowedMember nextTyped =>
        refine Or.inl ⟨nextTyped, _, List.mem_append_right _ member,
          ownedReady.increment (.inr borrowedMember) read ?_ step⟩
        intro address object references _ lookup counted
        have room := fits address object lookup
        rw [counted] at room
        exact room
  · cases impossible

/-- The final `dec x` of the slow arm is ready at `MaskedOwnedFact`: `x` is an owned local of an
`OwnedLocalsReady` frame (`DecrementReady.of_ownedLocalsReady`). -/
theorem MaskedOwnedFact.ready {borrowed : List Lean.FVarId} {x j : Lean.FVarId}
    {args : Array (Arg .impure)} {source : CertiLean.Runtime.State}
    (holds : MaskedOwnedFact borrowed x (.dec x 1 true false none (.jmp j args)) source) :
    DecrementReady x source := by
  rcases holds with ⟨-, owned, member, ownedReady⟩ | ⟨_, _, impossible⟩
  · exact DecrementReady.of_ownedLocalsReady ownedReady member
  · cases impossible

/-- Every jump satisfies `MaskedOwnedFact`. -/
theorem MaskedOwnedFact.jump {borrowed : List Lean.FVarId} {x j : Lean.FVarId}
    {args : Array (Arg .impure)} {source : CertiLean.Runtime.State} :
    MaskedOwnedFact borrowed x (.jmp j args) source :=
  Or.inr ⟨_, _, rfl⟩

/-- Every slow arm that `maskedFields j x c` parses, whose incremented locals `masked` are all
borrowed, is `IncrementsIn borrowed x` (`maskedFields_induction`). -/
theorem IncrementsIn.of_maskedFields {borrowed : List Lean.FVarId} {j x c : Lean.FVarId}
    {fuel : Nat} {code : Code .impure} {masked : List Lean.FVarId}
    (parsed : Source.Ownership.maskedFields j x c fuel code = some masked)
    (borrowedMasked : ∀ z ∈ masked, z ∈ borrowed) : IncrementsIn borrowed x code :=
  Source.Ownership.maskedFields_induction
    (motive := fun code masked => (∀ z ∈ masked, z ∈ borrowed) → IncrementsIn borrowed x code)
    (fun next all => .inc (all _ (by simp)) (next fun z member => all z (by simp [member])))
    (fun _ _ => .dec) parsed borrowedMasked

/-- The entry of the slow arm: at a parsed slow arm whose incremented locals are all borrowed,
`MaskedOwnedFact` holds at every state where `x` is one of some owned locals that are
`OwnedLocalsReady` with `borrowed`. -/
theorem MaskedOwnedFact.entry {borrowed : List Lean.FVarId} {j x c : Lean.FVarId}
    {fuel : Nat} {code : Code .impure} {masked : List Lean.FVarId}
    {source : CertiLean.Runtime.State}
    (parsed : Source.Ownership.maskedFields j x c fuel code = some masked)
    (borrowedMasked : ∀ z ∈ masked, z ∈ borrowed)
    (ready : ∃ owned, x ∈ owned ∧ CertiLean.Runtime.OwnedLocalsReady owned borrowed source) :
    MaskedOwnedFact borrowed x code source :=
  Or.inl ⟨IncrementsIn.of_maskedFields parsed borrowedMasked, ready⟩

namespace LocatedEntryRelation

open Lean

/--
**The slow arm of the reset switch on owned locals.** Every arm `(inc z)*; dec x; jmp j ◾ c` that
`maskedFields j x c` parses, with the list `masked` of the locals that it increments, all of them
in `borrowed` (`IncrementsIn`), has a counted simulation from `headroom + masked.length` under
lexical entries anchored at `root`, at every state where `x` is one of some owned locals that are
`OwnedLocalsReady` with the borrowed locals `borrowed`, when every jump `jmp j ◾ c` has one from
`headroom` (`jump`). Each `inc z` adds an owned copy of `z` with the room that the headroom gives
(`OwnedLocalsReady.increment`), and the `dec x` of an owned local is ready
(`DecrementReady.of_ownedLocalsReady`); the rest is `countedMaskedFieldsRecursive`.
-/
theorem countedMaskedFieldsOwned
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {j x c : FVarId} {root : Option LexicalRoot}
    {headroom : Nat} {borrowed : List FVarId}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (jump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.erased, .fvar c] →
        CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
          lowered functionContinuation executionContinuation targetLocals rootAllocation
          reserved rootMemory sourceJoins sourceResult resultRelation headroom
          (fun _ => True) (.jmp j args) root)
    {fuel : Nat} {code : Code .impure} {masked : List FVarId}
    (parsed : Source.Ownership.maskedFields j x c fuel code = some masked)
    (typed : IncrementsIn borrowed x code) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + masked.length)
      (fun source =>
        ∃ owned, x ∈ owned ∧ CertiLean.Runtime.OwnedLocalsReady owned borrowed source)
      code root := by
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact countedMaskedFieldsRecursive (j := j) (c := c)
    (fact := MaskedOwnedFact borrowed x)
    includes decrementRefinement checkedProgramInput incrementHeader decrementHeader directTarget
    functionNames
    (fun holds read step fits => MaskedOwnedFact.increment holds read step fits)
    (fun _ holds => MaskedOwnedFact.ready holds)
    (fun _ _ _ _ => MaskedOwnedFact.jump)
    (fun {args} shape => by
      intro valid avoids below unreserved _ _ _ _ _ located counts _
      exact jump shape valid avoids below unreserved located counts trivial)
    parsed valid avoids below unreserved located counts (Or.inl ⟨typed, holds⟩)

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
