/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.BoxedLocals

/-!
# Constructor steps of a covered body

A constructor `let` of a covered body keeps the covered fact and the counts
(`CoveredFact.constructorLet`), with the scalar stores after it (`ScalarSetChain`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}

/-- A constructor allocation keeps room for increments by `headroom` in total when the count 1 of
the new object has it (`1 + headroom < 2 ^ 31`). -/
theorem CountsFit.allocateConstructor {headroom : Nat} {state : CertiLean.Runtime.State}
    (fits : CountsFit headroom state) (room : 1 + headroom < 2 ^ 31) (info : CtorInfo)
    (fields : List CertiLean.Runtime.Value) :
    CountsFit headroom (state.allocateConstructor info fields).1 :=
  fits.allocate room

/-- A constructor `let y := ctor info xs` with a runtime field, whose arguments `xs` are the owned
locals `consumed` of object type, keeps `OwnedLocalsCovered`, `ChildrenPresent` and
`State.KindHeap kind` at every payload kind `kind` that holds of every constructor payload, from a
state with no unboxed scalar in an owned local of object type (`ObjectLocalsBoxed`), with `y` an
owned local in the place of `consumed` (the other owned locals are `kept`): the values of
`consumed` move into the new object (`OwnedLocalsCovered.allocateConstructor`), and, being of
object type, are tagged scalars or present objects, so the new object's children are present
(`ChildrenPresent.allocateConstructor`); the new object is a constructor
(`State.KindHeap.allocateConstructor`). -/
theorem CoveredFact.constructorLet_kindHeap {frame : List CertiLean.Runtime.Value}
    {owned consumed kept : List FVarId} {declaration : LetDecl .impure} {info : CtorInfo}
    {arguments : Array (Arg .impure)} {kind : CertiLean.Runtime.Payload → Prop}
    (valueShape : declaration.value = .ctor info arguments)
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (objectTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (reorder : owned.Perm (consumed ++ kept))
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds :
      CertiLean.Runtime.OwnedLocalsCovered frame owned state ∧
        CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.KindHeap kind)
    (constructor : ∀ objectFields usizeFields scalarBytes,
      kind (.constructor objectFields usizeFields scalarBytes))
    (boxed : ObjectLocalsBoxed directContext owned state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    CertiLean.Runtime.OwnedLocalsCovered frame (declaration.fvarId :: kept)
        ((Runtime.model primitives).write evaluatedState declaration.fvarId value) ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent
        ((Runtime.model primitives).write evaluatedState declaration.fvarId value) ∧
      CertiLean.Runtime.State.KindHeap kind
        ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  rw [valueShape] at evaluation
  obtain ⟨values, argumentsEvaluation, allocation⟩ :=
    (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
  rw [arguments_eq] at argumentsEvaluation
  have values_eq := EvalArgs.filterMap_read argumentsEvaluation
  have allocated :
      state.allocateConstructor info (consumed.filterMap state.read) = (evaluatedState, value) := by
    rw [← values_eq]
    exact CertiLean.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
  have ready : CertiLean.Runtime.OwnedLocalsCovered frame (consumed ++ kept) state :=
    holds.1.perm reorder
  have present :
      ∀ field ∈ consumed.filterMap state.read,
        CertiLean.Source.Ownership.Invariant.PresentValue state field := by
    intro field member
    obtain ⟨id, idMember, read⟩ := List.mem_filterMap.mp member
    cases field with
    | tagged _ => trivial
    | heap address =>
        exact ready.live address
          (List.mem_append_left _
            (List.mem_filterMap.mpr ⟨id, List.mem_append_left _ idMember, read⟩))
    | scalar scalar =>
        obtain ⟨type, lookup, objectType⟩ := objectTypes id idMember
        rw [boxed (reorder.symm.subset (List.mem_append_left _ idMember)) read lookup] at objectType
        cases objectType
  have covered := ready.allocateConstructor holds.2.1 info fresh
  have children := holds.2.1.allocateConstructor present info
  have cascade := holds.2.2.allocateConstructor constructor info (consumed.filterMap state.read)
  have value_eq : value = .heap state.next := (congrArg Prod.snd allocated).symm
  rw [allocated] at covered children cascade
  subst value_eq
  exact ⟨covered, children.write _ _, cascade.write _ _⟩

/-- A constructor `let y := ctor info xs` with a runtime field, whose arguments `xs` are the owned
locals `consumed` of object type, keeps the covered fact, with `y` an owned local in the place of
`consumed`: `CoveredFact.constructorLet_kindHeap` at constructor payloads. -/
theorem CoveredFact.constructorLet {frame : List CertiLean.Runtime.Value}
    {owned consumed kept : List FVarId} {declaration : LetDecl .impure} {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (objectTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (reorder : owned.Perm (consumed ++ kept))
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : CoveredFact frame owned state) (boxed : ObjectLocalsBoxed directContext owned state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    CoveredFact frame (declaration.fvarId :: kept)
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  have later :=
    CoveredFact.constructorLet_kindHeap (kind := CertiLean.Runtime.Payload.Constructor)
      valueShape arguments_eq reference objectTypes reorder fresh
      ⟨holds.1, holds.2.1, holds.2.2.kindHeap⟩ (fun _ _ _ => ⟨_, _, _, rfl⟩) boxed evaluation
  exact ⟨later.1, later.2.1, later.2.2.cascadeHeap⟩

/-- A constructor `let y := ctor info xs` with a runtime field, followed by the front chain of
scalar and `size_t` stores into the new object (`ScalarSetChain.strip`), from `fact` to `nextFact`:
`countedReferenceConstructorLetStripRecursiveWith` at the further premise `True`
(`countedOfTrueStep`), whose transport from a typed state is `transport` and whose stores keep
`nextFact` (`scalarFact`, `usizeFact`). -/
theorem LocatedEntryRelation.countedConstructorLetStripRecursive
    {functionDeclaration : Decl .impure}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure} {next : Code .impure} {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    {fact nextFact : Runtime.State → Prop}
    (transport :
      ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
        fact state → SourceStateTyped directContext state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (scalarFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value}
        {wordIndex offset : Nat} {type : Expr},
        nextFact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            nextFact later)
    (usizeFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value} {index : Nat},
        nextFact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            nextFact later)
    {root : Option LexicalRoot}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact
        (ScalarSetChain.strip declaration.fvarId next) root) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) root :=
  countedOfTrueStep
    (LocatedEntryRelation.countedReferenceConstructorLetStripRecursiveWith includes
      setterIncludes ⟨checkedProgramInput, directContext_eq, functionNames⟩ setterHeader setters
      littleEndian valueShape reference room transport (extra := fun _ _ _ => True)
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      scalarFact usizeFact)
    nextRecursive

/-- A run of a chain of stores into `target` (`ScalarSetChain`) followed by `tail` runs the
stores, which keep `fact` (`scalarFact`, `usizeFact`), then `tail`. -/
theorem ScalarSetChain.exec_tail {fact : CertiLean.Runtime.State → Prop}
    (scalarFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value}
        {wordIndex offset : Nat} {type : Expr},
        fact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            fact later)
    (usizeFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value} {index : Nat},
        fact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later → fact later)
    {target : FVarId} {tail code : Code .impure} {joins : JoinEnv}
    {state : CertiLean.Runtime.State} {result : ExecResult (Runtime.model primitives)}
    (chain : ScalarSetChain target tail code) (holds : fact state)
    (execution : Exec (Runtime.model primitives) joins state code result) :
    ∃ later, fact later ∧ Exec (Runtime.model primitives) joins later tail result := by
  induction chain generalizing state with
  | nil => exact ⟨state, holds, execution⟩
  | scalarSet _ _ _ ih =>
      obtain ⟨_, _, _, -, -, step, nextExecution⟩ :=
        (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp execution
      exact ih (scalarFact holds step) nextExecution
  | usizeSet _ _ ih =>
      obtain ⟨_, _, _, -, -, step, nextExecution⟩ :=
        (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp execution
      exact ih (usizeFact holds step) nextExecution

/-- A chain of stores (`ScalarSetChain`) whose tail has no `del` has no `del`. -/
theorem ScalarSetChain.delFree {target : FVarId} {tail code : Code .impure}
    (chain : ScalarSetChain target tail code) (free : CertiLean.DelFree tail) :
    CertiLean.DelFree code := by
  induction chain with
  | nil => exact free
  | scalarSet _ _ _ ih => exact .sset ih
  | usizeSet _ _ ih => exact .uset ih

end CertiLean.CompCert.V318.Concrete.Runtime
