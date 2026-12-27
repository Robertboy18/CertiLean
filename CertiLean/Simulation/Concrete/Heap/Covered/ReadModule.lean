/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.Above

/-!
# Modules of covered bodies after reads, from warm caller worlds

A module whose bodies are covered after reads of ground statics and once cells
(`CoveredReadReady`) runs from the caller worlds of a premise `above` that places the statics and
warms the cells, and so do the calls between its declarations. This module states the call knot
of such modules, for every program, module, premise and pair of tables:

* `CoveredReadReady.withCall`: `CoveredReadReady` at another call relation.
* `CoveredReadReady.returns`: the source half, as `CoveredRunReady.returns`, when the calls of the
  read names keep the state.
* `CoveredCallAbove above projectionIds signature values state finalState result`: the outcome
  `CoveredCall` of a call, with the top-level counted call from the caller worlds with `above` and
  valid reserved blocks (`CountedClightCallReturnAt`) in place of every caller world, from the
  arguments of the non-void parameters (`nonvoidEntries`).
* `CoveredCallAbove.allArguments`: the same outcome with the counted call from all the arguments.
* `CoveredCallRunsAbove.of_calls`: calls of the signatures with the outcome `CoveredCallAbove` are
  `CoveredCallRunsAbove above` (`CoveredCallAbove.allArguments`,
  `CountedClightCallReturnAt.callRunAbove`).
* `CoveredReadModule above projectionIds primitives P signatures pointers cells value`: the
  premises of `CoveredModule` with `CoveredReadReady` bodies at the tables, `above` passing to
  later worlds and larger reserved sets and placing the tables at every callee, the calls of the
  read names in `primitives` returning their values, and no declaration of `P` with a read name.
* `CoveredReadModule.coveredCalls`, `CoveredReadModule.coveredCallRunsAbove`: the closed calls of
  such a module have the outcome `CoveredCallAbove` and so are `CoveredCallRunsAbove above`. By
  `Source.closedCall_induction`, together with the reads of the read names (which are primitive
  calls): the callee's body runs from `CoveredFact.bindParams`, its target half is
  `CoveredReadReady.countedClightCallReturnAbove` and its source half `CoveredReadReady.returns`.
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

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

/-- `CoveredReadReady` at another call relation: the reads do not mention the calls, and the
covered body is `CoveredRunReady.withCall`. -/
theorem CoveredReadReady.withCall
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {owned : List FVarId} {code : Code .impure}
    (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (ready :
      CoveredReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned code) :
    CoveredReadReady certified program runtime projectionIds { primitives with call := call }
      directContext returnType caller signatures frame finalHeadroom pointers cells headroom owned
      code := by
  induction ready with
  | covered ready => exact .covered (ready.withCall call)
  | groundRead a b c d e f g h i j k fresh _ ih => exact .groundRead a b c d e f g h i j k fresh ih
  | onceRead a b c d e f g h i j k l m n o p q r s t fresh _ ih =>
      exact .onceRead a b c d e f g h i j k l m n o p q r s t fresh ih

/-- The source half of a `CoveredReadReady` body, as `CoveredRunReady.returns`: a run from the
covered fact and room for its headroom below the largest count (`bounded`) returns at `Entry` for
the result and the frame, in the heap scope, with room for its final headroom, when the calls of the
read names keep the state (`reads`, `onceReads`), and from `ObjectLocalsBoxed` it returns no unboxed
scalar at an object result type. Each read writes a local that no owned local names. -/
theorem CoveredReadReady.returns
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {owned : List FVarId} {code : Code .impure} {joins : JoinEnv}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result → finalState = state)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result → finalState = state)
    (ready :
      CoveredReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned code)
    (fact : CoveredFact frame owned state) (boxed : ObjectLocalsBoxed directContext owned state)
    (fits : CountsFit headroom state) (bounded : 1 + headroom < 2 ^ 31)
    (execution :
      Exec (Runtime.model primitives) joins state code (.returned result finalState)) :
    CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
      finalState.CascadeHeap ∧ CountsFit finalHeadroom finalState ∧
      (Direct.isObjectType returnType = true →
        ∀ scalar, result ≠ .scalar scalar) := by
  induction ready generalizing state with
  | covered ready => exact ready.returns contract fact boxed fits bounded execution
  | groundRead member valueShape _ _ _ _ _ _ _ _ _ fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨_, _, called⟩ := Source.evalLet_fap_inv evaluation
      obtain rfl := reads _ member called
      exact ih ⟨fact.1.write fresh, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write_fresh fresh) (fits.write _ _) nextExecution
  | onceRead member valueShape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨_, _, called⟩ := Source.evalLet_fap_inv evaluation
      obtain rfl := onceReads _ member called
      exact ih ⟨fact.1.write fresh, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write_fresh fresh) (fits.write _ _) nextExecution

/-- The outcome of a covered call from the caller worlds of `above`: `CoveredCall` with the
top-level counted call of the generated function from the caller worlds with `above` and valid
reserved blocks (`CountedClightCallReturnAt`), from the Clight values of the arguments of the
non-void parameters (`nonvoidEntries`), so that it says something also when a parameter is void. -/
def CoveredCallAbove (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (signature : CountedSignature certified program runtime)
    (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
    ∀ frame : List CertiLean.Runtime.Value,
      CertiLean.Source.Ownership.Invariant.Entry
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame)
          state state →
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap →
      (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome) →
      (ParametersTyped signature.callee.declaration.params.toList values →
        ∀ headroom, 1 + (headroom + signature.cost) < 2 ^ 31 →
          CountedClightCallReturnAt
            (fun reserved allocation memory =>
              above reserved allocation memory ∧
                ∀ block, reserved block → memory.validBlock block)
            program runtime projectionIds signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
            headroom (nonvoidEntries signature.callee.declaration.params.toList values) state
            finalState result) ∧
      ∀ headroom, CountsFit (headroom + signature.cost) state →
        CertiLean.Runtime.ObjectArgumentsBoxed
          (signature.callee.declaration.params.toList.map fun parameter =>
            Direct.isObjectType parameter.type) values →
        1 + (headroom + signature.cost) < 2 ^ 31 →
        CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
          CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
          finalState.CascadeHeap ∧ CountsFit headroom finalState ∧
          (Direct.isObjectType signature.callee.declaration.type = true →
            ∀ scalar, result ≠ .scalar scalar)

/-- **The outcome of a covered call from all the arguments.** `CoveredCallAbove above` with the
counted call from the Clight values of all the arguments (`CountedClightCallReturnAt.allArguments`):
typed arguments are one per parameter, and the lowered function has one parameter per non-void
parameter (`JoinedCallee.parameters_length`). This is the outcome of the covered calls before it
named the arguments of the non-void parameters; at a void parameter it holds of every function. -/
theorem CoveredCallAbove.allArguments
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {signature : CountedSignature certified program runtime}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (covered : CoveredCallAbove above projectionIds signature values state finalState result) :
  (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
    ∀ frame : List CertiLean.Runtime.Value,
      CertiLean.Source.Ownership.Invariant.Entry
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame)
          state state →
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap →
      (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome) →
      (ParametersTyped signature.callee.declaration.params.toList values →
        ∀ headroom, 1 + (headroom + signature.cost) < 2 ^ 31 →
          CountedClightCallReturnAt
            (fun reserved allocation memory =>
              above reserved allocation memory ∧
                ∀ block, reserved block → memory.validBlock block)
            program runtime projectionIds signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
            headroom values state finalState result) ∧
      ∀ headroom, CountsFit (headroom + signature.cost) state →
        CertiLean.Runtime.ObjectArgumentsBoxed
          (signature.callee.declaration.params.toList.map fun parameter =>
            Direct.isObjectType parameter.type) values →
        1 + (headroom + signature.cost) < 2 ^ 31 →
        CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
          CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
          finalState.CascadeHeap ∧ CountsFit headroom finalState ∧
          (Direct.isObjectType signature.callee.declaration.type = true →
            ∀ scalar, result ≠ .scalar scalar) :=
  ⟨covered.1, fun frame entry scope allocated =>
    let call := covered.2 frame entry scope allocated
    ⟨fun typed headroom bounded =>
      (call.1 typed headroom bounded).allArguments
        (ParametersTyped.rec (motive := fun parameters arguments _ =>
            parameters.length = arguments.length) rfl
          (fun _ _ length => congrArg (· + 1) length) typed)
        signature.callee.parameters_length,
      call.2⟩⟩

/-- The calls by `primitives.call` of the names of `signatures` are `CoveredCallRunsAbove above`
when every call of a name that `signatures` maps to `signature` has the outcome
`CoveredCallAbove above` of `signature` (`CoveredCallAbove.allArguments`,
`CountedClightCallReturnAt.callRunAbove`). -/
theorem CoveredCallRunsAbove.of_calls
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (calls :
      ∀ {name : Name} {signature : CountedSignature certified program runtime}
        {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
        {result : CertiLean.Runtime.Value},
        signatures name = some signature →
        primitives.call name values state finalState result →
        CoveredCallAbove above projectionIds signature values state finalState result) :
    CoveredCallRunsAbove above program runtime projectionIds primitives signatures where
  run := fun signature_eq typed entry scope allocated call =>
    let ⟨reads, covered⟩ := (calls signature_eq call).allArguments
    ⟨reads, fun headroom bounded =>
      ((covered _ entry scope allocated).1 typed headroom bounded).callRunAbove
        fun _ _ _ holds valid => ⟨holds, valid⟩⟩
  contract := by
    intro callee flags cost arguments state state' result frame headroom flags_eq call entry
      scope fits allocated boxedArguments bounded
    simp only [signatureFlagsCosts, Option.map_eq_some_iff, Prod.mk.injEq] at flags_eq
    obtain ⟨signature, signature_eq, rfl, rfl⟩ := flags_eq
    rw [signatureObjects_of_eq signature_eq] at boxedArguments ⊢
    exact ⟨(calls signature_eq call).1,
      ((calls signature_eq call).2 frame entry scope allocated).2 headroom fits boxedArguments
        bounded⟩

/-- A module `P` over `primitives` whose bodies are covered after reads of the tables `pointers`
and `cells` with the values `value`, from the caller worlds of `above`: the premises of
`CoveredModule` with `CoveredReadReady` bodies, a premise `above` that passes to later worlds and
larger sets of reserved blocks and places the tables at the direct context of every callee, calls
of the read names in `primitives` that keep the state and return their values, the IR types of the
cells' values, and no declaration of `P` named by a read. -/
structure CoveredReadModule (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives) (P : List (Decl .impure))
    (signatures : Name → Option (CountedSignature certified program runtime))
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue) :
    Prop where
  /-- The program is the one of the certificate. -/
  input_eq : program.input = certified.program
  /-- Every declaration of `P` with the name of a signature is its callee's declaration. -/
  declaration_eq :
    ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration
  /-- No primitive call answers the name of a signature. -/
  primitive :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none
  /-- The parameters of every callee have distinct names. -/
  distinct :
    ∀ name signature, signatures name = some signature →
      (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup
  /-- `above` passes to later worlds. -/
  transport : WarmTransport above
  /-- `above` passes to larger sets of reserved blocks. -/
  mono : WarmMono above
  /-- `above` places the statics and warms the cells at every callee. -/
  tables :
    ∀ name signature, signatures name = some signature →
      ∀ reserved allocation memory, above reserved allocation memory →
        (StaticValues.mk pointers value).PlacedAt signature.callee.directContext program.input
            reserved allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
            reserved allocation memory
  /-- The value of every cell has the IR type of its entry. -/
  valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1
  /-- A call of the name of a static keeps the state and returns its value. -/
  reads :
    ∀ entry ∈ pointers, ∀ {arguments state finalState result},
      primitives.call entry.1 arguments state finalState result →
        finalState = state ∧ result = value entry.1
  /-- A call of the name of a cell keeps the state and returns its value. -/
  onceReads :
    ∀ entry ∈ cells, ∀ {arguments state finalState result},
      primitives.call entry.1 arguments state finalState result →
        finalState = state ∧ result = value entry.1
  /-- No declaration of `P` has the name of a read. -/
  undeclared :
    ∀ d ∈ P, (∀ entry ∈ pointers, entry.1 ≠ d.name) ∧ ∀ entry ∈ cells, entry.1 ≠ d.name
  /-- Every body is covered after reads at its owned parameters, for every caller frame, with
  calls of the signatures. -/
  ready :
    ∀ name signature, signatures name = some signature → ∀ frame headroom,
      CoveredReadReady certified program runtime projectionIds primitives
        signature.callee.directContext signature.callee.declaration.type
        signature.callee.lowered.function signatures frame headroom pointers cells
        (headroom + signature.cost)
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow))
          (signature.callee.declaration.params.toList.map (·.fvarId)))
        signature.callee.code

/--
**The closed calls of a covered read module have the covered outcome from warm caller worlds, for
all programs.** For a `CoveredReadModule` `P`, every closed call of `P` over `primitives.call` of a
name that `signatures` maps to `signature` has the outcome `CoveredCallAbove above` of
`signature`, and every closed call of a read name keeps the state and returns its value.

By `Source.closedCall_induction`: a primitive call has no signature (`primitive`) and its reads
are `reads` and `onceReads`; a call of a declaration of `P` is not a read (`undeclared`), and runs
the callee's body from `CoveredFact.bindParams`, with the calls of the body
`CoveredCallRunsAbove above` and the reads of the body those of the induction hypothesis, so
`CoveredReadReady.countedClightCallReturnAbove` gives the run and `CoveredReadReady.returns` the
return.
-/
theorem CoveredReadModule.coveredCalls
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    (module :
      CoveredReadModule above projectionIds primitives P signatures pointers cells value)
    {name : Name} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name values state finalState result) :
    (∀ signature : CountedSignature certified program runtime,
        signatures name = some signature →
          CoveredCallAbove above projectionIds signature values state finalState result) ∧
      ((∃ entry ∈ pointers, entry.1 = name) ∨ (∃ entry ∈ cells, entry.1 = name) →
        finalState = state ∧ result = value name) := by
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun name values state finalState result =>
      (∀ signature : CountedSignature certified program runtime,
          signatures name = some signature →
            CoveredCallAbove above projectionIds signature values state finalState result) ∧
        ((∃ entry ∈ pointers, entry.1 = name) ∨ (∃ entry ∈ cells, entry.1 = name) →
          finalState = state ∧ result = value name))
    ?_ ?_ call
  · intro name values state finalState result primitive
    refine ⟨fun signature signature_eq => ?_, ?_⟩
    · rw [module.primitive _ _ _ _ _ primitive] at signature_eq
      cases signature_eq
    · rintro (⟨entry, member, rfl⟩ | ⟨entry, member, rfl⟩)
      · exact module.reads entry member primitive
      · exact module.onceReads entry member primitive
  · intro R _ inner d member body valueEq values state entryState result bodyState binding
      execution
    refine ⟨fun signature signature_eq => ?_, ?_⟩
    · obtain rfl := module.declaration_eq _ signature signature_eq d member rfl
      have code_eq : DeclValue.code body = .code signature.callee.code :=
        valueEq.symm.trans signature.callee.value
      injection code_eq with body_eq
      subst body_eq
      have runs :
          CoveredCallRunsAbove above program runtime projectionIds { primitives with call := R }
            signatures :=
        CoveredCallRunsAbove.of_calls fun signature_eq call =>
          (inner _ _ _ _ _ call).1 _ signature_eq
      have reads :
          ∀ entry ∈ pointers, ∀ {arguments state finalState result},
            R entry.1 arguments state finalState result →
              finalState = state ∧ result = value entry.1 :=
        fun entry member {_ _ _ _} call => (inner _ _ _ _ _ call).2 (Or.inl ⟨entry, member, rfl⟩)
      have onceReads :
          ∀ entry ∈ cells, ∀ {arguments state finalState result},
            R entry.1 arguments state finalState result →
              finalState = state ∧ result = value entry.1 :=
        fun entry member {_ _ _ _} call => (inner _ _ _ _ _ call).2 (Or.inr ⟨entry, member, rfl⟩)
      have bindingWithCall :
          bindParams (Runtime.model { primitives with call := R })
              signature.callee.declaration.params.toList values (Source.Model.enter state) =
            some entryState :=
        (Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans binding
      have heap_eq : entryState.heap = state.heap :=
        (CertiLean.Runtime.State.heap_next_of_bindParams binding).1
      refine ⟨fun _ => rfl, fun frame entry scope allocated => ⟨fun typed headroom bounded => ?_,
        fun headroom fits boxedArguments bounded => ?_⟩⟩
      · exact CoveredReadReady.countedClightCallReturnAbove module.input_eq signature.callee
          signature.baseContext_eq module.transport module.mono runs
          (module.tables _ signature signature_eq) reads module.valueTyped onceReads
          ((module.ready _ signature signature_eq frame headroom).withCall R) bounded typed
          bindingWithCall
          (CoveredFact.bindParams (module.distinct _ _ signature_eq) bindingWithCall entry scope)
          execution
      · obtain ⟨returned, children, cascade, fits', boxedResult⟩ :=
          ((module.ready _ signature signature_eq frame headroom).withCall R).returns
            runs.contract (fun entry member {_ _ _ _} call => (reads entry member call).1)
            (fun entry member {_ _ _ _} call => (onceReads entry member call).1)
            (CoveredFact.bindParams (module.distinct _ _ signature_eq) bindingWithCall entry scope)
            (ObjectLocalsBoxed.bindParams (module.distinct _ _ signature_eq)
              signature.callee.parameterTypes
              (fun _ member => (CertiLean.Runtime.ownedArguments_sublist _ _).subset member)
              boxedArguments bindingWithCall)
            (fits.of_heap_eq heap_eq) bounded execution
        exact ⟨⟨CertiLean.Source.Ownership.Invariant.Rel.refl _, returned.below,
          returned.covers, returned.live⟩, children, cascade, fits', boxedResult⟩
    · rintro (⟨entry, mem, read_eq⟩ | ⟨entry, mem, read_eq⟩)
      · exact absurd read_eq ((module.undeclared d member).1 entry mem)
      · exact absurd read_eq ((module.undeclared d member).2 entry mem)

/-- **The closed calls of a covered read module run from the caller worlds of `above`, for all
programs.** For a `CoveredReadModule` `P`, the closed calls of `P` over `primitives.call` are
`CoveredCallRunsAbove above` of `signatures` (`CoveredReadModule.coveredCalls`,
`CoveredCallRunsAbove.of_calls`). -/
theorem CoveredReadModule.coveredCallRunsAbove
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    (module :
      CoveredReadModule above projectionIds primitives P signatures pointers cells value) :
    CoveredCallRunsAbove above program runtime projectionIds
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
      signatures :=
  CoveredCallRunsAbove.of_calls fun signature_eq call =>
    (module.coveredCalls call).1 _ signature_eq

end CertiLean.CompCert.V318.Concrete.Runtime
