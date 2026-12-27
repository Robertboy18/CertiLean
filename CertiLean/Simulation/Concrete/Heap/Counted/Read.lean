/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.Above

/-!
# Modules of counted bodies after reads, from warm caller worlds

A certified body (`CalleeBodyReadyWith`) that reads ground statics and once cells runs only from
caller worlds where the statics are placed and the cells are warm. This module states the call
knot of modules of such bodies, from the caller worlds of a premise `above`, for every program,
module, premise and pair of tables:

* `CalleeBodyReadyWith.countedClightCallReturnAbove`: a generated callee whose body is certified
  after reads of the tables, with calls that are `CountedCallsRefineAbove above` from all the
  arguments and from the arguments that the C functions take, has the counted call from the
  arguments that its C function takes, from every caller world with `above` and valid reserved
  blocks, when `above` passes to later worlds and larger sets of reserved blocks and places the
  tables at the callee (`CalleeBodyReadyWith.countedReturnRecursiveAbove` at each root world, whose
  tables come from `above` by `WarmTransport`).
* `CountedReadModule above certified program runtime projectionIds P primitives functions counted
  signatures pointers cells value`: the fields of `ReadySignaturesAt` with bodies certified after
  reads of the tables and primitive calls from the caller worlds of `above`, together with the
  table premises of `CoveredReadModule`.
* `CountedReadModule.refineAbove`, `CountedReadModule.refineEntriesAbove`: calls of the signatures
  with counted calls make the typed calls `CountedCallsRefineAbove above`, from all the arguments
  and, when every primitive call at the name of a declaration of `P` is at declarations without
  void parameters (`DeclaredNonvoid`), from the arguments that the C functions take; the results
  below that rest on `refineEntriesAbove` take the same premise.
* `CountedReadModule.countedEntryCalls`: every closed call of such a module of a name with a
  signature has the counted call from the arguments that its C function takes, from the caller
  worlds of `above`, and every closed call of a read name keeps the state and returns its value
  (`Source.closedCall_induction`); `CountedReadModule.countedCalls` is the call from all the
  arguments.
* `CountedReadModule.countedCallsRefineAbove`: so the typed closed calls of the module are
  `CountedCallsRefineAbove above` at every headroom with room, headroom `0` when `counted = true`.
* `CountedReadModule.callReturnAbove`: so every callee certified after reads whose tables `above`
  places and warms has the counted call under the closed calls of the module.
* `CountedReadModule.exists_of_callees`: a module whose declarations have callees certified after
  reads, with the tables placed and warm in every world of `above`, is a `CountedReadModule`
  (`CallSignature.exists_of_callees`).
* `ReadySignaturesAt.countedReadModule`: ready signatures are a `CountedReadModule` at the premise
  that always holds and the empty tables.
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

/--
`CountedReadModule above certified program runtime projectionIds P primitives functions counted
signatures pointers cells value`: the signatures `signatures` of the module `P` are generated
callees whose bodies are certified after reads of the statics `pointers` and the once cells `cells`
with the values `value`, and the other calls that `functions` maps are counted runs from the caller
worlds of `above`:

* the fields of `ReadySignaturesAt` but `cost_eq`, with `ready` at the tables
  (`CalleeBodyReadyWith … counted pointers cells false false`) and `primitiveRuns` from the caller
  worlds of `above` (`CountedCallsRefineAbove above`);
* `above` passes to later worlds and larger sets of reserved blocks (`transport`, `mono`) and
  places the statics and warms the cells at the callee of every signature (`tables`);
* the value of every cell has the IR type of its entry (`valueTyped`), every primitive call of a
  read name keeps the state and returns its value (`reads`, `onceReads`), and no declaration of `P`
  has a read name (`undeclared`).

A definition of the interface, no compilation claim.
-/
structure CountedReadModule
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (counted : Bool) (signatures : Name → Option (CallSignature program runtime))
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue) :
    Prop where
  /-- The program is the one assembled from `certified`. -/
  checkedProgramInput : program.input = certified.program
  /-- The callee's declaration of a signature is a declaration of `P`. -/
  member :
    ∀ {name signature}, signatures name = some signature → signature.callee.declaration ∈ P
  /-- The callee's declaration of a signature has the signature's name. -/
  name_eq :
    ∀ {name signature}, signatures name = some signature →
      signature.callee.declaration.name = name
  /-- Every declaration of `P` with the name of a signature is its callee's declaration. -/
  declaration_eq :
    ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration
  /-- `functions` maps the name of a signature to its callee's lowered function. -/
  functionLookup :
    ∀ {name signature}, signatures name = some signature →
      functions name = some signature.callee.lowered.function
  /-- The callee of a signature is emitted in the context of the function section. -/
  baseContext_eq :
    ∀ {name signature}, signatures name = some signature →
      signature.callee.baseContext = resolved.context runtimeBoundary
  /-- The body of the callee of a signature is certified after reads of the tables. -/
  ready :
    ∀ {name signature}, signatures name = some signature →
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions
        signature.callee counted pointers cells false false signature.callee.code
  /-- No primitive call answers the name of a signature. -/
  primitive :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none
  /-- `functions` maps no declaration of `P` with a body and no signature. -/
  unmapped :
    ∀ d ∈ P, ∀ body, d.value = .code body → signatures d.name = none → functions d.name = none
  /-- The typed primitive calls are counted runs from the caller worlds of `above` at every
  headroom with room. -/
  primitiveRuns :
    ∀ headroom, HeadroomFits headroom →
      CountedCallsRefineAbove above program runtime projectionIds P functions headroom
        primitives.call
  /-- `above` passes to later worlds. -/
  transport : WarmTransport above
  /-- `above` passes to larger sets of reserved blocks. -/
  mono : WarmMono above
  /-- `above` places the statics and warms the cells at the callee of every signature. -/
  tables :
    ∀ name signature, signatures name = some signature →
      ∀ reserved allocation memory, above reserved allocation memory →
        (StaticValues.mk pointers value).PlacedAt signature.callee.directContext program.input
            reserved allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
            reserved allocation memory
  /-- The value of every cell has the IR type of its entry. -/
  valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1
  /-- A primitive call of the name of a static keeps the state and returns its value. -/
  reads :
    ∀ entry ∈ pointers, ∀ {arguments state finalState result},
      primitives.call entry.1 arguments state finalState result →
        finalState = state ∧ result = value entry.1
  /-- A primitive call of the name of a cell keeps the state and returns its value. -/
  onceReads :
    ∀ entry ∈ cells, ∀ {arguments state finalState result},
      primitives.call entry.1 arguments state finalState result →
        finalState = state ∧ result = value entry.1
  /-- No declaration of `P` has the name of a read. -/
  undeclared :
    ∀ d ∈ P, (∀ entry ∈ pointers, entry.1 ≠ d.name) ∧ ∀ entry ∈ cells, entry.1 ≠ d.name
  /-- At `counted = true` the primitive calls keep counted objects counted. -/
  keeps : counted = true → primitives.KeepsCounted :=
    by exact fun allowed => absurd allowed Bool.false_ne_true
  /-- At `counted = true` every body of `P` passes the setter check. -/
  guarded :
    counted = true → ∀ d ∈ P, ∀ body, d.value = .code body →
      Runtime.setsGuarded true [] [] body = true :=
    by exact fun allowed => absurd allowed Bool.false_ne_true

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}

/--
**The counted call of a certified body after reads, from the caller worlds of a premise (claim
compiler IR → C refinement).** For every program of `certified`, every premise `above` of caller worlds that passes to
later worlds and to larger sets of reserved blocks (`transport`, `mono`) and places the statics
`pointers` and warms the cells `cells` at the callee (`tables`), and every generated callee whose
body is certified after reads of the tables (`ready`), with calls of `R` that are closed calls of
`P` (`closed`) and `CountedCallsRefineAbove above` at `headroom` (`refined`), also from the
arguments that the C functions take (`entries`), headroom `0` when
`counted = true` (`atZero`): when every call of a read name under `R` keeps the state and returns
its value (`reads`, `onceReads`) and each cell's value has the IR type of its entry (`valueTyped`),
a call whose parameters bind to typed `arguments` and whose body runs to `result` has the counted
call from `headroom` to `headroom` from the arguments that its C function takes (the non-void
entries of `arguments`, `nonvoidEntries`) from every caller world with `above` and valid reserved
blocks. Each root world of the body extends such a caller world, so `above` holds at it
(`transport`), the tables are placed and the cells filled at it (`RootFrame.OnceFilled.of_warm`),
and `CalleeBodyReadyWith.countedReturnRecursiveAbove` gives the simulation of the body
(`CountedClightCallReturnAt.entries_of_countedReturnRecursive`).
-/
theorem CalleeBodyReadyWith.countedClightCallReturnAbove
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (transport : WarmTransport above) (mono : WarmMono above)
    {headroom : Nat}
    (refined : CountedCallsRefineAbove above program runtime projectionIds P functions headroom R)
    (entries :
      CountedCallsRefineEntriesAbove above program runtime projectionIds P functions headroom R)
    (room : 1 + headroom < 2 ^ 31) {counted : Bool} (atZero : counted = true → headroom = 0)
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells false false callee.code)
    (keeps : counted = true → ({ primitives with call := R } : Runtime.Primitives).KeepsCounted)
    (guarded : counted = true → Runtime.setsGuarded true [] [] callee.code = true)
    (tables :
      ∀ reserved allocation memory, above reserved allocation memory →
        (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
            allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
            reserved allocation memory)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturnAt
      (fun reserved allocation memory =>
        above reserved allocation memory ∧ ∀ block, reserved block → memory.validBlock block)
      program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom headroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  CountedClightCallReturnAt.entries_of_countedReturnRecursive callee (extra := fun _ _ _ => True)
    (fun _ _ _ holds _ _ _ extension =>
      let moved :=
        transport _ _ _ _ _ holds.1 extension (Memory.State.PreservesReservedBlocks.refl _ _)
      let placed := tables _ _ _ moved
      (CalleeBodyReadyWith.countedReturnRecursiveAbove checkedProgramInput baseContext_eq closed
        refined (fun _ _ => entries) room (Nat.le_refl _) atZero (statics := ⟨pointers, value⟩)
        ready (calls := true) keeps guarded
        callee.returnTypesReady valueTyped
        (fun member _ _ initSymbol =>
          RootFrame.OnceFilled.of_warm placed.2
            (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member) holds.2
            initSymbol)
        onceReads placed.1 reads
        (fun extends_ preserves => WarmRoot.aboveAt ⟨transport, mono, moved⟩ extends_
          preserves)).append_entryPremises [fun _ _ _ => True])
    (fun _ _ _ _ _ _ _ _ _ => trivial) bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    trivial execution

namespace CountedReadModule

variable {counted : Bool} {signatures : Name → Option (CallSignature program runtime)}

/--
**Counted calls of the signatures refine from the caller worlds of `above` (compiler IR → C refinement).** For a
`CountedReadModule` and a call relation `R` of closed calls of `P` (`closed`) whose calls of the
names of signatures, on arguments of the parameter types, keep the caller's reads and have the
counted call from `headroom` to `headroom` from every caller world with `above` and valid reserved
blocks (`calls`), the typed calls of `R` are `CountedCallsRefineAbove above` at `headroom` when it
has room (`fits`): a call of the name of a signature steps back to the caller
(`CountedClightCallReturnAt.callRunAbove`); another call that `functions` maps is a primitive call
(`Source.closedCall_cases`, `unmapped`), a counted run by `primitiveRuns`.
-/
theorem refineAbove
    (module :
      CountedReadModule above certified program runtime projectionIds P primitives functions
        counted signatures pointers cells value)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {headroom : Nat}
    (calls :
      ∀ {name : Name} {signature : CallSignature program runtime}
        {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        signatures name = some signature →
        ParametersTyped signature.callee.declaration.params.toList values →
        R name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallReturnAt
            (fun reserved allocation memory =>
              above reserved allocation memory ∧ ∀ block, reserved block → memory.validBlock block)
            program runtime projectionIds signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) headroom headroom values state
            finalState result)
    (fits : HeadroomFits headroom) :
    CountedCallsRefineAbove above program runtime projectionIds P functions headroom R := by
  intro name arguments state finalState result typedCall function lookup
  obtain ⟨typed, call⟩ := typedCall
  cases signature_eq : signatures name with
  | some signature =>
      obtain ⟨keeps, returns⟩ :=
        calls signature_eq (typed _ (module.member signature_eq) (module.name_eq signature_eq))
          call
      rw [module.functionLookup signature_eq] at lookup
      cases lookup
      exact
        ⟨keeps,
          (returns.callRunAbove fun _ _ _ holds valid => ⟨holds, valid⟩).mono
            (fun typedResult _ =>
              ⟨_, module.member signature_eq, module.name_eq signature_eq, typedResult⟩)
            (Nat.le_refl _) (Nat.le_refl _)⟩
  | none =>
      rcases Source.closedCall_cases (closed _ _ _ _ _ call) with
        primitive | ⟨d, member, rfl, body, valueEq, _⟩
      · exact module.primitiveRuns headroom fits _ _ _ _ _ ⟨typed, primitive⟩ function lookup
      · rw [module.unmapped d member body valueEq signature_eq] at lookup
        cases lookup

/--
**Counted calls of the signatures refine from the arguments that the C functions take, from the
caller worlds of `above` (compiler IR → C refinement).** For a `CountedReadModule` and a call relation `R` of
closed calls of `P` (`closed`) whose calls of the names of signatures, on arguments of the
parameter types, keep the caller's reads and have the counted call from `headroom` to `headroom`
from the non-void entries of their arguments (`nonvoidEntries`) from every caller world with
`above` and valid reserved blocks (`calls`), the typed calls of `R` are
`CountedCallsRefineEntriesAbove above` at `headroom` when it has room (`fits`): a call of the name
of a signature steps back to the caller from those entries at the callee's declaration
(`CountedClightCallReturnAt.callRunAbove`); another call that `functions` maps is a primitive call
(`Source.closedCall_cases`, `unmapped`), a counted run from all the arguments by `primitiveRuns`,
which are the arguments that the C function takes since the declarations of `P` with its name have
no void parameter (`nonvoid`, `EntriesRun.of_declaredNonvoid`).
-/
theorem refineEntriesAbove
    (module :
      CountedReadModule above certified program runtime projectionIds P primitives functions
        counted signatures pointers cells value)
    (nonvoid : DeclaredNonvoid P primitives.call)
    {headroom : Nat} {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (calls :
      ∀ {name : Name} {signature : CallSignature program runtime}
        {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        signatures name = some signature →
        ParametersTyped signature.callee.declaration.params.toList values →
        R name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallReturnAt
            (fun reserved allocation memory =>
              above reserved allocation memory ∧ ∀ block, reserved block → memory.validBlock block)
            program runtime projectionIds signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) headroom headroom
            (nonvoidEntries signature.callee.declaration.params.toList values) state finalState
            result)
    (fits : HeadroomFits headroom) :
    CountedCallsRefineEntriesAbove above program runtime projectionIds P functions headroom R := by
  intro name arguments state finalState result typedCall function lookup
  obtain ⟨typed, call⟩ := typedCall
  cases signature_eq : signatures name with
  | some signature =>
      obtain ⟨keeps, returns⟩ :=
        calls signature_eq (typed _ (module.member signature_eq) (module.name_eq signature_eq))
          call
      rw [module.functionLookup signature_eq] at lookup
      cases lookup
      exact
        ⟨keeps, .inl ⟨_, module.member signature_eq, module.name_eq signature_eq,
          (returns.callRunAbove fun _ _ _ holds valid => ⟨holds, valid⟩).mono
            (fun typedResult _ =>
              ⟨_, module.member signature_eq, module.name_eq signature_eq, typedResult⟩)
            (Nat.le_refl _) (Nat.le_refl _)⟩⟩
  | none =>
      rcases Source.closedCall_cases (closed _ _ _ _ _ call) with
        primitive | ⟨d, member, rfl, body, valueEq, _⟩
      · obtain ⟨keeps, ran⟩ :=
          module.primitiveRuns headroom fits _ _ _ _ _ ⟨typed, primitive⟩ function lookup
        exact ⟨keeps, EntriesRun.of_declaredNonvoid (nonvoid _ _ _ _ _ primitive) ran⟩
      · rw [module.unmapped d member body valueEq signature_eq] at lookup
        cases lookup

/--
**The closed calls of a counted read module have counted calls from the arguments that the C
functions take, from the caller worlds of `above`, for all programs (compiler IR → C refinement).** For a
`CountedReadModule`, every closed call of `P` over `primitives.call` of a name that `signatures`
maps to `signature`, on arguments of the parameter types, keeps the caller's reads and has the
counted call from `headroom` to `headroom` from the non-void entries of its arguments at the
callee's declaration (`nonvoidEntries`) from every caller world with `above` and valid reserved
blocks, at every headroom with room, headroom `0` when `counted = true`, when every primitive call
at the name of a declaration of `P` is at declarations without void parameters (`nonvoid`); and
every closed call of a read name keeps the state and returns its value.

By `Source.closedCall_induction`: a primitive call is of no signature (`primitive`), and its reads
are `reads` and `onceReads`; a call of a
declaration of `P` is not a read (`undeclared`), and runs the callee's body, whose calls are
`CountedCallsRefineAbove above` from all the arguments (`refineAbove`, with the arguments of the
induction hypothesis restored by `CountedClightCallReturnAt.allArguments`) and from the arguments
that the C functions take (`refineEntriesAbove`) and whose reads are those of the induction
hypothesis, so `CalleeBodyReadyWith.countedClightCallReturnAbove` gives the call.
-/
theorem countedEntryCalls
    (module :
      CountedReadModule above certified program runtime projectionIds P primitives functions
        counted signatures pointers cells value)
    (nonvoid : DeclaredNonvoid P primitives.call)
    {name : Name} {values : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name values state finalState result) :
    (∀ signature : CallSignature program runtime, signatures name = some signature →
        ParametersTyped signature.callee.declaration.params.toList values →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            ∀ headroom, HeadroomFits headroom → (counted = true → headroom = 0) →
              CountedClightCallReturnAt
                (fun reserved allocation memory =>
                  above reserved allocation memory ∧
                    ∀ block, reserved block → memory.validBlock block)
                program runtime projectionIds signature.callee.lowered.function
                (GeneratedValueType · signature.callee.declaration.type) headroom headroom
                (nonvoidEntries signature.callee.declaration.params.toList values) state
                finalState result) ∧
      ((∃ entry ∈ pointers, entry.1 = name) ∨ (∃ entry ∈ cells, entry.1 = name) →
        finalState = state ∧ result = value name) := by
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun name values state finalState result =>
      (∀ signature : CallSignature program runtime, signatures name = some signature →
          ParametersTyped signature.callee.declaration.params.toList values →
            (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
              ∀ headroom, HeadroomFits headroom → (counted = true → headroom = 0) →
                CountedClightCallReturnAt
                  (fun reserved allocation memory =>
                    above reserved allocation memory ∧
                      ∀ block, reserved block → memory.validBlock block)
                  program runtime projectionIds signature.callee.lowered.function
                  (GeneratedValueType · signature.callee.declaration.type) headroom headroom
                  (nonvoidEntries signature.callee.declaration.params.toList values) state
                  finalState result) ∧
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
  · intro R closed inner d member body valueEq values state entryState result bodyState binding
      execution
    refine ⟨fun signature signature_eq typed => ?_, ?_⟩
    · obtain rfl := module.declaration_eq _ signature signature_eq d member rfl
      have code_eq : DeclValue.code body = .code signature.callee.code :=
        valueEq.symm.trans signature.callee.value
      injection code_eq with body_eq
      subst body_eq
      have bindingWithCall :
          bindParams (Runtime.model { primitives with call := R })
              signature.callee.declaration.params.toList values (Source.Model.enter state) =
            some entryState :=
        (Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans binding
      refine ⟨fun _ => rfl, fun headroom fits atZero => ?_⟩
      exact CalleeBodyReadyWith.countedClightCallReturnAbove module.checkedProgramInput
        (module.baseContext_eq signature_eq) closed module.transport module.mono
        (module.refineAbove closed
          (fun signature_eq typed call =>
            let ⟨keeps, returns⟩ := (inner _ _ _ _ _ call).1 _ signature_eq typed
            ⟨keeps, (returns headroom fits atZero).allArguments
              (by
                obtain ⟨_, bound⟩ :=
                  ParametersTyped.bindParams_exists (primitives := primitives) typed state
                exact bindParams_length_eq_of_some bound)
              (JoinedCallee.parameters_length _)⟩)
          fits)
        (module.refineEntriesAbove nonvoid closed
          (fun signature_eq typed call =>
            let ⟨keeps, returns⟩ := (inner _ _ _ _ _ call).1 _ signature_eq typed
            ⟨keeps, returns headroom fits atZero⟩)
          fits)
        fits atZero (module.ready signature_eq)
        (fun allowed => (module.keeps allowed).closedCall closed)
        (fun allowed => module.guarded allowed _ member _ valueEq)
        (module.tables _ signature signature_eq) module.valueTyped
        (fun entry member {_ _ _ _} call => (inner _ _ _ _ _ call).2 (Or.inl ⟨entry, member, rfl⟩))
        (fun entry member {_ _ _ _} call => (inner _ _ _ _ _ call).2 (Or.inr ⟨entry, member, rfl⟩))
        typed bindingWithCall execution
    · rintro (⟨entry, mem, read_eq⟩ | ⟨entry, mem, read_eq⟩)
      · exact absurd read_eq ((module.undeclared d member).1 entry mem)
      · exact absurd read_eq ((module.undeclared d member).2 entry mem)

/--
**The closed calls of a counted read module have counted calls from the caller worlds of `above`,
for all programs (compiler IR → C refinement).** For a `CountedReadModule`, every closed call of `P` over
`primitives.call` of a name that `signatures` maps to `signature`, on arguments of the parameter
types, keeps the caller's reads and has the counted call from `headroom` to `headroom` from every
caller world with `above` and valid reserved blocks, at every headroom with room, headroom `0` when
`counted = true`, when every primitive call at the name of a declaration of `P` is at declarations
without void parameters (`nonvoid`); and every closed call of a read name keeps the state and
returns its value: `countedEntryCalls`, whose call from the arguments that the C function takes is
the call from all the arguments (`CountedClightCallReturnAt.allArguments`).
-/
theorem countedCalls
    (module :
      CountedReadModule above certified program runtime projectionIds P primitives functions
        counted signatures pointers cells value)
    (nonvoid : DeclaredNonvoid P primitives.call)
    {name : Name} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name values state finalState result) :
    (∀ signature : CallSignature program runtime, signatures name = some signature →
        ParametersTyped signature.callee.declaration.params.toList values →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            ∀ headroom, HeadroomFits headroom → (counted = true → headroom = 0) →
              CountedClightCallReturnAt
                (fun reserved allocation memory =>
                  above reserved allocation memory ∧
                    ∀ block, reserved block → memory.validBlock block)
                program runtime projectionIds signature.callee.lowered.function
                (GeneratedValueType · signature.callee.declaration.type) headroom headroom values
                state finalState result) ∧
      ((∃ entry ∈ pointers, entry.1 = name) ∨ (∃ entry ∈ cells, entry.1 = name) →
        finalState = state ∧ result = value name) :=
  ⟨fun signature signature_eq typed =>
    let ⟨keeps, returns⟩ := (module.countedEntryCalls nonvoid call).1 signature signature_eq typed
    ⟨keeps, fun headroom fits atZero =>
      (returns headroom fits atZero).allArguments
        (by
          obtain ⟨_, bound⟩ :=
            ParametersTyped.bindParams_exists (primitives := primitives) typed state
          exact bindParams_length_eq_of_some bound)
        signature.callee.parameters_length⟩,
    (module.countedEntryCalls nonvoid call).2⟩

/--
**The typed closed calls of a counted read module refine from the caller worlds of `above`, for
all programs (compiler IR → C refinement).** For a `CountedReadModule`, the typed closed calls of `P` over
`primitives.call` (`Source.closedCall`) are `CountedCallsRefineAbove above` at every headroom with
room, headroom `0` when `counted = true` (`atZero`), when every primitive call at the name of a
declaration of `P` is at declarations without void parameters (`nonvoid`): `refineAbove` at the
closed calls, whose calls of the signatures are those of `countedCalls`.
-/
theorem countedCallsRefineAbove
    (module :
      CountedReadModule above certified program runtime projectionIds P primitives functions
        counted signatures pointers cells value)
    (nonvoid : DeclaredNonvoid P primitives.call)
    {headroom : Nat} (fits : HeadroomFits headroom) (atZero : counted = true → headroom = 0) :
    CountedCallsRefineAbove above program runtime projectionIds P functions headroom
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  module.refineAbove (fun _ _ _ _ _ call => call)
    (fun signature_eq typed call =>
      let ⟨keeps, returns⟩ := (module.countedCalls nonvoid call).1 _ signature_eq typed
      ⟨keeps, returns _ fits atZero⟩)
    fits


/--
**The counted call of every callee certified after reads, under the closed calls of a counted read
module, from the caller worlds of `above` (compiler IR → C refinement).** For a `CountedReadModule` and a
generated callee emitted in the context of the function section whose body is certified after
reads of the tables (`ready`), whose tables `above` places and warms (`tables`), at every headroom
with room, headroom `0` when `counted = true` (`atZero`): a run of the callee's body under the
closed calls of `P` over `primitives.call`, entered with typed `arguments`, has the counted call
from `headroom` to `headroom` from every caller world with `above` and valid reserved blocks, when
every primitive call at the name of a declaration of `P` is at declarations without void
parameters (`nonvoid`). `CalleeBodyReadyWith.countedClightCallReturnAbove` at the closed calls,
which are `CountedCallsRefineAbove above` (`countedCallsRefineAbove`), also from the arguments that
the C functions take (`refineEntriesAbove` at `countedEntryCalls`), and whose calls of a read name
keep the state and return its value (`countedCalls`), gives the call from the arguments that the C
function takes, which is the call from all the arguments (`CountedClightCallReturnAt.allArguments`).
-/
theorem callReturnAbove
    (module :
      CountedReadModule above certified program runtime projectionIds P primitives functions
        counted signatures pointers cells value)
    (nonvoid : DeclaredNonvoid P primitives.call)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells false false callee.code)
    (guarded : counted = true → Runtime.setsGuarded true [] [] callee.code = true)
    (tables :
      ∀ reserved allocation memory, above reserved allocation memory →
        (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
            allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
            reserved allocation memory)
    {headroom : Nat} (fits : HeadroomFits headroom) (atZero : counted = true → headroom = 0)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams
          (Runtime.model
            { primitives with
              call := Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave })
          callee.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec
        (Runtime.model
          { primitives with
            call := Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave })
        .empty entryState callee.code (.returned result bodyState)) :
    CountedClightCallReturnAt
      (fun reserved allocation memory =>
        above reserved allocation memory ∧ ∀ block, reserved block → memory.validBlock block)
      program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom headroom arguments state
      (Source.Model.leave state bodyState) result :=
  (CalleeBodyReadyWith.countedClightCallReturnAbove module.checkedProgramInput baseContext_eq
    (fun _ _ _ _ _ call => call) module.transport module.mono
    (module.countedCallsRefineAbove nonvoid fits atZero)
    (module.refineEntriesAbove nonvoid (fun _ _ _ _ _ call => call)
      (fun signature_eq typed call =>
        let ⟨keeps, returns⟩ := (module.countedEntryCalls nonvoid call).1 _ signature_eq typed
        ⟨keeps, returns _ fits atZero⟩)
      fits)
    fits atZero ready
    (fun allowed => (module.keeps allowed).closedCall fun _ _ _ _ _ call => call) guarded tables
    module.valueTyped
    (fun entry member {_ _ _ _} call =>
      (module.countedCalls nonvoid call).2 (Or.inl ⟨entry, member, rfl⟩))
    (fun entry member {_ _ _ _} call =>
      (module.countedCalls nonvoid call).2 (Or.inr ⟨entry, member, rfl⟩))
    typed bound execution).allArguments (bindParams_length_eq_of_some bound)
    callee.parameters_length

end CountedReadModule

/-- **Ready signatures are a counted read module at the premise that always holds and the empty
tables.** The fields of `ReadySignaturesAt` give those of `CountedReadModule`: the bodies are
`CalleeBodyReadyAt … counted []`, which is `CalleeBodyReadyWith … counted [] [] false`, the
primitive runs are `CountedCallsRefineAbove` at every premise (`CountedCallsRefine.above`), and the
table fields hold at the empty tables; at `counted = true` the primitive calls keep counted objects
counted (`keeps`) and every body of `P` passes the setter check at `calls = true` (`guarded`). -/
theorem ReadySignaturesAt.countedReadModule {counted : Bool}
    {signatures : Name → Option (CallSignature program runtime)}
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (keeps : counted = true → primitives.KeepsCounted :=
      by exact fun allowed => absurd allowed Bool.false_ne_true)
    (guarded :
      counted = true → ∀ d ∈ P, ∀ body, d.value = .code body →
        Runtime.setsGuarded true [] [] body = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    CountedReadModule (fun _ _ _ => True) certified program runtime projectionIds P primitives
      functions counted signatures [] [] fun _ => .tagged 0 where
  checkedProgramInput := readies.checkedProgramInput
  member := readies.member
  name_eq := readies.name_eq
  declaration_eq := readies.declaration_eq
  functionLookup := readies.functionLookup
  baseContext_eq := readies.baseContext_eq
  ready := readies.ready
  primitive := readies.primitive
  unmapped := readies.unmapped
  primitiveRuns headroom fits := (readies.primitiveRuns headroom fits).above
  transport := fun _ _ _ _ _ _ _ _ => trivial
  mono := fun _ _ _ _ _ _ => trivial
  tables _ _ _ _ _ _ _ := ⟨fun _ member => (nomatch member), fun _ member => (nomatch member)⟩
  valueTyped _ member := nomatch member
  reads _ member := nomatch member
  onceReads _ member := nomatch member
  undeclared _ _ := ⟨fun _ member => (nomatch member), fun _ member => (nomatch member)⟩
  keeps := keeps
  guarded := guarded

/--
**A module whose declarations have callees certified after reads is a `CountedReadModule`, for all
programs.** Let the program be assembled from `certified` (`checkedProgramInput`), and let every
declaration `d` of the module `P`, whose names are distinct (`nodup`), have a generated callee of
`d` emitted in the context of the function section, whose lowered function `functions` maps the
name of `d` to, whose body is certified after reads of the tables (`CalleeBodyReadyWith … counted
pointers cells false false`) and whose tables are placed and warm in every caller world of `above`
(`callees`). Let no primitive call answer the name of a declaration of `P` (`primitive`), the
typed primitive calls be `CountedCallsRefineAbove above` at every headroom with `HeadroomFits`
(`primitiveRuns`), and the table premises of `CountedReadModule` hold. Then the signatures of
`CallSignature.exists_of_callees` make `P` a `CountedReadModule`.
-/
theorem CountedReadModule.exists_of_callees {counted : Bool}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
              counted pointers cells false false callee.code ∧
            ∀ reserved allocation memory, above reserved allocation memory →
              (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
                  allocation memory ∧
                (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
                  program.input reserved allocation memory)
    (nodup : (P.map (·.name)).Nodup)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns :
      ∀ headroom, HeadroomFits headroom →
        CountedCallsRefineAbove above program runtime projectionIds P functions headroom
          primitives.call)
    (transport : WarmTransport above) (mono : WarmMono above)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (undeclared :
      ∀ d ∈ P, (∀ entry ∈ pointers, entry.1 ≠ d.name) ∧ ∀ entry ∈ cells, entry.1 ≠ d.name)
    (keeps : counted = true → primitives.KeepsCounted :=
      by exact fun allowed => absurd allowed Bool.false_ne_true)
    (guarded :
      counted = true → ∀ d ∈ P, ∀ body, d.value = .code body →
        Runtime.setsGuarded true [] [] body = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    ∃ signatures : Name → Option (CallSignature program runtime),
      CountedReadModule above certified program runtime projectionIds P primitives functions
        counted signatures pointers cells value := by
  obtain ⟨signatures, facts, unnamed, named⟩ :=
    CallSignature.exists_of_callees
      (fun callee : GeneratedCallee program runtime =>
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
            counted pointers cells false false callee.code ∧
          ∀ reserved allocation memory, above reserved allocation memory →
            (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
                allocation memory ∧
              (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
                program.input reserved allocation memory)
      callees nodup
  exact ⟨signatures,
    { checkedProgramInput := checkedProgramInput
      member := fun some_eq => (facts some_eq).2.1
      name_eq := fun some_eq => (facts some_eq).2.2.1
      declaration_eq := fun _ _ some_eq => (facts some_eq).2.2.2.1
      functionLookup := fun some_eq => (facts some_eq).2.2.2.2.1
      baseContext_eq := fun some_eq => (facts some_eq).2.2.2.2.2.1
      ready := fun some_eq => (facts some_eq).2.2.2.2.2.2.1
      primitive := fun name arguments state finalState result call =>
        unnamed name (primitive name arguments state finalState result call)
      unmapped := fun d mem _ _ none_eq => (named d mem none_eq).elim
      primitiveRuns := primitiveRuns
      transport := transport
      mono := mono
      tables := fun _ _ some_eq => (facts some_eq).2.2.2.2.2.2.2
      valueTyped := valueTyped
      reads := reads
      onceReads := onceReads
      undeclared := undeclared
      keeps := keeps
      guarded := guarded }⟩

end CertiLean.CompCert.V318.Concrete.Runtime
