/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Covered.JoinsWrapper

/-!
# The covered joins wrapper with erased arguments at void parameters

An action of `EIO` compiles to a wrapper `let y := f x ◾; return y` that passes the erased
argument `◾` at the void parameter (the world token) of its member `f`. The emitter leaves the
arguments at void parameters out of the C call, so the call is an `OrdinaryCallLet` on the
arguments at the parameters that are not void.

The value `Value.erased` of `◾` is no heap reference, so it owns nothing: the owned argument
values of such a call own each address as often as the values of its owned locals
(`ownedAddressCount_ownedArguments_of_evalArgs`), and `Invariant.Entry` carries over
(`Invariant.Entry.of_ownedAddressCount`). The call step of a call `let` with erased arguments is
`LocatedEntryRelation.coveredPresentCallLetRecursiveOfRunAt`, its check
`BodyModule.coveredPresentCallAt`. The covered route for a wrapper of a joins member at this check
is `Closing.Input.coveredJoinsWrapperPresentRefines`, through the runs of the member from the
entries of the arguments at its parameters that are not void (`joinsMemberPresentRun`). The
wrapper may also pass its borrowed parameters on: every local of a state at `JoinsFact` holds a
constructor value, so the heap value of a local argument is allocated whether it is owned or not.
Every theorem holds for all programs.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- The local of an argument, if it is one. -/
def argumentLocal : Arg .impure → Option FVarId
  | .fvar id => some id
  | _ => none

/-- **The owned argument values of locals and erased arguments own what the values of their
owned locals own, for all arguments, flags and states.** -/
theorem ownedAddressCount_ownedArguments_of_evalArgs {primitives : Runtime.Primitives}
    {state : CertiLean.Runtime.State} (address : Address) :
    ∀ {arguments : List (Arg .impure)} {flags : List Bool}
      {values : List CertiLean.Runtime.Value},
      EvalArgs (Runtime.model primitives) state arguments values →
        ownedAddressCount address (ownedArguments flags values) =
          ownedAddressCount address
            (((ownedArguments flags arguments).filterMap argumentLocal).filterMap state.read)
  | [], flags, [], .nil => by
      simp [ownedArguments]
  | _ :: _, [], _ :: _, .cons _ _ => by
      simp [ownedArguments]
  | argument :: arguments, borrow :: flags, value :: values, .cons head tail => by
      have rest := ownedAddressCount_ownedArguments_of_evalArgs address (flags := flags) tail
      unfold ownedArguments at rest ⊢
      cases borrow with
      | true => simpa [List.zip_cons_cons] using rest
      | false =>
          cases argument with
          | erased =>
              obtain rfl := EvalArg.erased_value head
              simpa [List.zip_cons_cons, List.filterMap_cons, argumentLocal, Runtime.model,
                Value.erased, Value.ownedAddressCount] using rest
          | fvar id =>
              have read : state.read id = some value := EvalArg.fvar_read head
              simpa [List.zip_cons_cons, List.filterMap_cons, argumentLocal, read] using rest
          | type _ impure => cases impure

/-- A list that owns `address` holds `.heap address`, for all lists: the converse of
`ownedAddressCount_pos_of_mem`. -/
theorem mem_of_ownedAddressCount_pos {address : Address} :
    ∀ {values : List Value}, 0 < ownedAddressCount address values →
      Value.heap address ∈ values
  | [], positive => by simp at positive
  | value :: values, positive => by
      rw [ownedAddressCount_cons] at positive
      by_cases owned : 0 < value.ownedAddressCount address
      · cases value with
        | heap candidate =>
            by_cases same : candidate = address
            · subst same; exact List.mem_cons_self
            · simp [Value.ownedAddressCount, same] at owned
        | _ => simp [Value.ownedAddressCount] at owned
      · exact List.mem_cons_of_mem _ (mem_of_ownedAddressCount_pos (by omega))


/-- **The owned locals of a call whose arguments at void parameters are erased, for all
parameters and arguments.** When every argument at a void parameter is erased (`erased`) and the
arguments at the other parameters are the locals `ids` (`present`), the locals among the owned
arguments are the owned locals of `ids` at the borrow flags of the parameters that are not
void. -/
theorem filterMap_argumentLocal_ownedArguments :
    ∀ {params : List (Lean.Compiler.LCNF.Param .impure)}
      {arguments : List (Lean.Compiler.LCNF.Arg .impure)} {ids : List Lean.FVarId},
      params.length = arguments.length →
      (∀ pair ∈ params.zip arguments, pair.1.type.isVoid = true → pair.2 = .erased) →
      CertiLean.CompCert.V318.Concrete.Runtime.nonvoidEntries params arguments =
          ids.map .fvar →
      (ownedArguments (params.map (·.borrow)) arguments).filterMap argumentLocal =
        ownedArguments
          (CertiLean.CompCert.V318.Concrete.Runtime.nonvoidEntries params
            (params.map (·.borrow))) ids
  | [], [], ids, _, _, present => by
      cases ids with
      | nil => rfl
      | cons _ _ => simp [CertiLean.CompCert.V318.Concrete.Runtime.presentEntries] at present
  | [], _ :: _, _, length, _, _ => by simp at length
  | _ :: _, [], _, length, _, _ => by simp at length
  | parameter :: params, argument :: arguments, ids, length, erased, present => by
      have tailErased : ∀ pair ∈ params.zip arguments, pair.1.type.isVoid = true →
          pair.2 = .erased :=
        fun pair member => erased pair (List.mem_cons_of_mem _ member)
      rw [CertiLean.CompCert.V318.Concrete.Runtime.nonvoidEntries_cons] at present
      cases isVoid : parameter.type.isVoid with
      | true =>
          simp only [isVoid, ↓reduceIte] at present
          obtain rfl := erased (parameter, argument) List.mem_cons_self isVoid
          have rest := filterMap_argumentLocal_ownedArguments (by simpa using length)
            tailErased present
          rw [List.map_cons, CertiLean.CompCert.V318.Concrete.Runtime.nonvoidEntries_cons]
          simp only [isVoid, ↓reduceIte]
          unfold ownedArguments at rest ⊢
          cases parameter.borrow <;>
            simpa [List.zip_cons_cons, List.filterMap_cons, argumentLocal] using rest
      | false =>
          simp only [isVoid, Bool.false_eq_true, ↓reduceIte] at present
          cases ids with
          | nil => cases present
          | cons id ids =>
              simp only [List.map_cons, List.cons.injEq] at present
              obtain ⟨rfl, present⟩ := present
              have rest := filterMap_argumentLocal_ownedArguments (by simpa using length)
                tailErased present
              rw [List.map_cons, CertiLean.CompCert.V318.Concrete.Runtime.nonvoidEntries_cons]
              simp only [isVoid, Bool.false_eq_true, ↓reduceIte]
              unfold ownedArguments at rest ⊢
              cases parameter.borrow <;>
                simpa [List.zip_cons_cons, List.filterMap_cons, argumentLocal] using rest

end CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

open CertiLean.Runtime

/-- **`Entry` depends only on how often the tokens own each address, for all tokens and
states.** Tokens `tokens'` that own every address as often as `tokens` have `Entry` where `tokens`
has it (`Entry.perm` is the case of a permutation). -/
theorem Entry.of_ownedAddressCount {tokens tokens' : List Runtime.Value}
    {logical counted : Runtime.State} (hentry : Entry tokens logical counted)
    (counts : ∀ address, ownedAddressCount address tokens' = ownedAddressCount address tokens) :
    Entry tokens' logical counted :=
  ⟨hentry.rel, hentry.below, fun address object references hlookup hreferences => by
      rw [counts address]
      exact hentry.covers address object references hlookup hreferences,
    fun address hmem => hentry.live address (mem_of_ownedAddressCount_pos
      ((counts address) ▸ ownedAddressCount_pos_of_mem hmem))⟩

end CertiLean.Source.Ownership.Invariant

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

/-- Every value of locals and erased arguments is the erased value or the value of one of their
locals. -/
theorem erased_or_read_of_mem_evalArgs {primitives : Runtime.Primitives}
    {state : CertiLean.Runtime.State} :
    ∀ {arguments : List (Arg .impure)} {values : List CertiLean.Runtime.Value},
      EvalArgs (Runtime.model primitives) state arguments values →
        ∀ value ∈ values, value = CertiLean.Runtime.Value.erased ∨
          ∃ id, (.fvar id : Arg .impure) ∈ arguments ∧ state.read id = some value
  | [], [], .nil => fun _ member => by cases member
  | argument :: arguments, value :: values, .cons head tail => fun candidate member => by
      rcases List.mem_cons.mp member with rfl | member
      · cases argument with
        | erased => exact .inl (EvalArg.erased_value head)
        | fvar id => exact .inr ⟨id, List.mem_cons_self, EvalArg.fvar_read head⟩
        | type _ impure => cases impure
      · rcases erased_or_read_of_mem_evalArgs tail candidate member with erased | ⟨id, mem, read⟩
        · exact .inl erased
        · exact .inr ⟨id, List.mem_cons_of_mem _ mem, read⟩

/-- **The owned arguments of a call on locals and erased arguments, for all arguments, flags and
states.** `coveredArguments` for arguments that are locals or erased: the owned argument values
own each address as often as the values of the owned locals `consumed` (the erased value owns
nothing), and every heap reference among the values is allocated when every local argument is
owned or its heap value is allocated (`live`). -/
theorem coveredErasedArguments {primitives : Runtime.Primitives}
    {frame : List CertiLean.Runtime.Value} {owned consumed : List FVarId} {flags : List Bool}
    {arguments : List (Arg .impure)} {state : CertiLean.Runtime.State}
    {values : List CertiLean.Runtime.Value}
    (consumed_eq :
      (CertiLean.Runtime.ownedArguments flags arguments).filterMap
        CertiLean.Runtime.argumentLocal = consumed)
    (live :
      ∀ id, (.fvar id : Arg .impure) ∈ arguments → id ∈ owned ∨
        ∀ address, state.read id = some (.heap address) → (state.heap address).isSome)
    (holds : CoveredFact frame owned state)
    (evaluation : EvalArgs (Runtime.model primitives) state arguments values) :
    (∀ address,
      CertiLean.Runtime.ownedAddressCount address
          (CertiLean.Runtime.ownedArguments flags values) =
        CertiLean.Runtime.ownedAddressCount address (consumed.filterMap state.read)) ∧
      ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome := by
  refine ⟨fun address => consumed_eq ▸
    CertiLean.Runtime.ownedAddressCount_ownedArguments_of_evalArgs address evaluation,
    fun address member => ?_⟩
  rcases erased_or_read_of_mem_evalArgs evaluation _ member with erased | ⟨id, idMember, read⟩
  · cases erased
  · rcases live id idMember with ownedMember | allocated
    · exact holds.1.live address
        (List.mem_append_left _ (List.mem_filterMap.mpr ⟨id, ownedMember, read⟩))
    · exact allocated address read

variable {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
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

/-- **The covered call `let` of an ordinary call at the arguments of its parameters that are not
void, for every program.** `LocatedEntryRelation.coveredCallLetRecursiveOfRunAt` at an
`OrdinaryCallLet` whose arguments are locals or erased: the callee runs on the values at the
parameters that are not void (`nonvoidEntries`), the arguments there are locals (`variables`),
the owned ones are `consumed`, and at every state of `keeps` every local argument is owned or its
heap value is allocated (`live`). It is
`countedPresentCallLetRecursiveWith_of_lowering` at `call.toPresentLetTarget`, with the owned
arguments of `coveredErasedArguments` and `Invariant.Entry.of_ownedAddressCount`, at every lexical
root and before every Clight tail. -/
theorem LocatedEntryRelation.coveredPresentCallLetRecursiveOfRunAt
    {keeps nextFact : CertiLean.Runtime.State → Prop}
    {extra nextExtra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    {headroom : Nat} {frame : List CertiLean.Runtime.Value} {owned consumed kept : List FVarId}
    {declaration : LetDecl .impure} {next : Code .impure}
    (extraPreserve : KeepsPreserveTarget extra)
    (extraStore :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃result : CertiLean.Runtime.Value⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            evaluatedState memory destination result),
        nextExtra outcome.laterAllocation evaluatedState outcome.callMemory →
          nextExtra outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
            outcome.finalMemory)
    {params : List (Param .impure)} {type : Expr} {cost : Nat} {function : Clight.Function}
    (call : OrdinaryCallLet program directContext lowered.function declaration)
    (internal : call.fundef = .internal function)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (variables :
      ∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList, argument ≠ .erased)
    (parameterTypes : CallParameterTypes directContext call.arguments.toList params)
    (resultTyped :
      ∀ result, GeneratedValueType result type → GeneratedValueType result declaration.type)
    (consumed_eq :
      (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) call.arguments.toList).filterMap
        CertiLean.Runtime.argumentLocal = consumed)
    (live :
      ∀ {state : CertiLean.Runtime.State}, keeps state →
        ∀ id, (.fvar id : Arg .impure) ∈ call.arguments.toList → id ∈ owned ∨
          ∀ address, state.read id = some (.heap address) → (state.heap address).isSome)
    (reorder : owned.Perm (consumed ++ kept))
    (run :
      ∀ {state finalState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
        {result : CertiLean.Runtime.Value} {callerFrame : List CertiLean.Runtime.Value},
        CoveredFact frame owned state → keeps state →
        EvalArgs (Runtime.model primitives) state call.arguments.toList values →
        ParametersTyped params values →
        CertiLean.Source.Ownership.Invariant.Entry
            (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) values ++ callerFrame)
            state state →
        (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
          (state.heap address).isSome) →
        primitives.call call.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallRunAboveTo above extra nextExtra program runtime projectionIds
            function (GeneratedValueType · type) (headroom + cost) headroom
            (nonvoidEntries call.parameters values) state finalState result)
    (transport :
      ∀ {sourceState evaluatedState : CertiLean.Runtime.State}
        {value : CertiLean.Runtime.Value},
        CoveredFact frame owned sourceState → keeps sourceState →
        SourceStateTyped directContext sourceState →
        CountsFit (headroom + cost) sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
        projectionIds directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation next clightTail root
        (entryPremises := [CountsReady headroom, fun _ sourceState _ => nextFact sourceState,
          nextExtra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
      (entryPremises := [CountsReady (headroom + cost),
        fun _ sourceState _ => CoveredFact frame owned sourceState ∧ keeps sourceState,
        extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
    extraHolds sourceTyped
  exact LocatedEntryRelation.countedPresentCallLetRecursiveWith_of_lowering
    (fact := fun sourceState =>
      (CoveredFact frame owned sourceState ∧ keeps sourceState) ∧
        SourceStateTyped directContext sourceState)
    extraPreserve extraStore aboveAt call.toPresentLetTarget internal notTail
    (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes variables)
    (by
      intro _ _ destination _ _ _ argumentsEmission _ argumentsLowering fresh
      exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLowering fresh⟩)
    (fun {sourceState evaluatedState values result} holds sourceTyped evaluation called => by
      obtain ⟨ownedValues, allocated⟩ :=
        coveredErasedArguments consumed_eq (live holds.1.2) holds.1.1 evaluation
      have entry :
          CertiLean.Source.Ownership.Invariant.Entry
            ((consumed ++ kept).filterMap sourceState.read ++ frame) sourceState sourceState :=
        holds.1.1.1.perm reorder
      rw [List.filterMap_append, List.append_assoc] at entry
      have entry' := entry.of_ownedAddressCount
        (tokens' := CertiLean.Runtime.ownedArguments (params.map (·.borrow)) values ++
          (kept.filterMap sourceState.read ++ frame))
        (fun address => by
          simp only [CertiLean.Runtime.ownedAddressCount_append, ownedValues address])
      obtain ⟨reads, run⟩ :=
        run holds.1.1 holds.1.2 evaluation
          (CallParameterTypes.parametersTyped sourceTyped parameterTypes evaluation) entry'
          allocated called
      exact ⟨reads, run.mono (resultTyped _) (Nat.le_refl _) (Nat.le_refl _)⟩)
    (fun holds fits evaluation => transport holds.1.1 holds.1.2 holds.2 fits evaluation)
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved located counts
    ⟨holds, sourceTyped⟩ extraHolds sourceTyped

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `nonvoidEntries` depends only on which parameters are void. -/
theorem nonvoidEntries_eq_of_mask {α : Type} {params params' : List (Param .impure)}
    (entries : List α)
    (mask : params.map (·.type.isVoid) = params'.map (·.type.isVoid)) :
    nonvoidEntries params entries = nonvoidEntries params' entries := by
  simp only [nonvoidEntries, presentEntries_eq_presentBy, mask]

section PresentCall

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {program : CheckedProgram} {functions : Name → Option Clight.Function}

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The call check of a call `let` with erased arguments at void parameters, in the generated
function `caller` under the emitter context `directContext`, for the module `P`: a `let` of a full
application `f xs`, where the declaration `f` of `P` has one parameter per argument, every
argument at a void parameter of `f` is erased, the arguments at the other parameters are the
locals `ids`, and `BodyModule.checkPresentCallAt` accepts the call at the first target named `f`;
it gives the borrow flags of the parameters of `f` that are not void, `ids` and the cost
`costs f`. Names are compared by their UTF-8 bytes and the void type by the bytes of its name. -/
def BodyModule.coveredPresentCallAt (module : BodyModule program functions)
    (P : List (Decl .impure)) (directContext : Direct.Context) (caller : Clight.Function)
    (costs : Name → Nat) (declaration : LetDecl .impure) (next : Code .impure) :
    Option (List Bool × List FVarId × Nat) :=
  match declaration.value with
  | .fap name arguments =>
      match P.find? fun d => d.name == name with
      | some d =>
          match OwnedLocals.ofArguments
              (presentEntries (fun parameter => EmitC.Utf8.Expr.bytesIsVoid parameter.type)
                d.params.toList arguments.toList) with
          | some ids =>
              match module.targets.findIdx? fun target => target.name == name with
              | some index =>
                  if d.params.size == arguments.size &&
                      (d.params.toList.zip arguments.toList).all (fun pair =>
                        !EmitC.Utf8.Expr.bytesIsVoid pair.1.type ||
                          match pair.2 with
                          | .erased => true
                          | _ => false) &&
                      module.checkPresentCallAt P directContext caller index declaration next &&
                      (Direct.isObjectType d.type ||
                        scalarLocal directContext declaration.fvarId) then
                    some (presentEntries (fun parameter => EmitC.Utf8.Expr.bytesIsVoid
                        parameter.type) d.params.toList (d.params.toList.map (·.borrow)),
                      ids, costs name)
                  else none
              | none => none
          | none => none
      | none => none
  | _ => none

end ByteComparisons

/-- **A call `let` that `BodyModule.coveredPresentCallAt` accepts, for all programs.** It is an
`OrdinaryCallLet` whose function definition is the internal function `function` of its name in the
call table, not a self tail call, of a declaration `d` of `P` with its name and its void
parameters, one argument per parameter of `d`, erased arguments at the void parameters and the
locals it returns at the others, the parameter and result types of `d`
(`BodyModule.checkPresentCallAt_elim`), the borrow flags of the parameters of `d` that are not
void and the cost of its name; a scalar result is a scalar local. -/
theorem BodyModule.coveredPresentCallAt_sound
    {module : BodyModule program functions} {P : List (Decl .impure)}
    {directContext : Direct.Context} {caller : Clight.Function} {costs : Name → Nat}
    {declaration : LetDecl .impure} {next : Code .impure} {flags : List Bool}
    {ids : List FVarId} {cost : Nat}
    (found :
      module.coveredPresentCallAt P directContext caller costs declaration next =
        some (flags, ids, cost)) :
    ∃ (call : OrdinaryCallLet program directContext caller declaration)
      (function : Clight.Function) (d : Decl .impure),
      functions call.name = some function ∧ call.fundef = .internal function ∧
        d ∈ P ∧ d.name = call.name ∧
        Direct.isTailCall directContext (.let declaration next) = false ∧
        d.params.toList.map (·.type.isVoid) = call.parameters.map (·.type.isVoid) ∧
        d.params.toList.length = call.arguments.toList.length ∧
        (∀ pair ∈ d.params.toList.zip call.arguments.toList, pair.1.type.isVoid = true →
          pair.2 = .erased) ∧
        nonvoidEntries d.params.toList call.arguments.toList = ids.map .fvar ∧
        (∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList,
          argument ≠ .erased) ∧
        CallParameterTypes directContext call.arguments.toList d.params.toList ∧
        (∀ result, GeneratedValueType result d.type →
          GeneratedValueType result declaration.type) ∧
        nonvoidEntries d.params.toList (d.params.toList.map (·.borrow)) = flags ∧
        costs call.name = cost ∧
        (Direct.isObjectType d.type = false → ScalarLocal directContext declaration.fvarId) := by
  unfold BodyModule.coveredPresentCallAt at found
  rw [EmitC.Utf8.Name.bytesBEq_eq, EmitC.Utf8.Expr.bytesIsVoid_eq] at found
  split at found
  · rename_i name arguments valueShape
    split at found
    · rename_i d declarationFound
      have member : d ∈ P := List.mem_of_find?_eq_some declarationFound
      have named : d.name = name := by
        have equal := List.find?_some declarationFound
        exact beq_iff_eq.mp equal
      split at found
      · rename_i ids' idsFound
        split at found
        · rename_i index _
          split at found
          · rename_i conditions
            simp only [Option.some.injEq, Prod.mk.injEq] at found
            obtain ⟨flags_eq, rfl, cost_eq⟩ := found
            simp only [Bool.and_eq_true, Bool.or_eq_true] at conditions
            obtain ⟨⟨⟨size, erasedChecked⟩, checked⟩, resultScalar⟩ := conditions
            refine BodyModule.checkPresentCallAt_elim checked ?_
            intro call function lookup internal notTail parametersChecked variables _ mask
              resultChecked
            obtain ⟨name_eq, arguments_eq⟩ :=
              LetValue.fap.inj (call.value_eq.symm.trans valueShape)
            have callArguments : call.arguments.toList = arguments.toList := by
              rw [arguments_eq]
            refine ⟨call, function, d, lookup, internal, member, named.trans name_eq.symm,
              notTail, mask d member (named.trans name_eq.symm), ?_, ?_, ?_, variables,
              CallParameterTypes.of_checkModule parametersChecked _ member
                (named.trans name_eq.symm),
              fun result typed => CallResultType.of_checkModule resultChecked result
                fun _ => ⟨_, member, named.trans name_eq.symm, typed⟩, flags_eq,
              name_eq ▸ cost_eq,
              fun objectResult => scalarLocal_sound (resultScalar.resolve_left
                fun objectType => by rw [objectResult] at objectType; cases objectType)⟩
            · rw [callArguments, Array.length_toList, Array.length_toList]
              simpa using size
            · rw [callArguments]
              intro pair pairMember isVoid
              have entry := List.all_eq_true.mp erasedChecked pair pairMember
              rw [isVoid] at entry
              rcases pair with ⟨_, argument⟩
              cases argument <;> simp_all
            · rw [callArguments]
              exact OwnedLocals.eq_of_ofArguments idsFound
          all_goals simp at found
        · cases found
      · cases found
    · cases found
  · cases found

end PresentCall

section PresentWrapperCall

open CertiLean.Simulation.Concrete.Heap

variable {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}

/-- **The call of a wrapper `let y := f xs; return y` with erased arguments at void parameters, from
the runs of its callee, for all programs.** For a generated callee whose body is a non-tail ordinary
call `let` (`OrdinaryCallLet`) of the internal function `function` whose arguments at the parameters
that are not void are locals (`variables`), and the return of its local `y`: at every state of
`keeps` every local argument is owned or its heap value is allocated (`live`), the owned locals
among the owned arguments are `consumed`, and every call of the callee from the entries of the
argument values at its parameters that are not void is a counted run of `function` from the caller
worlds, states and memories of a premise `extra` (`run`), which the setup of the arguments keeps.
Then every execution of the body from the bound entry state is a `CountedClightCallReturnAt premise`
of the generated function of the callee from the entries of the arguments at its parameters that
are not void (`nonvoidEntries`).
`CountedClightCallReturnAt.entries_of_countedReturnRecursive` of the call step
`LocatedEntryRelation.coveredPresentCallLetRecursiveOfRunAt`, with no fact after the call, before
the return of `y`. -/
theorem lower_presentCallReturnOfRun
    {keeps : CertiLean.Runtime.State → Prop}
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (callee : GeneratedCallee program runtime)
    {headroom finalHeadroom cost : Nat} {frame : List CertiLean.Runtime.Value}
    {owned consumed kept : List FVarId} {declaration : LetDecl .impure} {resultId : FVarId}
    {params : List (Param .impure)} {type : Expr} {function : Clight.Function}
    (code_eq : callee.code = .let declaration (.return resultId))
    (call : OrdinaryCallLet program callee.directContext callee.lowered.function declaration)
    (internal : call.fundef = .internal function)
    (notTail :
      Direct.isTailCall callee.directContext (.let declaration (.return resultId)) = false)
    (variables :
      ∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList, argument ≠ .erased)
    (parameterTypes : CallParameterTypes callee.directContext call.arguments.toList params)
    (resultTyped :
      ∀ result, GeneratedValueType result type → GeneratedValueType result declaration.type)
    (consumed_eq :
      (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) call.arguments.toList).filterMap
        CertiLean.Runtime.argumentLocal = consumed)
    (live :
      ∀ {state : CertiLean.Runtime.State}, keeps state →
        ∀ id, (.fvar id : Arg .impure) ∈ call.arguments.toList → id ∈ owned ∨
          ∀ address, state.read id = some (.heap address) → (state.heap address).isSome)
    (reorder : owned.Perm (consumed ++ kept))
    (returnReady :
      ReturnTypeReadiness.ReturnReady callee.directContext callee.declaration.type resultId)
    (le : finalHeadroom ≤ headroom) (extraPreserve : KeepsPreserveTarget extra)
    (run :
      ∀ {state finalState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
        {result : CertiLean.Runtime.Value} {callerFrame : List CertiLean.Runtime.Value},
        CoveredFact frame owned state → keeps state →
        EvalArgs (Runtime.model primitives) state call.arguments.toList values →
        ParametersTyped params values →
        CertiLean.Source.Ownership.Invariant.Entry
            (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) values ++ callerFrame)
            state state →
        (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
          (state.heap address).isSome) →
        primitives.call call.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallRunAboveTo (fun _ _ _ => True) extra (fun _ _ _ => True) program
            runtime projectionIds function (GeneratedValueType · type) (headroom + cost) headroom
            (nonvoidEntries call.parameters values) state finalState result)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact : CoveredFact frame owned entryState) (entryKeeps : keeps entryState)
    (extraEntry :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        premise reserved allocation memory →
        AllocationStateRelation projectionIds reserved allocation state memory →
        ∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
          memory.PreservesExistingBlocks entryMemory → extra entryAllocation entryState entryMemory)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned value bodyState)) :
    CountedClightCallReturnAt premise program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) (headroom + cost) finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) value :=
  CountedClightCallReturnAt.entries_of_countedReturnRecursive callee
    (fact := fun state => CoveredFact frame owned state ∧ keeps state)
    (fun _ _ _ _ _ _ _ _ => by
      rw [code_eq]
      exact LocatedEntryRelation.coveredPresentCallLetRecursiveOfRunAt
        (nextFact := fun _ => True) (nextExtra := fun _ _ _ => True) (fun _ _ => trivial)
        (extraPreserve := extraPreserve) (extraStore := fun _ _ _ _ _ _ _ _ _ => trivial) call
        internal notTail variables parameterTypes resultTyped consumed_eq live reorder run
        (fun _ _ _ _ _ => trivial)
        ((LocatedEntryRelation.countedReturnRecursive resultId returnReady le).append_entryPremises
          [fun _ _ _ => True]))
    extraEntry bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    ⟨entryFact, entryKeeps⟩ execution

end PresentWrapperCall

section PresentLinked

/-- The parameters that are not void, paired with their entries, are among the pairs of the
entries at the parameters that are not void, for all parameters and entries. -/
theorem mem_zip_nonvoidEntries {β : Type} :
    ∀ {params : List (Param .impure)} {entries : List β} {parameter : Param .impure} {entry : β},
      (parameter, entry) ∈ params.zip entries → parameter.type.isVoid = false →
      (parameter, entry) ∈ (nonvoidEntries params params).zip (nonvoidEntries params entries)
  | [], _, _, _, member, _ => by simp at member
  | _ :: _, [], _, _, member, _ => by simp at member
  | first :: params, head :: entries, parameter, entry, member, nonvoid => by
      rw [nonvoidEntries_cons, nonvoidEntries_cons]
      rw [List.zip_cons_cons, List.mem_cons] at member
      cases isVoid : first.type.isVoid with
      | true =>
          simp only [↓reduceIte]
          rcases member with same | member
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
            rw [isVoid] at nonvoid
            cases nonvoid
          · exact mem_zip_nonvoidEntries member nonvoid
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons, List.mem_cons]
          rcases member with same | member
          · exact Or.inl same
          · exact Or.inr (mem_zip_nonvoidEntries member nonvoid)

/-- The check that the argument local at each parameter that is not void has the layouts of its
parameter at the caller (`joinsLayoutsLinked` over the parameters that are not void and the
locals `ids`), and that no void parameter has layouts. The void type is tested by the bytes of
its name. -/
def joinsLayoutsLinkedPresent {α : Type} [DecidableEq α] (params : List (Param .impure))
    (layoutsOf layoutsTop : FVarId → Option α) (ids : List FVarId) : Bool :=
  joinsLayoutsLinked
      (presentEntries (fun parameter => EmitC.Utf8.Expr.bytesIsVoid parameter.type) params params)
      layoutsOf layoutsTop ids &&
    params.all fun parameter =>
      !EmitC.Utf8.Expr.bytesIsVoid parameter.type || (layoutsOf parameter.fvarId).isNone

/-- **What `joinsLayoutsLinkedPresent` accepts, for all parameters, layouts and arguments.** When
the arguments at the parameters that are not void are the locals `ids` (`present`), the argument
at each parameter with layouts is a local with those layouts at the caller. -/
theorem joinsLayoutsLinkedPresent_sound {α : Type} [DecidableEq α]
    {params : List (Param .impure)} {layoutsOf layoutsTop : FVarId → Option α}
    {ids : List FVarId} {arguments : List (Arg .impure)}
    (checked : joinsLayoutsLinkedPresent params layoutsOf layoutsTop ids = true)
    (present : nonvoidEntries params arguments = ids.map .fvar) :
    ∀ parameter argument, (parameter, argument) ∈ params.zip arguments →
      ∀ layouts, layoutsOf parameter.fvarId = some layouts →
        ∃ id, argument = .fvar id ∧ layoutsTop id = some layouts := by
  intro parameter argument member layouts found
  rw [joinsLayoutsLinkedPresent, EmitC.Utf8.Expr.bytesIsVoid_eq, Bool.and_eq_true] at checked
  obtain ⟨linked, voidNone⟩ := checked
  have nonvoid : parameter.type.isVoid = false := by
    have entry := List.all_eq_true.mp voidNone parameter (List.of_mem_zip member).1
    cases isVoid : parameter.type.isVoid with
    | false => rfl
    | true => simp [isVoid, found] at entry
  have zipped := mem_zip_nonvoidEntries member nonvoid
  rw [present, List.zip_map_right, List.mem_map] at zipped
  obtain ⟨⟨_, id⟩, idZipped, pair_eq⟩ := zipped
  simp only [Prod.map, Prod.mk.injEq] at pair_eq
  obtain ⟨rfl, rfl⟩ := pair_eq
  exact ⟨id, rfl, joinsLayoutsLinked_sound linked _ _ idZipped layouts found⟩

end PresentLinked

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Simulation.Concrete.Heap

namespace Closing.Input

/-- **The facts of the arguments of a call on locals or erased values, for all programs.** For a
call whose evaluated arguments `values` are read locals or `.erased`, from a state with `JoinsFact`
at the shapes `layoutsTop` and `FieldShapes` at the field layouts `fieldLayoutsTop` of the caller's
locals, where the argument at each parameter `x` of `params` with `layoutsOf x = some layouts`
(`fieldLayoutsOf x = some positions`) is a local `y` with `layoutsTop y = some layouts`
(`fieldLayoutsTop y = some positions`) (`linked`, `fieldsLinked`): every value is a constructor
value (the erased value is a tagged scalar, `erased_or_read_of_mem_evalArgs`), and the value at each
such parameter has the shape of its layouts and the fields shapes of its field layouts in the
caller's heap. -/
theorem presentArgumentFacts {primitives callerPrimitives : Runtime.Primitives}
    {context : Direct.Context} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {params : List (Param .impure)} {arguments : List (Arg .impure)}
    {layoutsOf layoutsTop : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (linked :
      ∀ parameter argument, (parameter, argument) ∈ params.zip arguments →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ∃ id, argument = .fvar id ∧ layoutsTop id = some layouts)
    (fieldsLinked :
      ∀ parameter argument, (parameter, argument) ∈ params.zip arguments →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ∃ id, argument = .fvar id ∧ fieldLayoutsTop id = some positions)
    {state : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (joins : JoinsFact context callerPrimitives frame owned layoutsTop [] state)
    (fields : FieldShapes fieldLayoutsTop state)
    (evaluation : EvalArgs (CertiLean.Runtime.model primitives) state arguments values) :
    (∀ value ∈ values, ObjectTagDiscriminant state value) ∧
      (∀ parameter value, (parameter, value) ∈ params.zip values →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ObjectShape.Holds state.heap (.constructor layouts) value) ∧
      ∀ parameter value, (parameter, value) ∈ params.zip values →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ObjectShape.Holds state.heap (.fields positions) value := by
  have argumentsTagged : ∀ value ∈ values, ObjectTagDiscriminant state value := by
    intro value inValues
    rcases erased_or_read_of_mem_evalArgs evaluation value inValues with erased | ⟨_, _, read⟩
    · subst erased
      exact .tagged 0 (by decide)
    · exact joins.tagged.locals read
  -- A fact `holds` of the values of the caller's locals at the data `ofLocal` they have holds of
  -- the arguments at the data `ofParameter` of their parameters, when the argument at each
  -- parameter with data is a local with that data.
  have linkedHolds : ∀ {α : Type} {holds : α → CertiLean.Runtime.Value → Prop}
      {ofParameter ofLocal : FVarId → Option α},
      (∀ parameter argument,
        (parameter, argument) ∈ params.zip arguments →
        ∀ data, ofParameter parameter.fvarId = some data →
          ∃ id, argument = .fvar id ∧ ofLocal id = some data) →
      (∀ ⦃x : FVarId⦄ ⦃data : α⦄, ofLocal x = some data →
        ∀ ⦃value : CertiLean.Runtime.Value⦄, state.read x = some value → holds data value) →
      ∀ parameter value, (parameter, value) ∈ params.zip values →
        ∀ data, ofParameter parameter.fvarId = some data → holds data value := by
    intro _ _ _ _ linkedData held parameter value zipped data found
    obtain ⟨argument, argumentZipped, argumentEvaluation⟩ :=
      evaluation.exists_arg_of_mem_zip zipped
    obtain ⟨id, rfl, local_⟩ := linkedData _ _ argumentZipped data found
    exact held local_ (EvalArg.fvar_read argumentEvaluation)
  exact ⟨argumentsTagged,
    linkedHolds (holds := fun layouts => ObjectShape.Holds state.heap (.constructor layouts))
      linked joins.shapes,
    linkedHolds (holds := fun positions => ObjectShape.Holds state.heap (.fields positions))
      fieldsLinked fields⟩

/-- **The runs of the calls of a joins member from a wrapper whose arguments are locals or erased,
for all programs.** At the premises of `joinsMemberCallReturnAt` for the callee `callee` of the
module `P` and a headroom with `1 + (headroom + budget) < 2 ^ 31`: every closed call of `P` of the
name of `callee` on arguments `arguments` (each evaluated argument is a read local or `.erased`),
from a state with the covered fact and `JoinsFact` at the shapes `layoutsTop` and `FieldShapes` at
the field layouts `fieldLayoutsTop` of the caller's locals, with the argument at each parameter `x`
with `layoutsOf x = some layouts` (`fieldLayoutsOf x = some positions`) a local `y` with `layoutsTop
y = some layouts` (`fieldLayoutsTop y = some positions`) (`linked`, `fieldsLinked`), keeps the
caller's reads and is a counted run of the generated function of `callee` from `headroom + budget`
to `headroom`, where `ScalarHeapReady` holds when the member check is the scalar one (`scalar`). The
run is from the entries of the argument values at the parameters that are not void
(`nonvoidEntries`). The argument values are constructor values with the shapes of their parameters
(`presentArgumentFacts`); the run is `joinsMemberCallReturnAt`, or
`scalarJoinsMemberCallReturnAt` through `CountedClightCallReturnAt.callRunAboveTo` when `scalar`
holds. -/
theorem joinsMemberPresentRun (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    (member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {scalar arms : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkJoinsMember scalar callee.directContext call budget shaped layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) fuel callee.code arms = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    {context : Direct.Context} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {layoutsTop : FVarId → Option (List ConstructorLayout)} {arguments : List (Arg .impure)}
    (linked :
      ∀ parameter argument, (parameter, argument) ∈ callee.declaration.params.toList.zip arguments →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ∃ id, argument = .fvar id ∧ layoutsTop id = some layouts)
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (fieldsLinked :
      ∀ parameter argument, (parameter, argument) ∈ callee.declaration.params.toList.zip arguments →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ∃ id, argument = .fvar id ∧ fieldLayoutsTop id = some positions)
    {headroom : Nat} (bounded : 1 + (headroom + budget) < 2 ^ 31) {name : Name}
    (named : name = callee.declaration.name) :
    ∀ {state finalState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
      {result : CertiLean.Runtime.Value} {callerFrame : List CertiLean.Runtime.Value},
      CoveredFact frame owned state →
      JoinsFact context (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) frame owned
        layoutsTop [] state →
      FieldShapes fieldLayoutsTop state →
      EvalArgs
          (CertiLean.Runtime.model
            { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with
              call := Source.closedCall
                (rt := CertiLean.Runtime.model
                  (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
                (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
                Source.Model.enter Source.Model.leave })
          state arguments values →
      ParametersTyped callee.declaration.params.toList values →
      CertiLean.Source.Ownership.Invariant.Entry
          (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
            values ++ callerFrame)
          state state →
      (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome) →
      Source.closedCall
          (rt := CertiLean.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
          Source.Model.enter Source.Model.leave name values state finalState result →
      (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
        CountedClightCallRunAboveTo (fun _ _ _ => True)
          (fun allocation sourceState memory =>
            scalar = true → ScalarHeapReady allocation sourceState memory)
          (fun _ _ _ => True) (input.headerProgram inline) (input.headerRuntime inline)
          Program.GeneratedMainInlineHeader.identifiers.projection callee.lowered.function
          (GeneratedValueType · callee.declaration.type) (headroom + budget) headroom
          (nonvoidEntries callee.declaration.params.toList values) state finalState result := by
  intro state finalState values result callerFrame holds joins fields evaluation typed entry _
    closed
  subst named
  obtain ⟨argumentsTagged, argumentShapes, argumentFields⟩ :=
    presentArgumentFacts linked fieldsLinked joins fields evaluation
  refine ⟨?_, ?_⟩
  · rcases Source.closedCall_cases closed with primitive | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · exact absurd (Source.Model.Prim.mem_primNames primitive) notExtern
    · intro _
      rfl
  cases scalar with
  | false =>
    intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary aboveAt relation counts _
    exact CountedClightCallRun.above (above := fun _ _ _ => True)
      (CountedClightCallReturn.callRun
        (joinsMemberCallReturnAt input inline module nodup callee baseContext_eq mem member
          notBoxed calls checked notExtern closed typed entry holds.2 joins.tagged
          argumentsTagged argumentShapes argumentFields headroom bounded))
      reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary aboveAt relation counts trivial
  | true =>
    exact CountedClightCallReturnAt.callRunAboveTo (fun _ _ _ _ _ ready => ready rfl)
      (scalarJoinsMemberCallReturnAt input inline module nodup callee baseContext_eq mem member
        notBoxed calls (resetCalls := true) checked notExtern closed typed entry holds.2
        joins.tagged argumentsTagged argumentShapes argumentFields headroom bounded)


/-- **The call of a wrapper `let y := f xs; return y` whose call passes erased arguments at void
parameters, from the runs of its callee, for all programs.** For a generated callee `top` in `P`
with distinct parameter names, whose name no modeled extern takes, whose body is a non-tail ordinary
call `let` (`OrdinaryCallLet`) of the internal function `function` with the return of its local
`y`: the parameters of the declaration `callee` have the void parameters of the call (`mask`), the
arguments at the parameters that are not void are locals (`variables`), the owned locals among the
owned arguments are `consumed`, and every closed call of the name of the call on its arguments from
a state with the covered fact, `JoinsFact` at `layoutsTop` and `FieldShapes` at `fieldLayoutsTop`
keeps the caller's reads and is a counted run of `function` from `headroom + budget` to `headroom`,
from the entries of the argument values at the parameters of `callee` that are not void, where
`ScalarHeapReady` holds when `scalar` does (`run`). Then every closed call of `P` of the name of
`top` on typed arguments from a state at `Entry`, in the heap scope, whose bound entry state has
`JoinsFact` at `layoutsTop`, `FieldShapes` at `fieldLayoutsTop` and, when `scalar` holds,
`ScalarHeapReady` at the entry worlds that extend a caller world of `premise`, is a
`CountedClightCallReturnAt premise` of the generated function of `top` from `headroom + budget` to
`headroom`, from the entries of the arguments at the parameters of `top` that are not void
(`nonvoidEntries`): `lower_presentCallReturnOfRun` at these facts, which the setup of the arguments
keeps. -/
theorem wrapperPresentCallReturnOfRun (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    (nodup : (P.map (·.name)).Nodup)
    {callee : Decl .impure} {function : Clight.Function} {scalar : Bool} {budget : Nat}
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (topMem : top.declaration ∈ P) (topExtern : top.declaration.name ∉ Source.primNames)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {declaration : LetDecl .impure} {resultId : FVarId} {consumed kept : List FVarId}
    (code_eq : top.code = .let declaration (.return resultId))
    (call :
      OrdinaryCallLet (input.headerProgram inline) top.directContext top.lowered.function
        declaration)
    (internal : call.fundef = .internal function)
    (notTail : Direct.isTailCall top.directContext (.let declaration (.return resultId)) = false)
    (mask :
      callee.params.toList.map (·.type.isVoid) = call.parameters.map (·.type.isVoid))
    (variables :
      ∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList, argument ≠ .erased)
    (parameterTypes :
      CallParameterTypes top.directContext call.arguments.toList
        callee.params.toList)
    (resultTyped :
      ∀ result, GeneratedValueType result callee.type →
        GeneratedValueType result declaration.type)
    (consumed_eq :
      (CertiLean.Runtime.ownedArguments (callee.params.toList.map (·.borrow))
        call.arguments.toList).filterMap CertiLean.Runtime.argumentLocal = consumed)
    (reorder :
      (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
        (top.declaration.params.toList.map (·.fvarId))).Perm (consumed ++ kept))
    (returnReady :
      ReturnTypeReadiness.ReturnReady top.directContext top.declaration.type resultId)
    {layoutsTop : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    {arguments frame : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (closed :
      Source.closedCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
        Source.Model.enter Source.Model.leave top.declaration.name arguments state finalState
        result)
    (typed : ParametersTyped top.declaration.params.toList arguments)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          arguments ++ frame) state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap)
    (entryJoins :
      ∀ entryState,
        bindParams
            (CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
            top.declaration.params.toList arguments (Source.Model.enter state) =
          some entryState →
        CoveredFact frame
            (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
              (top.declaration.params.toList.map (·.fvarId))) entryState →
          JoinsFact top.directContext
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) frame
            (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
              (top.declaration.params.toList.map (·.fvarId))) layoutsTop [] entryState)
    (entryFields :
      ∀ entryState,
        bindParams
            (CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
            top.declaration.params.toList arguments (Source.Model.enter state) =
          some entryState →
        FieldShapes fieldLayoutsTop entryState)
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (entryScalar :
      scalar = true → ∀ entryState,
        bindParams
            (CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
            top.declaration.params.toList arguments (Source.Model.enter state) =
          some entryState →
        ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
          premise reserved allocation memory →
          AllocationStateRelation Program.GeneratedMainInlineHeader.identifiers.projection
            reserved allocation state memory →
          ∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
            memory.PreservesExistingBlocks entryMemory →
            ScalarHeapReady entryAllocation entryState entryMemory)
    {headroom : Nat}
    (run :
      ∀ {state finalState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
        {result : CertiLean.Runtime.Value} {callerFrame : List CertiLean.Runtime.Value},
        CoveredFact frame
            (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
              (top.declaration.params.toList.map (·.fvarId))) state →
        JoinsFact top.directContext (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
            frame
            (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
              (top.declaration.params.toList.map (·.fvarId))) layoutsTop [] state →
        FieldShapes fieldLayoutsTop state →
        EvalArgs
            (CertiLean.Runtime.model
              { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with
                call := Source.closedCall
                  (rt := CertiLean.Runtime.model
                    (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
                  (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
                  Source.Model.enter Source.Model.leave })
            state call.arguments.toList values →
        ParametersTyped callee.params.toList values →
        CertiLean.Source.Ownership.Invariant.Entry
            (CertiLean.Runtime.ownedArguments (callee.params.toList.map (·.borrow))
              values ++ callerFrame)
            state state →
        (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
          (state.heap address).isSome) →
        Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
            Source.Model.enter Source.Model.leave call.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallRunAboveTo (fun _ _ _ => True)
            (fun allocation sourceState memory =>
              scalar = true → ScalarHeapReady allocation sourceState memory)
            (fun _ _ _ => True) (input.headerProgram inline) (input.headerRuntime inline)
            Program.GeneratedMainInlineHeader.identifiers.projection function
            (GeneratedValueType · callee.type) (headroom + budget) headroom
            (nonvoidEntries callee.params.toList values) state finalState result) :
    CountedClightCallReturnAt premise (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection top.lowered.function
      (GeneratedValueType · top.declaration.type) (headroom + budget) headroom
      (nonvoidEntries top.declaration.params.toList arguments) state finalState result := by
  rcases Source.closedCall_cases closed with primitive | ⟨d, inP, name_eq, body, value, entryState,
    bodyState, binding, execution, rfl⟩
  · exact absurd (Source.Model.Prim.mem_primNames primitive) topExtern
  obtain rfl := Source.eq_of_mem_of_name_eq nodup inP topMem name_eq
  have body_code : DeclValue.code body = .code top.code := value.symm.trans top.value
  injection body_code with body_eq
  subst body_eq
  have bindingWithCall :
      bindParams
          (CertiLean.Runtime.model
            { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with
              call :=
                Source.closedCall
                  (rt := CertiLean.Runtime.model
                    (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
                  (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
                  Source.Model.enter Source.Model.leave })
          top.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState :=
    (Source.bindParams_withCall
      (rt := CertiLean.Runtime.model
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
      (Source.closedCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
        Source.Model.enter Source.Model.leave) _ _ _).trans binding
  have covered := CoveredFact.bindParams distinct bindingWithCall entry scope
  exact lower_presentCallReturnOfRun top
    (keeps := fun state =>
      JoinsFact top.directContext
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) frame
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId))) layoutsTop [] state ∧
        FieldShapes fieldLayoutsTop state)
    (extra := fun allocation sourceState memory =>
      scalar = true → ScalarHeapReady allocation sourceState memory)
    code_eq call internal notTail variables parameterTypes resultTyped consumed_eq
    (fun keeps _ _ => .inr fun _ read => by
      cases keeps.1.tagged.locals read with
      | heap _ _ lookup => simp [lookup])
    reorder returnReady (Nat.le_refl _)
    (fun relation extension preservation ready scalar_eq =>
      ScalarHeapReady.keepsPreserveTarget relation extension preservation (ready scalar_eq))
    (fun holds keeps evaluation typed' entry' allocated called => by
      rw [← nonvoidEntries_eq_of_mask _ mask]
      exact run holds keeps.1 keeps.2 evaluation typed' entry' allocated called)
    typed bindingWithCall covered
    ⟨entryJoins entryState binding covered, entryFields entryState binding⟩
    (fun reserved allocation memory holds relation entryAllocation entryMemory extension
        preservation scalar_eq =>
      entryScalar scalar_eq entryState binding reserved allocation memory holds relation
        entryAllocation entryMemory extension preservation)
    execution

/-- **The call of a wrapper `let y := f xs; return y` of a joins member whose call passes erased
arguments at void parameters, from a caller state, for all programs.** At the premises of
`joinsMemberCallReturnAt` for the member `callee` of `P`, a generated callee `top` in `P` with
distinct parameter names, whose name no modeled extern takes, whose body is a non-tail ordinary call
`let` (`OrdinaryCallLet`) of the internal generated function of `callee` (`internal`), with the
return of its local `y`: the parameters of `callee` have the void parameters of the call (`mask`),
the arguments at the parameters that are not void are locals (`variables`), the owned locals among
the owned arguments are `consumed`, and the argument at
each parameter with layouts or field layouts is a local with them at the wrapper (`linked`,
`fieldsLinked`). Every closed call of `P` of the name of `top` on typed arguments from a state at
`Entry`, in the heap scope, whose bound entry state has `JoinsFact` at `layoutsTop`, `FieldShapes`
at `fieldLayoutsTop` and, when `scalar` holds, `ScalarHeapReady` at the entry worlds that extend a
caller world of `premise`, is a `CountedClightCallReturnAt premise` of the generated function of
`top` from `headroom + budget` to `headroom`, from the entries of the arguments at the parameters of
`top` that are not void (`nonvoidEntries`): `wrapperPresentCallReturnOfRun` with the runs of
`joinsMemberPresentRun`. -/
theorem joinsWrapperPresentCallReturn (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    (member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {scalar arms : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkJoinsMember scalar callee.directContext call budget shaped layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) fuel callee.code arms = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (topMem : top.declaration ∈ P) (topExtern : top.declaration.name ∉ Source.primNames)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {declaration : LetDecl .impure} {resultId : FVarId} {consumed kept : List FVarId}
    (code_eq : top.code = .let declaration (.return resultId))
    (call :
      OrdinaryCallLet (input.headerProgram inline) top.directContext top.lowered.function
        declaration)
    (internal : call.fundef = .internal callee.lowered.function)
    (notTail : Direct.isTailCall top.directContext (.let declaration (.return resultId)) = false)
    (named : call.name = callee.declaration.name)
    (mask :
      callee.declaration.params.toList.map (·.type.isVoid) = call.parameters.map (·.type.isVoid))
    (variables :
      ∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList, argument ≠ .erased)
    (parameterTypes :
      CallParameterTypes top.directContext call.arguments.toList
        callee.declaration.params.toList)
    (resultTyped :
      ∀ result, GeneratedValueType result callee.declaration.type →
        GeneratedValueType result declaration.type)
    (consumed_eq :
      (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
        call.arguments.toList).filterMap CertiLean.Runtime.argumentLocal = consumed)
    (reorder :
      (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
        (top.declaration.params.toList.map (·.fvarId))).Perm (consumed ++ kept))
    (returnReady :
      ReturnTypeReadiness.ReturnReady top.directContext top.declaration.type resultId)
    {layoutsTop : FVarId → Option (List ConstructorLayout)}
    (linked :
      ∀ parameter argument,
        (parameter, argument) ∈ callee.declaration.params.toList.zip call.arguments.toList →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ∃ id, argument = .fvar id ∧ layoutsTop id = some layouts)
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (fieldsLinked :
      ∀ parameter argument,
        (parameter, argument) ∈ callee.declaration.params.toList.zip call.arguments.toList →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ∃ id, argument = .fvar id ∧ fieldLayoutsTop id = some positions)
    {arguments frame : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (closed :
      Source.closedCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
        Source.Model.enter Source.Model.leave top.declaration.name arguments state finalState
        result)
    (typed : ParametersTyped top.declaration.params.toList arguments)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          arguments ++ frame) state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap)
    (entryJoins :
      ∀ entryState,
        bindParams
            (CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
            top.declaration.params.toList arguments (Source.Model.enter state) =
          some entryState →
        CoveredFact frame
            (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
              (top.declaration.params.toList.map (·.fvarId))) entryState →
          JoinsFact top.directContext
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) frame
            (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
              (top.declaration.params.toList.map (·.fvarId))) layoutsTop [] entryState)
    (entryFields :
      ∀ entryState,
        bindParams
            (CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
            top.declaration.params.toList arguments (Source.Model.enter state) =
          some entryState →
        FieldShapes fieldLayoutsTop entryState)
    {premise : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (entryScalar :
      scalar = true → ∀ entryState,
        bindParams
            (CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
            top.declaration.params.toList arguments (Source.Model.enter state) =
          some entryState →
        ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
          premise reserved allocation memory →
          AllocationStateRelation Program.GeneratedMainInlineHeader.identifiers.projection
            reserved allocation state memory →
          ∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
            memory.PreservesExistingBlocks entryMemory →
            ScalarHeapReady entryAllocation entryState entryMemory)
    (headroom : Nat) (bounded : 1 + (headroom + budget) < 2 ^ 31) :
    CountedClightCallReturnAt premise (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection top.lowered.function
      (GeneratedValueType · top.declaration.type) (headroom + budget) headroom
      (nonvoidEntries top.declaration.params.toList arguments) state finalState result :=
  wrapperPresentCallReturnOfRun input inline nodup top topMem topExtern distinct code_eq call
    internal notTail mask variables parameterTypes resultTyped consumed_eq reorder returnReady
    closed typed entry scope entryJoins entryFields entryScalar
    (joinsMemberPresentRun input inline module nodup callee baseContext_eq mem member notBoxed
      calls checked notExtern linked fieldsLinked bounded named)

/-- **The covered claim of a wrapper whose call passes erased arguments at void parameters, from
the runs of its callee, for all programs.** At the premises of `wrapperPresentCallReturnOfRun` at
the empty caller frame and the headroom `0`, with the runs `run` of the callee for every cost below
`2 ^ 31`, the wrapper `top` has the claim `CoveredJoinsPresentEntryRefines` in `P` at the cost
`budget`, the shapes `layoutsTop` and the field layouts `fieldLayoutsTop` of its parameters, from
the C arguments at its parameters that are not void: on arguments placed by a heap image,
`HeapBoundary.of_imageArguments` gives the caller world and `CountedClightCallReturnAt.returning`
runs `wrapperPresentCallReturnOfRun` there from `budget` to `0`, at the premise `ScalarHeapReady` of
the caller world when `scalar` holds. -/
theorem wrapperPresentRefinesOfRun (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    (nodup : (P.map (·.name)).Nodup)
    {callee : Decl .impure} {function : Clight.Function} {scalar : Bool} {budget : Nat}
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (topMem : top.declaration ∈ P) (topExtern : top.declaration.name ∉ Source.primNames)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {declaration : LetDecl .impure} {resultId : FVarId} {consumed kept : List FVarId}
    (code_eq : top.code = .let declaration (.return resultId))
    (call :
      OrdinaryCallLet (input.headerProgram inline) top.directContext top.lowered.function
        declaration)
    (internal : call.fundef = .internal function)
    (notTail : Direct.isTailCall top.directContext (.let declaration (.return resultId)) = false)
    (mask :
      callee.params.toList.map (·.type.isVoid) = call.parameters.map (·.type.isVoid))
    (variables :
      ∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList, argument ≠ .erased)
    (parameterTypes :
      CallParameterTypes top.directContext call.arguments.toList
        callee.params.toList)
    (resultTyped :
      ∀ result, GeneratedValueType result callee.type →
        GeneratedValueType result declaration.type)
    (consumed_eq :
      (CertiLean.Runtime.ownedArguments (callee.params.toList.map (·.borrow))
        call.arguments.toList).filterMap CertiLean.Runtime.argumentLocal = consumed)
    (reorder :
      (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
        (top.declaration.params.toList.map (·.fvarId))).Perm (consumed ++ kept))
    (returnReady :
      ReturnTypeReadiness.ReturnReady top.directContext top.declaration.type resultId)
    {layoutsTop : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (run :
      1 + (0 + budget) < 2 ^ 31 →
      ∀ {state finalState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
        {result : CertiLean.Runtime.Value} {callerFrame : List CertiLean.Runtime.Value},
        CoveredFact []
            (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
              (top.declaration.params.toList.map (·.fvarId))) state →
        JoinsFact top.directContext (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
            []
            (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
              (top.declaration.params.toList.map (·.fvarId))) layoutsTop [] state →
        FieldShapes fieldLayoutsTop state →
        EvalArgs
            (CertiLean.Runtime.model
              { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with
                call := Source.closedCall
                  (rt := CertiLean.Runtime.model
                    (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
                  (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
                  Source.Model.enter Source.Model.leave })
            state call.arguments.toList values →
        ParametersTyped callee.params.toList values →
        CertiLean.Source.Ownership.Invariant.Entry
            (CertiLean.Runtime.ownedArguments (callee.params.toList.map (·.borrow))
              values ++ callerFrame)
            state state →
        (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
          (state.heap address).isSome) →
        Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
            Source.Model.enter Source.Model.leave call.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallRunAboveTo (fun _ _ _ => True)
            (fun allocation sourceState memory =>
              scalar = true → ScalarHeapReady allocation sourceState memory)
            (fun _ _ _ => True) (input.headerProgram inline) (input.headerRuntime inline)
            Program.GeneratedMainInlineHeader.identifiers.projection function
            (GeneratedValueType · callee.type) (0 + budget) 0
            (nonvoidEntries callee.params.toList values) state finalState result) :
    CoveredJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P top.declaration
      top.lowered.function budget layoutsTop fieldLayoutsTop := by
  intro inputs initialMemory headroom room typed fits fieldsFit shapedInputs fieldInputs unshared
    casted
  obtain ⟨allocation, boundary, related, scalarHeap⟩ :=
    HeapBoundary.of_imageArguments Program.GeneratedMainInlineHeader.identifiers.projection inputs
      initialMemory room
  refine ⟨allocation, boundary, fun closed _ isCall => ?_⟩
  exact (wrapperPresentCallReturnOfRun
      (premise := fun _ allocation memory =>
        scalar = true → ScalarHeapReady allocation inputs.image.source memory)
      input inline nodup top topMem topExtern distinct code_eq call internal notTail
      mask variables parameterTypes resultTyped consumed_eq reorder returnReady (frame := [])
      closed typed
      (by rw [List.append_nil]; exact inputs.entry unshared)
      ⟨HeapImage.source_childrenPresent inputs.wellFormed, HeapImage.source_cascadeHeap _⟩
      (fun _ binding covered =>
        JoinsFact.of_imageArguments inputs distinct top.parameterTypes typed fits fieldsFit
          shapedInputs binding covered)
      (fun _ binding => FieldShapes.of_imageArguments inputs distinct fieldInputs binding)
      (fun scalar_eq _ binding _ _ _ holds relation _ _ extension preservation =>
        ScalarHeapReady.of_bindParams (holds scalar_eq) relation binding extension preservation)
      (run (by omega))).returning isCall boundary.relation (boundary.counts.mono (by omega))
    (fun _ held => by
      obtain ⟨_, _, lookup⟩ := held
      first | cases lookup | simp [HeapImage.noLocals] at lookup)
    (fun _ => scalarHeap)
    (related.presentEntries (fun parameter => parameter.type.isVoid) top.declaration.params.toList)
    casted

/-- **The covered claim of a wrapper of a joins member whose call passes erased arguments at void
parameters, for all programs (compiler IR → C refinement).** At the premises of `joinsWrapperPresentCallReturn`,
the wrapper `top` has the claim `CoveredJoinsPresentEntryRefines` in `P` at the cost `budget`, the
shapes `layoutsTop` and the field layouts `fieldLayoutsTop` of its parameters, from the C arguments
at its parameters that are not void: on arguments placed by a heap image,
`wrapperPresentRefinesOfRun` with the runs of `joinsMemberPresentRun`. -/
theorem joinsWrapperPresentRefines (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    (member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {scalar arms : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkJoinsMember scalar callee.directContext call budget shaped layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) fuel callee.code arms = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (topMem : top.declaration ∈ P) (topExtern : top.declaration.name ∉ Source.primNames)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {declaration : LetDecl .impure} {resultId : FVarId} {consumed kept : List FVarId}
    (code_eq : top.code = .let declaration (.return resultId))
    (call :
      OrdinaryCallLet (input.headerProgram inline) top.directContext top.lowered.function
        declaration)
    (internal : call.fundef = .internal callee.lowered.function)
    (notTail : Direct.isTailCall top.directContext (.let declaration (.return resultId)) = false)
    (named : call.name = callee.declaration.name)
    (mask :
      callee.declaration.params.toList.map (·.type.isVoid) = call.parameters.map (·.type.isVoid))
    (variables :
      ∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList, argument ≠ .erased)
    (parameterTypes :
      CallParameterTypes top.directContext call.arguments.toList
        callee.declaration.params.toList)
    (resultTyped :
      ∀ result, GeneratedValueType result callee.declaration.type →
        GeneratedValueType result declaration.type)
    (consumed_eq :
      (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
        call.arguments.toList).filterMap CertiLean.Runtime.argumentLocal = consumed)
    (reorder :
      (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
        (top.declaration.params.toList.map (·.fvarId))).Perm (consumed ++ kept))
    (returnReady :
      ReturnTypeReadiness.ReturnReady top.directContext top.declaration.type resultId)
    {layoutsTop : FVarId → Option (List ConstructorLayout)}
    (linked :
      ∀ parameter argument,
        (parameter, argument) ∈ callee.declaration.params.toList.zip call.arguments.toList →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ∃ id, argument = .fvar id ∧ layoutsTop id = some layouts)
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (fieldsLinked :
      ∀ parameter argument,
        (parameter, argument) ∈ callee.declaration.params.toList.zip call.arguments.toList →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ∃ id, argument = .fvar id ∧ fieldLayoutsTop id = some positions) :
    CoveredJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P top.declaration
      top.lowered.function budget layoutsTop fieldLayoutsTop :=
  wrapperPresentRefinesOfRun input inline nodup top topMem topExtern distinct code_eq call internal
    notTail mask variables parameterTypes resultTyped consumed_eq reorder returnReady
    fun bounded => joinsMemberPresentRun input inline module nodup callee baseContext_eq mem member
      notBoxed calls checked notExtern linked fieldsLinked bounded named

/-- **The covered claim of a wrapper from the wrapper check and the runs of its callee, at the
inline-closure header, for all programs.** The premises of `wrapperPresentRefinesOfRun` up to the
wrapper callee `top`, where the call table `wrapperModule` gives the name of the declaration
`callee` the C function `function` (`functions_eq`), the body of `top` passes `checkJoinsWrapper`
with the call check `coveredPresentCallAt` of `wrapperModule` over `callee` alone, the owned and the
borrowed parameters of `top`, and the layouts checks `joinsLayoutsLinkedPresent` at the layouts
`layoutsOf` and the field layouts `fieldLayoutsOf` of the parameters of `callee`, and every closed
call of the name of `callee` on arguments linked to these layouts runs `function` (`run`). The
ordinary call `let`, its internal function, void parameters, arguments, types and the owned locals
left come from `BodyModule.coveredPresentCallAt_sound` and `checkJoinsWrapper_sound`; the locals
among the owned arguments are `filterMap_argumentLocal_ownedArguments`, and the links of the
arguments are `joinsLayoutsLinkedPresent_sound`; then `wrapperPresentRefinesOfRun`. -/
theorem wrapperPresentRefinesOfRun_of_check (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    (nodup : (P.map (·.name)).Nodup)
    {callee : Decl .impure} {function : Clight.Function} {scalar : Bool} {budget : Nat}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (topMem : top.declaration ∈ P) (topExtern : top.declaration.name ∉ Source.primNames)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {functions : Name → Option Clight.Function}
    (wrapperModule : BodyModule (input.headerProgram inline) functions) (costs : Name → Nat)
    (functions_eq : functions callee.name = some function)
    {layoutsTop : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (wrapperChecked :
      checkJoinsWrapper
        (wrapperModule.coveredPresentCallAt [callee] top.directContext
          top.lowered.function costs)
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId)))
        (fun ids =>
          joinsLayoutsLinkedPresent callee.params.toList layoutsOf layoutsTop ids &&
            joinsLayoutsLinkedPresent callee.params.toList fieldLayoutsOf
              fieldLayoutsTop ids)
        top.code ((top.declaration.params.toList.filter (·.borrow)).map (·.fvarId)) = true)
    (run :
      ∀ {arguments : List (Arg .impure)} {name : Name},
      (∀ parameter argument, (parameter, argument) ∈ callee.params.toList.zip arguments →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ∃ id, argument = .fvar id ∧ layoutsTop id = some layouts) →
      (∀ parameter argument, (parameter, argument) ∈ callee.params.toList.zip arguments →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ∃ id, argument = .fvar id ∧ fieldLayoutsTop id = some positions) →
      1 + (0 + budget) < 2 ^ 31 → name = callee.name →
      ∀ {state finalState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
        {result : CertiLean.Runtime.Value} {callerFrame : List CertiLean.Runtime.Value},
        CoveredFact []
            (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
              (top.declaration.params.toList.map (·.fvarId))) state →
        JoinsFact top.directContext (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
            []
            (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
              (top.declaration.params.toList.map (·.fvarId))) layoutsTop [] state →
        FieldShapes fieldLayoutsTop state →
        EvalArgs
            (CertiLean.Runtime.model
              { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with
                call := Source.closedCall
                  (rt := CertiLean.Runtime.model
                    (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
                  (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
                  Source.Model.enter Source.Model.leave })
            state arguments values →
        ParametersTyped callee.params.toList values →
        CertiLean.Source.Ownership.Invariant.Entry
            (CertiLean.Runtime.ownedArguments (callee.params.toList.map (·.borrow))
              values ++ callerFrame)
            state state →
        (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
          (state.heap address).isSome) →
        Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
            Source.Model.enter Source.Model.leave name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallRunAboveTo (fun _ _ _ => True)
            (fun allocation sourceState memory =>
              scalar = true → ScalarHeapReady allocation sourceState memory)
            (fun _ _ _ => True) (input.headerProgram inline) (input.headerRuntime inline)
            Program.GeneratedMainInlineHeader.identifiers.projection function
            (GeneratedValueType · callee.type) (0 + budget) 0
            (nonvoidEntries callee.params.toList values) state finalState result) :
    CoveredJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P top.declaration
      top.lowered.function budget layoutsTop fieldLayoutsTop := by
  obtain ⟨declaration, resultId, flags, ids, cost, kept, code_eq, found, -, reorder, linked⟩ :=
    checkJoinsWrapper_sound wrapperChecked
  simp only [Bool.and_eq_true] at linked
  obtain ⟨linked, fieldsLinked⟩ := linked
  obtain ⟨call, function', d, lookup, internal, d_mem, d_named, notTail, mask, length, erased,
    present, variables, parameterTypes, resultTyped, flags_eq, -, -⟩ :=
    BodyModule.coveredPresentCallAt_sound found
  have d_eq := List.mem_singleton.mp d_mem
  subst d
  subst flags_eq
  rw [d_named] at functions_eq
  have function_eq : function' = function := Option.some.inj (lookup.symm.trans functions_eq)
  subst function'
  have returnReady :
      ReturnTypeReadiness.ReturnReady top.directContext top.declaration.type resultId := by
    have ready := top.returnTypesReady
    rw [code_eq] at ready
    cases ready with
    | letDecl next =>
      cases next with
      | «return» returnReady => exact returnReady
  exact wrapperPresentRefinesOfRun input inline nodup top topMem topExtern distinct code_eq call
    internal notTail mask variables parameterTypes resultTyped
    (CertiLean.Runtime.filterMap_argumentLocal_ownedArguments length erased present)
    reorder returnReady fun bounded =>
      run (joinsLayoutsLinkedPresent_sound linked present)
        (joinsLayoutsLinkedPresent_sound fieldsLinked present) bounded d_named.symm

/-- **The covered claim of a wrapper of a joins member from the wrapper check, at the inline-closure
header, for all programs.** The premises of `joinsWrapperPresentRefines` up to the wrapper callee
`top`, where the call table `wrapperModule` gives the name of the member its generated function
(`functions_eq`) and the body of `top` passes `checkJoinsWrapper` with the call check
`coveredPresentCallAt` of `wrapperModule` over the joins member alone (erased arguments at the void
parameters of the member, locals at the others), the owned and the borrowed parameters of `top`,
and the layouts checks `joinsLayoutsLinkedPresent` at the layouts and the field layouts. The
ordinary call `let`, its internal function, void parameters, arguments, types and the owned locals
left come from `BodyModule.coveredPresentCallAt_sound` and `checkJoinsWrapper_sound`; the locals
among the owned arguments are `filterMap_argumentLocal_ownedArguments`, and the links of the
arguments are `joinsLayoutsLinkedPresent_sound`; then `wrapperPresentRefinesOfRun_of_check` with
the runs of `joinsMemberPresentRun`. -/
theorem joinsWrapperPresentRefines_of_check (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    (member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {scalar arms : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkJoinsMember scalar callee.directContext call budget shaped layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))) fuel callee.code arms = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (topMem : top.declaration ∈ P) (topExtern : top.declaration.name ∉ Source.primNames)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {functions : Name → Option Clight.Function}
    (wrapperModule : BodyModule (input.headerProgram inline) functions) (costs : Name → Nat)
    (functions_eq : functions callee.declaration.name = some callee.lowered.function)
    {layoutsTop : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (wrapperChecked :
      checkJoinsWrapper
        (wrapperModule.coveredPresentCallAt [callee.declaration] top.directContext
          top.lowered.function costs)
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId)))
        (fun ids =>
          joinsLayoutsLinkedPresent callee.declaration.params.toList layoutsOf layoutsTop ids &&
            joinsLayoutsLinkedPresent callee.declaration.params.toList fieldLayoutsOf
              fieldLayoutsTop ids)
        top.code ((top.declaration.params.toList.filter (·.borrow)).map (·.fvarId)) = true) :
    CoveredJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P top.declaration
      top.lowered.function budget layoutsTop fieldLayoutsTop :=
  wrapperPresentRefinesOfRun_of_check input inline nodup top topMem topExtern distinct
    wrapperModule costs functions_eq wrapperChecked
    fun linked fieldsLinked bounded named =>
      joinsMemberPresentRun input inline module nodup callee baseContext_eq mem member notBoxed
        calls checked notExtern linked fieldsLinked bounded named

/-- **The covered claim of a wrapper of a joins member, at the inline-closure header, for all
programs.** The input `input` is a wrapper whose generated callee `top` (`declaration_eq`) has a
body that passes `checkJoinsWrapper` with the call check `BodyModule.coveredPresentCallAt` of the
call table `wrapperModule`, which gives the name of the joins member its function (`functions_eq`),
over the joins member alone (erased arguments at the void parameters of the member, locals at the
others), the owned and the borrowed parameters of `top`, and the layouts checks
`joinsLayoutsLinkedPresent` of the member's parameters at
`layoutsOf` and `layoutsTop` and at the field layouts `fieldLayoutsOf` and `fieldLayoutsTop`; the
joins member `joinsMember` has a joined callee `member` with its declaration and the base context of
the input, in the function section with a non-boxed entry, whose body passes `checkJoinsMember`
(`checkCoveredJoinsOn` at the field layouts `fieldLayoutsOf`, or `checkScalarJoinsWith … true` when
`scalar` holds) with the call check `BodyModule.coveredCallAt` of `module` over the members
`members`, within `budget`; the members are checked as in `coveredCasesWrapperRefines`. Then the
wrapper has the claim `CoveredJoinsPresentEntryRefines` at `budget`, `layoutsTop` and
`fieldLayoutsTop` in the module of the joins member, the input and the members: the members' covered
signatures (`CoveredModule.exists_of_header`) with the input and the joins member in front
(`CoveredModule.cons`), the call check of the member (`BodyModule.coveredCallsCheckedAt`) and
`joinsWrapperPresentRefines_of_check`. -/
theorem coveredJoinsWrapperPresentRefines (input : Input) (inline : input.inlineClosure = true)
    {members : List Input} (joinsMember : Input)
    (callProfile : BodyProfile (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls
          (joinsMember.declaration :: input.declaration :: members.map Input.declaration))))
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    {wrapperFunctions : Name → Option Clight.Function}
    (wrapperModule : BodyModule (input.headerProgram inline) wrapperFunctions)
    (costs : Name → Nat)
    (callees : ∀ member ∈ members, ∃ callee : GeneratedCallee (input.headerProgram inline)
        (input.headerRuntime inline),
      callee.declaration = member.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        moduleFunctions members member.declaration.name = some callee.lowered.function ∧
        ∃ fuel budget, budget ≤ costs member.declaration.name ∧
          checkCoveredBody callee.directContext
            (module.coveredCall callProfile (members.map Input.declaration) callee costs)
            fuel budget (CertiLean.Runtime.ownedArguments
              (member.declaration.params.toList.map (·.borrow))
              (member.declaration.params.toList.map (·.fvarId))) callee.code = true)
    (member : JoinedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (memberDeclaration : member.declaration = joinsMember.declaration)
    (memberBase : member.baseContext = input.resolved.context input.runtime)
    (memberSection :
      EmittedFunctionSectionMember input.resolved input.runtime member.declaration
        member.placement)
    (notBoxed :
      ¬((input.resolved.context input.runtime).closureMaxArgs < member.declaration.params.size ∧
        memberSection.info.boxedName = true))
    {scalar arms : Bool} {memberFuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (memberChecked :
      checkJoinsMember scalar member.directContext
        (module.coveredCallAt callProfile (members.map Input.declaration) member.directContext
          member.lowered.function costs) budget shaped layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (member.declaration.params.toList.map (·.borrow))
          (member.declaration.params.toList.map (·.fvarId))) memberFuel member.code arms = true)
    (top : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (declaration_eq : top.declaration = input.declaration)
    (functions_eq : wrapperFunctions member.declaration.name = some member.lowered.function)
    {layoutsTop : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsTop : FVarId → Option (List (Nat × List ConstructorLayout))}
    (wrapperChecked :
      checkJoinsWrapper
        (wrapperModule.coveredPresentCallAt [member.declaration] top.directContext
          top.lowered.function costs)
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          (top.declaration.params.toList.map (·.fvarId)))
        (fun ids =>
          joinsLayoutsLinkedPresent member.declaration.params.toList layoutsOf layoutsTop ids &&
            joinsLayoutsLinkedPresent member.declaration.params.toList fieldLayoutsOf
              fieldLayoutsTop ids)
        top.code ((top.declaration.params.toList.filter (·.borrow)).map (·.fvarId)) = true)
    (notExtern : ∀ x ∈ joinsMember :: input :: members, x.declaration.name ∉ Source.primNames)
    (nodup : ((joinsMember :: input :: members).map (·.declaration.name)).Nodup)
    (distinct : ∀ x ∈ joinsMember :: input :: members,
      (x.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    CoveredJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls
          (joinsMember.declaration :: input.declaration :: members.map Input.declaration)))
      (joinsMember.declaration :: input.declaration :: members.map Input.declaration)
      top.declaration top.lowered.function budget layoutsTop fieldLayoutsTop := by
  have nodupP : ((joinsMember.declaration :: input.declaration ::
      members.map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_cons, List.map_cons, List.map_map]; exact nodup
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nodup
  obtain ⟨⟨-, memberMembers⟩, inputMembers, membersNodup⟩ := nodup
  obtain ⟨signatures, covered, named, onlyMembers⟩ := CoveredModule.exists_of_header
    (P := members.map Input.declaration) input.programCertificate []
    (input.inlineHeader_build_eq inline)
    (GlobalInfo.ofDecls
      (joinsMember.declaration :: input.declaration :: members.map Input.declaration))
    callProfile module costs
    (fun d mem => by
      obtain ⟨x, inMembers, rfl⟩ := List.mem_map.mp mem
      exact callees x inMembers)
    (by rw [List.map_map]; exact membersNodup)
    (fun _ _ lookup => moduleFunctions_mapped lookup)
    (fun _ _ _ _ _ call d mem same => by
      obtain ⟨x, inMembers, rfl⟩ := List.mem_map.mp mem
      exact notExtern x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inMembers))
        (same ▸ Source.Model.Prim.mem_primNames call))
    (fun d mem => by
      obtain ⟨x, inMembers, rfl⟩ := List.mem_map.mp mem
      exact distinct x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inMembers)))
  have notMember : ∀ n : Name, n ∉ members.map (·.declaration.name) →
      ∀ name signature, signatures name = some signature → n ≠ name := by
    intro n absent name signature some_eq same
    obtain ⟨⟨d, mem, d_named⟩, -⟩ := onlyMembers name signature some_eq
    obtain ⟨x, inMembers, rfl⟩ := List.mem_map.mp mem
    exact absent (List.mem_map.mpr ⟨x, inMembers, d_named.trans same.symm⟩)
  have covers : ∀ name function, moduleFunctions members name = some function →
      CountedSignature.functions signatures name = some function := by
    intro name function lookup
    obtain ⟨d, mem, rfl⟩ := moduleFunctions_mapped lookup
    obtain ⟨signature, signature_eq, -, -, functions_eq⟩ := named d mem
    unfold CountedSignature.functions
    rw [signature_eq]
    exact congrArg some (Option.some.inj (functions_eq.symm.trans lookup))
  have calls : CoveredCallsChecked member.directContext member.lowered.function signatures
      (module.coveredCallAt callProfile (members.map Input.declaration) member.directContext
        member.lowered.function costs) :=
    BodyModule.coveredCallsCheckedAt covers covered.declaration_eq
      (fun name signature some_eq => (onlyMembers name signature some_eq).2)
  exact joinsWrapperPresentRefines_of_check input inline
    ((covered.cons input.declaration (notMember _ inputMembers)).cons joinsMember.declaration
      (notMember _ memberMembers))
    nodupP member memberBase (by rw [memberDeclaration]; exact List.mem_cons_self ..)
    memberSection notBoxed calls memberChecked
    (by rw [memberDeclaration]; exact notExtern joinsMember (List.mem_cons_self ..)) top
    (by rw [declaration_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (by rw [declaration_eq]
        exact notExtern input (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (by rw [declaration_eq]
        exact distinct input (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    wrapperModule costs functions_eq wrapperChecked

end Closing.Input

end CertiLean.EndToEnd
