/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.ClaimDispatcher
public import CertiLean.Simulation.Concrete.Data.ApplicationTower

/-!
# Total correctness over the dispatcher with `lean_apply_n`, from Boolean checks

`totalCorrect_of_computes_calledExternalsCheck` (`Contract.Rows.ClaimDispatcher`) gives total correctness
at the dispatcher, which has no rule for `lean_apply_n` (`src/runtime/apply.cpp`). The runtime
`ClosureApplicationRuntimeLayer.extend program (dispatcher program)` adds the rules `exclusive` and
`shared` of `ClosureApplicationRuntimeLayer.Call`, whose callee, an internal function of `program`
of the type `ClosureApplicationRuntimeLayer.calleeFunctionType arity`, runs inside the program at
the dispatcher. This module states total correctness at that runtime from Boolean checks:

* `applyCalleesCheck program functions`: every internal function that `program` defines at the
  callee type of its number of parameters is defined at an identifier of `functions`;
* `definedFunctions_of_applyCalleesCheck`: then every internal function that the global
  environment of `program` finds at a callee type is a function of `DefinedFunctions program
  functions`, the premise `callees` of `ClosureApplicationRuntimeLayer.externalsFunctional_tower`;
* `totalCorrect_of_computes_applyCalleesCheck_tower`: total correctness at
  `ClosureApplicationRuntimeLayer.tower program (dispatcher program) n`, for every `n`, when the
  checks of `totalCorrect_of_computes_calledExternalsCheck` hold, the list `allowed` may also hold
  `lean_alloc_closure`, `lean_closure_set` (`GeneratedRuntime.ClosurePayload`) and `lean_apply_n`
  at every fixed arity (`ClosureApplicationRuntimeLayer.ApplyPayload`), and `applyCalleesCheck
  program functions` holds. The callees of `lean_apply_n` are then in the same set closed under
  calls at every level, the dispatcher has no transition for any `lean_apply_n`
  (`GeneratedRuntime.apply_not_call`), and the calls of every level are functional
  (`ClosureApplicationRuntimeLayer.externalsFunctional_tower`): `n` nested levels of application;
* `totalCorrect_of_computes_applyCalleesCheck`: its case `n = 1`, at
  `ClosureApplicationRuntimeLayer.extend program (dispatcher program)` (one level of application).

tests/CertiLeanTest/Header/ApplicationTotal.lean instantiates every premise.
-/

@[expose] public section

namespace CertiLean.Tactic.Header

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Source.Claim
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Runtime.Header.Inline

/-- Whether every internal function that `program` defines at the type through which
`lean_apply_n` calls the function of a closure of its number of parameters
(`ClosureApplicationRuntimeLayer.calleeFunctionType`) is defined at an identifier of `functions`. -/
def applyCalleesCheck (program : CheckedProgram) (functions : List Clight.Ident) : Bool :=
  program.input.definitions.all fun definition =>
    match definition.2 with
    | .function (.internal function) =>
      !typeBeq (ClightSemantics.functionType function)
          (ClosureApplicationRuntimeLayer.calleeFunctionType function.parameters.length) ||
        functions.contains definition.1
    | _ => true

/-- **The callees of `lean_apply_n` from a Boolean check.** When the definition names of `program`
are distinct and `applyCalleesCheck program functions` holds, every internal function that the
global environment of `program` finds at a value and whose type is
`ClosureApplicationRuntimeLayer.calleeFunctionType arity` is defined at an identifier of
`functions` (`DefinedFunctions`). -/
theorem definedFunctions_of_applyCalleesCheck {program : CheckedProgram}
    {functions : List Clight.Ident}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (check : applyCalleesCheck program functions = true) {value : Value}
    {function : Clight.Function} {arity : Nat}
    (found : (Global.ofProgram program.input).findFunction value = some (.internal function))
    (type : ClightSemantics.functionType function =
      ClosureApplicationRuntimeLayer.calleeFunctionType arity) :
    DefinedFunctions program functions function := by
  obtain ⟨identifier, member⟩ := Global.ofProgram_findFunction_mem found
  have arity_eq : function.parameters.length = arity := by
    have count := congrArg (fun type : Clight.CType => match type with
      | .function parameters _ _ => parameters.length
      | _ => 0) type
    simpa only [ClightSemantics.functionType, ClosureApplicationRuntimeLayer.calleeFunctionType,
      List.length_map, List.length_replicate] using count
  have entry := List.all_eq_true.mp check _ member
  simp only [type, ← arity_eq, Clight.typeBeq_self, Bool.not_true, Bool.false_or] at entry
  refine ⟨identifier, List.contains_iff_mem.mp entry, ?_⟩
  have lookup : ∀ {definitions : List (Clight.Ident × Clight.GlobDef)},
      (definitions.map Prod.fst).Nodup →
        (identifier, .function (.internal function)) ∈ definitions →
          definitions.lookup identifier = some (.function (.internal function)) := by
    intro definitions
    induction definitions with
    | nil => intro _ member; cases member
    | cons head tail ih =>
      intro nodup member
      obtain ⟨key, definition⟩ := head
      rw [List.map_cons, List.nodup_cons] at nodup
      rcases List.mem_cons.mp member with head_eq | tail_mem
      · cases head_eq
        exact List.lookup_cons_self
      · have identifier_ne : identifier ≠ key := by
          rintro rfl
          exact nodup.1 (List.mem_map.mpr ⟨_, tail_mem, rfl⟩)
        rw [List.lookup_cons, show (identifier == key) = false by simpa using identifier_ne]
        exact ih nodup.2 tail_mem
  exact lookup namesNodup member

/-- **Total correctness over `n` application layers on the dispatcher, from Boolean checks.** The checks
of `totalCorrect_of_computes_applyCalleesCheck` give total correctness at
`ClosureApplicationRuntimeLayer.tower program (dispatcher program) n` for every `n`: the callees
of `lean_apply_n` at every level are in the set of `functions` closed under calls
(`applyCalleesCheck`), and the calls are functional at every level
(`ClosureApplicationRuntimeLayer.externalsFunctional_tower`, over the dispatcher, which has no rule
for `lean_apply_n` at any fixed arity). -/
theorem totalCorrect_of_computes_applyCalleesCheck_tower {A B : Type} {program : CheckedProgram}
    {functions : List Clight.Ident} {allowed : List Clight.ExternalFunction}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (closedCheck : callsClosedCheck program functions = true)
    (externalsCheck : calledExternalsCheck program functions allowed = true)
    (allowedFunctional : ∀ external ∈ allowed,
      ((GeneratedRuntime.Payload external ∨ GeneratedRuntime.ClosurePayload external) ∨
          ReleaseExternal external ∨ BignumExternal external) ∨
        ClosureApplicationRuntimeLayer.ApplyPayload external)
    (calleesCheck : applyCalleesCheck program functions = true)
    {identifier : Clight.Ident} (member : identifier ∈ functions) {function : Clight.Function}
    (lookup : program.input.definitions.lookup identifier = some (.function (.internal function)))
    {args : A → List Concrete.Value} {out : B → Concrete.Value}
    (inj : ∀ b b', out b = out b' → b = b') {f : A → B} (n : Nat)
    (h : ∀ a, Computes program
      (ClosureApplicationRuntimeLayer.tower program (dispatcher program) n) function (args a)
      (out (f a))) :
    TotalCorrect
      (clightSystem program
        (ClosureApplicationRuntimeLayer.tower program (dispatcher program) n) function)
      (clightCallInputs program
        (ClosureApplicationRuntimeLayer.tower program (dispatcher program) n) args)
      (clightOutputs program
        (ClosureApplicationRuntimeLayer.tower program (dispatcher program) n) out inj) f := by
  have notApply : ∀ {external : Clight.ExternalFunction} {arguments : List Concrete.Value}
      {memory : Memory.State} {trace : (dispatcher program).Trace} {result : Concrete.Value}
      {finalMemory : Memory.State},
      ClosureApplicationRuntimeLayer.ApplyPayload external →
        ¬ (dispatcher program).externalCall external arguments memory trace result finalMemory :=
    GeneratedRuntime.apply_not_call (base := Runtime.Interface.empty) (program := program)
      (ids := dispatcherIds) fun _ call => call
  have dispatcherFunctional : ClightSemantics.ExternalsFunctional
      (clightModel program (dispatcher program))
        (fun external =>
          (GeneratedRuntime.Payload external ∨ GeneratedRuntime.ClosurePayload external) ∨
            ReleaseExternal external ∨ BignumExternal external) := by
    intro _ _ _ _ _ _ _ _ _ external h h'
    rcases external with (payload | closure) | release
    · exact externalsFunctional_dispatcher_payloadReleaseBignum program program (.inl payload)
        h h'
    · exact externalsFunctional_dispatcher_closures program program (.inr closure) h h'
    · exact externalsFunctional_dispatcher_payloadReleaseBignum program program (.inr release)
        h h'
  have sub : ∀ {external}, CalledExternals program functions external →
      ((GeneratedRuntime.Payload external ∨ GeneratedRuntime.ClosurePayload external) ∨
          ReleaseExternal external ∨ BignumExternal external) ∨
        ClosureApplicationRuntimeLayer.ApplyPayload external :=
    fun called => allowedFunctional _ (mem_of_calledExternalsCheck externalsCheck called)
  exact totalCorrect_of_computes_externalCallsClosed
    (externalCallsClosed_of_callsClosedCheck namesNodup closedCheck)
    (fun called h h' => ClosureApplicationRuntimeLayer.externalsFunctional_tower
      (fun _ => externalCallsClosed_of_callsClosedCheck namesNodup closedCheck) sub
      (fun _ => fun found type => definedFunctions_of_applyCalleesCheck namesNodup calleesCheck
        found type)
      dispatcherFunctional notApply n (sub called) h h')
    ⟨identifier, member, lookup⟩ inj h

/-- **Total correctness over the dispatcher with `lean_apply_n`, from Boolean checks.** When the definition
names of `program` are distinct, `callsClosedCheck program functions` holds, every external
function that the functions of `functions` call is in `allowed` (`calledExternalsCheck`), each
member of `allowed` is a payload of the generated runtime, `lean_alloc_closure` or
`lean_closure_set` (`GeneratedRuntime.ClosurePayload`), a release call, a big-number function of
`lean.h` (`EndToEnd.BignumExternal`) or `lean_apply_n` at a fixed arity
(`ClosureApplicationRuntimeLayer.ApplyPayload`), every internal function of `program` at a
callee type of `lean_apply_n` is defined at an identifier of `functions` (`applyCalleesCheck`),
`function` is the internal function that `program` defines at a member of `functions`, and the
call of `function` on `args a` at `ClosureApplicationRuntimeLayer.extend program (dispatcher
program)` `Computes` `out (f a)` for every `a`, then every execution of `clightSystem program
(ClosureApplicationRuntimeLayer.extend program (dispatcher program)) function` from a call on
`args a` with a call continuation, from every memory, ends, and every outcome at which it ends is
`out (f a)`: the case `n = 1` of `totalCorrect_of_computes_applyCalleesCheck_tower`, since
`ClosureApplicationRuntimeLayer.tower program (dispatcher program) 1` is
`ClosureApplicationRuntimeLayer.extend program (dispatcher program)` by definition. -/
theorem totalCorrect_of_computes_applyCalleesCheck {A B : Type} {program : CheckedProgram}
    {functions : List Clight.Ident} {allowed : List Clight.ExternalFunction}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (closedCheck : callsClosedCheck program functions = true)
    (externalsCheck : calledExternalsCheck program functions allowed = true)
    (allowedFunctional : ∀ external ∈ allowed,
      ((GeneratedRuntime.Payload external ∨ GeneratedRuntime.ClosurePayload external) ∨
          ReleaseExternal external ∨ BignumExternal external) ∨
        ClosureApplicationRuntimeLayer.ApplyPayload external)
    (calleesCheck : applyCalleesCheck program functions = true)
    {identifier : Clight.Ident} (member : identifier ∈ functions) {function : Clight.Function}
    (lookup : program.input.definitions.lookup identifier = some (.function (.internal function)))
    {args : A → List Concrete.Value} {out : B → Concrete.Value}
    (inj : ∀ b b', out b = out b' → b = b') {f : A → B}
    (h : ∀ a, Computes program
      (ClosureApplicationRuntimeLayer.extend program (dispatcher program)) function (args a)
      (out (f a))) :
    TotalCorrect
      (clightSystem program
        (ClosureApplicationRuntimeLayer.extend program (dispatcher program)) function)
      (clightCallInputs program
        (ClosureApplicationRuntimeLayer.extend program (dispatcher program)) args)
      (clightOutputs program
        (ClosureApplicationRuntimeLayer.extend program (dispatcher program)) out inj) f :=
  totalCorrect_of_computes_applyCalleesCheck_tower namesNodup closedCheck externalsCheck
    allowedFunctional calleesCheck member lookup inj 1 h

/-- The externals of `lean_apply_1` to `lean_apply_16`, the fixed arities `1` to
`closureMaxArgs = 16` of `lean_apply_n` (`ClosureApplicationRuntimeLayer.applyExternal`), in
order. -/
def applyExternals : List Clight.ExternalFunction :=
  (List.finRange 16).map fun n =>
    ClosureApplicationRuntimeLayer.applyExternal LP64ClightContext.context
      ⟨n.val + 1, Nat.succ_pos _, n.isLt⟩

/-- The external functions other than big-number functions of `lean.h` that a total correctness claim of
a closure root at `ClosureApplicationRuntimeLayer.extend program (dispatcher program)` may call:
those of the dispatcher (`EndToEnd.dispatcherExternals`), `lean_alloc_closure`,
`lean_closure_set` and `lean_apply_1` to `lean_apply_16` (`applyExternals`). A claim adds the
big-number functions that its functions call (`functional_of_mem_closureAllowed`). -/
def closureAllowed : List Clight.ExternalFunction :=
  dispatcherExternals ++
    (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context ::
      ClosureRuntimeLayer.setterExternal LP64ClightContext.context :: applyExternals)

/-- **The premise `allowedFunctional` of `totalCorrect_of_computes_applyCalleesCheck` at
`closureAllowed ++ bignums`**, for every list `bignums` of big-number functions of `lean.h`
(`check`, which the kernel decides). Every member is a payload or a release call of the
dispatcher, a closure payload (`GeneratedRuntime.ClosurePayload`), a big-number function
(`BignumExternal`, `bignumExternal_of_eq_true`) or one of `lean_apply_1` to `lean_apply_16`, an
external of `ClosureApplicationRuntimeLayer.ApplyPayload`. -/
theorem functional_of_mem_closureAllowed {bignums : List Clight.ExternalFunction}
    (check : bignums.all bignumExternal = true) :
    ∀ external ∈ closureAllowed ++ bignums,
      ((GeneratedRuntime.Payload external ∨ GeneratedRuntime.ClosurePayload external) ∨
          ReleaseExternal external ∨ BignumExternal external) ∨
        ClosureApplicationRuntimeLayer.ApplyPayload external := by
  intro external member
  rcases List.mem_append.mp member with member | member
  · rcases List.mem_append.mp member with member | member
    · rcases payloadRelease_of_mem_dispatcherExternals external member with h | h
      · exact .inl (.inl (.inl h))
      · exact .inl (.inr (.inl h))
    · rcases List.mem_cons.mp member with rfl | member
      · exact .inl (.inl (.inr (.inl rfl)))
      rcases List.mem_cons.mp member with rfl | member
      · exact .inl (.inl (.inr (.inr rfl)))
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp member
      exact .inr ⟨_, rfl⟩
  · exact .inl (.inr (.inr
      (bignumExternal_of_eq_true (List.all_eq_true.mp check external member))))

end CertiLean.Tactic.Header
