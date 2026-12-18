/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureSharedReached

/-!
# The law of a body with released closures, construct by construct

`BodyKeepsReady primitives parameters code` (in `CertiLean.EndToEnd.Closing.ClosureSharedReached`)
is the law of a body that `RunCallTarget.bodyRuns_keepsReadyWith` and
`Primitives.closeCallsAt_keepsReady` turn into `CallsKeepReady` of the body runs, the premise
`calls` of `ClosureSharedReached.exists_returnReady`. This module proves it for the constructs of a
body, for every primitives and every parameter list:

* `BodyKeepsReady.sublist`: the law on fewer parameters gives the law on more. The values of the
  other parameters leave the worklist, and a worklist with fewer values is still ready
  (`ReleaseReady.sub`).
* `BodyKeepsReady.returnedOwned`: a body that returns one of its parameters.
* `BodyKeepsReady.unreachable`: an unreachable body returns no value.
* `BodyKeepsReady.cases`: a case on a local, when every alternative meets the law on the same
  parameters (the selected alternative runs from the entry state of the case).
* `BodyKeepsReady.letKept`: a `let` whose value keeps the state, when its continuation meets the
  law on the same parameters and the bound local is none of them; `.letErased` and
  `.letObjectProjection` are its instances at an erased value and at an object field.

Join points take an induction over the execution, since a jump runs the body of a join point
declared earlier, under the join points of the jump. `ReadyBody primitives parameters code` is the
class of bodies built from the constructs above, join points whose bodies are in the class on
their own parameters (distinct names), and jumps whose arguments are parameters.
`ReadyJoins primitives joins` says every join point of `joins` is such a body.
`ReadyBody.returns` proves, by induction over the execution, that a returning run of a body of the
class keeps the heap and the allocation frontier and returns the value of a parameter at the
entry state, and `ReadyBody.keepsReady` turns that into `BodyKeepsReady`. `readyBodyCheck` decides a
part of the class (bindings of erased values, field projections and sharedness tests) and
`readyBodyCheck_sound` proves it sound, so `readyBodyCheck_keepsReady` gives the law of every body
it accepts.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete

/-- The law on fewer parameters gives the law on more (`BodyKeepsReady`): the worklist of the
parameters `parameters'`, a sublist of `parameters`, has fewer values, and a worklist with fewer
values is still ready (`ReleaseReady.sub`). For every primitives and code. -/
theorem BodyKeepsReady.sublist {primitives : CertiLean.Runtime.Primitives}
    {parameters parameters' : List FVarId} {code : Code .impure}
    (law : BodyKeepsReady primitives parameters' code) (sublist : parameters'.Sublist parameters) :
    BodyKeepsReady primitives parameters code := by
  intro entryState _ _ erased frame kept ready execution
  exact law erased frame kept ⟨ready.1.sub fun item =>
      ((sublist.filterMap entryState.read).append (List.Sublist.refl frame)).count_le item,
    ready.2⟩ execution

/-- A body that returns one of its parameters keeps worklists ready (`BodyKeepsReady`): the law of
a body that returns its one owned local (`BodyKeepsReady.returned`) on more parameters
(`BodyKeepsReady.sublist`). For every primitives, parameter list and parameter. -/
theorem BodyKeepsReady.returnedOwned {primitives : CertiLean.Runtime.Primitives}
    {parameters : List FVarId} {localId : FVarId} (member : localId ∈ parameters) :
    BodyKeepsReady primitives parameters (.return localId) :=
  (BodyKeepsReady.returned localId).sublist (List.singleton_sublist.2 member)

/-- An unreachable body keeps worklists ready (`BodyKeepsReady`): it returns no value. For every
primitives and parameter list. -/
theorem BodyKeepsReady.unreachable {primitives : CertiLean.Runtime.Primitives}
    {parameters : List FVarId} (type : Expr) :
    BodyKeepsReady primitives parameters (.unreach type) := by
  intro _ _ _ _ _ _ _ execution
  cases (CertiLean.Exec.unreachable_iff _ _ _ _ _).1 execution

/-- A case on a local keeps worklists ready (`BodyKeepsReady`) when the code of every alternative
does on the same parameters: the selected alternative runs from the entry state of the case. For
every primitives, parameter list and case. -/
theorem BodyKeepsReady.cases {primitives : CertiLean.Runtime.Primitives}
    {parameters : List FVarId} {split : Cases .impure}
    (alternatives : ∀ alternative ∈ split.alts.toList,
      BodyKeepsReady primitives parameters alternative.getCode) :
    BodyKeepsReady primitives parameters (.cases split) := by
  intro _ _ _ erased frame kept ready execution
  obtain ⟨_, _, _, _, _, selection, run⟩ := (CertiLean.Exec.cases_iff _ _ _ _ _).1 execution
  obtain ⟨alternative, member, rfl⟩ := CertiLean.selectAlt?_mem selection
  exact alternatives alternative member erased frame kept ready run

/-- A `let` whose value keeps the state keeps worklists ready (`BodyKeepsReady`) when its
continuation does on the same parameters and the bound local is none of them (`fresh`): the
written local leaves the values of the parameters, the heap and the frontier as they are. For
every primitives, parameter list, binding and continuation. -/
theorem BodyKeepsReady.letKept {primitives : CertiLean.Runtime.Primitives}
    {parameters : List FVarId} {decl : LetDecl .impure} {next : Code .impure}
    (fresh : ∀ parameter ∈ parameters, parameter.name ≠ decl.fvarId.name)
    (kept : ∀ state later value, EvalLet (CertiLean.Runtime.model primitives) state decl.type
      decl.value later value → later = state)
    (law : BodyKeepsReady primitives parameters next) :
    BodyKeepsReady primitives parameters (.let decl next) := by
  intro entryState _ _ erased frame inPlace ready execution
  obtain ⟨_, value, evaluated, run⟩ := (CertiLean.Exec.let_iff _ _ _ _ _ _).1 execution
  rw [kept _ _ _ evaluated] at run
  refine law (entryState := entryState.write decl.fvarId value) erased frame
    (fun address same => inPlace address same) ?_ run
  have reads : parameters.filterMap (entryState.write decl.fvarId value).read =
      parameters.filterMap entryState.read :=
    CertiLean.Runtime.State.filterMap_read_write fresh
  rw [reads]
  exact ready.of_heap_eq (by cases erased <;> rfl) (by cases erased <;> rfl)

/-- A `let` of an erased value keeps worklists ready (`BodyKeepsReady`) when its continuation does
on the same parameters, none of them the bound local (`BodyKeepsReady.letKept`). -/
theorem BodyKeepsReady.letErased {primitives : CertiLean.Runtime.Primitives}
    {parameters : List FVarId} {decl : LetDecl .impure} {next : Code .impure}
    (fresh : ∀ parameter ∈ parameters, parameter.name ≠ decl.fvarId.name)
    (value : decl.value = .erased) (law : BodyKeepsReady primitives parameters next) :
    BodyKeepsReady primitives parameters (.let decl next) :=
  .letKept fresh (fun _ _ _ evaluated => by
    rw [value] at evaluated
    cases evaluated
    rfl) law

/-- A `let` of an object field keeps worklists ready (`BodyKeepsReady`) when its continuation does
on the same parameters, none of them the bound local: a projection keeps the state
(`ObjectProjection.preservesState`, `BodyKeepsReady.letKept`). -/
theorem BodyKeepsReady.letObjectProjection {primitives : CertiLean.Runtime.Primitives}
    {parameters : List FVarId} {decl : LetDecl .impure} {next : Code .impure} {index : Nat}
    {objectId : FVarId} (fresh : ∀ parameter ∈ parameters, parameter.name ≠ decl.fvarId.name)
    (value : decl.value = .oproj index objectId) (law : BodyKeepsReady primitives parameters next) :
    BodyKeepsReady primitives parameters (.let decl next) :=
  .letKept fresh (fun _ _ _ evaluated => by
    rw [value] at evaluated
    cases evaluated with
    | objectProjection _ projection => exact projection.preservesState) law

/-- `ReadyBody primitives parameters code`: `code` returns, in the model of `primitives`, the
value of one of the locals `parameters`, through cases, `let` bindings whose value keeps the state
and binds none of `parameters`, join points whose bodies are in the class on their own parameters
(with distinct names), and jumps whose arguments are locals of `parameters`. -/
inductive ReadyBody (primitives : CertiLean.Runtime.Primitives) :
    List FVarId → Code .impure → Prop where
  /-- A return of one of the parameters. -/
  | returned {parameters : List FVarId} {localId : FVarId} (member : localId ∈ parameters) :
      ReadyBody primitives parameters (.return localId)
  /-- An unreachable body. -/
  | unreachable {parameters : List FVarId} (type : Expr) :
      ReadyBody primitives parameters (.unreach type)
  /-- A case whose every alternative is in the class on the same parameters. -/
  | cases {parameters : List FVarId} {split : Cases .impure}
      (alternatives : ∀ alternative ∈ split.alts.toList,
        ReadyBody primitives parameters alternative.getCode) :
      ReadyBody primitives parameters (.cases split)
  /-- A `let` whose value keeps the state and binds none of the parameters. -/
  | letKept {parameters : List FVarId} {decl : LetDecl .impure} {next : Code .impure}
      (fresh : ∀ parameter ∈ parameters, parameter.name ≠ decl.fvarId.name)
      (kept : ∀ state later value,
        EvalLet (CertiLean.Runtime.model primitives) state decl.type decl.value later value →
          later = state)
      (continuation : ReadyBody primitives parameters next) :
      ReadyBody primitives parameters (.let decl next)
  /-- A join point whose body is in the class on its own parameters, with distinct names. -/
  | joinPoint {parameters : List FVarId} {decl : FunDecl .impure} {next : Code .impure}
      (distinct : (decl.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
      (body : ReadyBody primitives (decl.params.toList.map Param.fvarId) decl.value)
      (continuation : ReadyBody primitives parameters next) :
      ReadyBody primitives parameters (.jp decl next)
  /-- A jump whose arguments are locals of the parameters. -/
  | jump {parameters : List FVarId} {joinId : FVarId} {args : Array (Arg .impure)}
      (argumentIds : List FVarId) (arguments : args.toList = argumentIds.map Arg.fvar)
      (owned : ∀ argumentId ∈ argumentIds, argumentId ∈ parameters) :
      ReadyBody primitives parameters (.jmp joinId args)

/-- `ReadyJoins primitives joins`: every join point of `joins` has parameters with distinct names
and a body in `ReadyBody` on them. -/
def ReadyJoins (primitives : CertiLean.Runtime.Primitives) (joins : JoinEnv) : Prop :=
  ∀ joinId decl, joins joinId = some decl →
    (decl.params.toList.map fun parameter => parameter.fvarId.name).Nodup ∧
      ReadyBody primitives (decl.params.toList.map Param.fvarId) decl.value

/-- No join point is bound in the empty environment (`ReadyJoins`). For every primitives. -/
theorem ReadyJoins.empty {primitives : CertiLean.Runtime.Primitives} :
    ReadyJoins primitives JoinEnv.empty := by
  intro _ _ found
  cases found

/-- Binding a join point whose body is in `ReadyBody` on its parameters keeps `ReadyJoins`. For
every primitives, environment and join point. -/
theorem ReadyJoins.insert {primitives : CertiLean.Runtime.Primitives} {joins : JoinEnv}
    {decl : FunDecl .impure} (ready : ReadyJoins primitives joins)
    (distinct : (decl.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    (body : ReadyBody primitives (decl.params.toList.map Param.fvarId) decl.value) :
    ReadyJoins primitives (joins.insert decl) := by
  intro joinId bound found
  unfold JoinEnv.insert at found
  split at found
  · obtain rfl := Option.some.inj found
    exact ⟨distinct, body⟩
  · exact ready joinId bound found

/-- **A returning run of a body of `ReadyBody`.** Under join points of `ReadyJoins`, every run of
a body of `ReadyBody primitives parameters` that returns a value returns the value of one of
`parameters` at the entry state, and keeps the heap and the allocation frontier. By induction over
the execution; for every primitives, environment, state and body. -/
theorem ReadyBody.returns {primitives : CertiLean.Runtime.Primitives} {joins : JoinEnv}
    {state : (CertiLean.Runtime.model primitives).State} {code : Code .impure}
    {result : ExecResult (CertiLean.Runtime.model primitives)}
    (execution : Exec (CertiLean.Runtime.model primitives) joins state code result) :
    ReadyJoins primitives joins → ∀ {parameters : List FVarId},
      ReadyBody primitives parameters code →
        ∀ {value : CertiLean.Runtime.Value} {finalState : CertiLean.Runtime.State},
          result = .returned value finalState →
            value ∈ parameters.filterMap (CertiLean.Runtime.State.read state) ∧
              finalState.heap = CertiLean.Runtime.State.heap state ∧
                finalState.next = CertiLean.Runtime.State.next state := by
  induction execution with
  | letStep evaluated _ continued =>
      intro joinsReady _ ready _ _ returned
      cases ready with
      | letKept fresh kept continuation =>
          have same := kept _ _ _ evaluated
          subst same
          obtain ⟨member, heap, next⟩ := continued joinsReady continuation returned
          exact ⟨(congrArg (fun values => _ ∈ values)
            (CertiLean.Runtime.State.filterMap_read_write fresh)).mp member, heap, next⟩
  | joinPoint _ continued =>
      intro joinsReady _ ready _ _ returned
      cases ready with
      | joinPoint distinct body continuation =>
          exact continued (joinsReady.insert distinct body) continuation returned
  | jump found evaluated bound _ continued =>
      intro joinsReady _ ready _ _ returned
      cases ready with
      | jump argumentIds arguments owned =>
          obtain ⟨distinct, body⟩ := joinsReady _ _ found
          rw [arguments] at evaluated
          have values := CertiLean.EvalArgs.filterMap_read evaluated
          obtain ⟨reads, heap, next, -⟩ :=
            CertiLean.Runtime.State.filterMap_read_of_bindParams distinct bound
          obtain ⟨member, heap', next'⟩ := continued joinsReady body returned
          rw [reads, values] at member
          obtain ⟨argumentId, passed, read⟩ := List.mem_filterMap.1 member
          exact ⟨List.mem_filterMap.2 ⟨argumentId, owned _ passed, read⟩, heap'.trans heap,
            next'.trans next⟩
  | cases _ _ selection _ continued =>
      intro joinsReady _ ready _ _ returned
      cases ready with
      | cases alternatives =>
          obtain ⟨alternative, member, rfl⟩ := CertiLean.selectAlt?_mem selection
          exact continued joinsReady (alternatives alternative member) returned
  | «return» read =>
      intro _ _ ready _ _ returned
      cases returned
      cases ready with
      | returned member => exact ⟨List.mem_filterMap.2 ⟨_, member, read⟩, rfl, rfl⟩
  | unreachable =>
      intro _ _ _ _ _ returned
      cases returned
  | objectSet => intro _ _ ready; cases ready
  | usizeSet => intro _ _ ready; cases ready
  | scalarSet => intro _ _ ready; cases ready
  | setTag => intro _ _ ready; cases ready
  | increment => intro _ _ ready; cases ready
  | decrement => intro _ _ ready; cases ready
  | delete => intro _ _ ready; cases ready

/-- **A body of `ReadyBody` keeps worklists ready** (`BodyKeepsReady`): its returning runs return
the value of a parameter and keep the heap and the frontier (`ReadyBody.returns` at the empty join
environment), and a worklist with fewer values is still ready (`ReleaseReady.sub`). For every
primitives, parameter list and body of the class. -/
theorem ReadyBody.keepsReady {primitives : CertiLean.Runtime.Primitives}
    {parameters : List FVarId} {code : Code .impure}
    (ready : ReadyBody primitives parameters code) :
    BodyKeepsReady primitives parameters code := by
  intro entryState bodyState result erased frame _ entryReady execution
  obtain ⟨member, heap, next⟩ := ReadyBody.returns execution ReadyJoins.empty ready rfl
  have fewer : CertiLean.Runtime.ArgumentsReady (result :: frame)
      (erased.elim entryState entryState.eraseObject) true :=
    ⟨entryReady.1.sub fun item =>
      ((List.singleton_sublist.2 member).append (List.Sublist.refl frame)).count_le item,
      entryReady.2⟩
  cases erased with
  | none => exact fewer.of_heap_eq heap next
  | some address =>
      exact fewer.of_heap_eq
        (by
          show bodyState.heap.erase address = entryState.heap.erase address
          rw [heap])
        next

/-- `keptLetValue value`: `value` is an erased value, a projection of an object, `usize` or scalar
field, or a sharedness test, whose evaluation keeps the state in the model of every primitives
(`keptLetValue_sound`). -/
def keptLetValue : LetValue .impure → Bool
  | .erased => true
  | .oproj .. => true
  | .uproj .. => true
  | .sproj .. => true
  | .isShared .. => true
  | _ => false

/-- A value that `keptLetValue` accepts keeps the state when it evaluates. For every primitives,
state and type. -/
theorem keptLetValue_sound {primitives : CertiLean.Runtime.Primitives} {value : LetValue .impure}
    (checked : keptLetValue value = true) :
    ∀ state later result,
      EvalLet (CertiLean.Runtime.model primitives) state type value later result →
        later = state := by
  intro _ _ _ evaluated
  cases value <;> simp only [keptLetValue, Bool.false_eq_true] at checked
  case erased =>
    cases evaluated
    rfl
  case oproj =>
    cases evaluated with
    | objectProjection _ projection => exact projection.preservesState
  case uproj =>
    cases evaluated with
    | usizeProjection _ projection => exact projection.preservesState
  case sproj =>
    cases evaluated with
    | scalarProjection _ projection => exact projection.preservesState
  case isShared =>
    cases evaluated with
    | isShared _ shared => exact shared.preservesState

/-- `fvarArguments arguments`: the locals of `arguments` when every argument is a local. -/
def fvarArguments : List (Arg .impure) → Option (List FVarId)
  | [] => some []
  | .fvar argumentId :: rest => (fvarArguments rest).map (argumentId :: ·)
  | _ :: _ => none

/-- The arguments are the locals that `fvarArguments` returns. For every argument list. -/
theorem fvarArguments_eq :
    ∀ {arguments : List (Arg .impure)} {argumentIds : List FVarId},
      fvarArguments arguments = some argumentIds → arguments = argumentIds.map Arg.fvar
  | [], _, found => by
      cases Option.some.inj found
      rfl
  | .fvar argumentId :: rest, argumentIds, found => by
      simp only [fvarArguments, Option.map_eq_some_iff] at found
      obtain ⟨restIds, restFound, rfl⟩ := found
      rw [fvarArguments_eq restFound, List.map_cons]
  | .erased :: _, _, found => by cases found
  | .type _ _ :: _, _, found => by cases found

/-- `readyBodyCheck fuel parameters code`: `code` is in `ReadyBody` on `parameters`, with
bindings whose values keep the state only (`keptLetValue`), within `fuel` nested
constructs. -/
def readyBodyCheck : Nat → List FVarId → Code .impure → Bool
  | 0, _, _ => false
  | _ + 1, parameters, .return localId =>
      parameters.any fun parameter => decide (parameter.name = localId.name)
  | _ + 1, _, .unreach _ => true
  | fuel + 1, parameters, .cases split =>
      split.alts.toList.all fun alternative => readyBodyCheck fuel parameters alternative.getCode
  | fuel + 1, parameters, .let decl next =>
      keptLetValue decl.value &&
        (parameters.all fun parameter => decide (parameter.name ≠ decl.fvarId.name)) &&
          readyBodyCheck fuel parameters next
  | fuel + 1, parameters, .jp decl next =>
      decide (decl.params.toList.map fun parameter => parameter.fvarId.name).Nodup &&
        readyBodyCheck fuel (decl.params.toList.map Param.fvarId) decl.value &&
          readyBodyCheck fuel parameters next
  | _ + 1, parameters, .jmp _ args =>
      match fvarArguments args.toList with
      | some argumentIds =>
          argumentIds.all fun argumentId =>
            parameters.any fun parameter => decide (parameter.name = argumentId.name)
      | none => false
  | _ + 1, _, _ => false

/-- A local of `parameters` with the name of `localId` is `localId`. -/
theorem parameter_mem_of_name {parameters : List FVarId} {localId : FVarId}
    (found : (parameters.any fun parameter => decide (parameter.name = localId.name)) = true) :
    localId ∈ parameters := by
  simp only [List.any_eq_true, decide_eq_true_eq] at found
  obtain ⟨parameter, member, same⟩ := found
  cases parameter
  cases localId
  simp only at same
  rw [← same]
  exact member

/-- **`readyBodyCheck` is sound**: every body it accepts is in `ReadyBody` on the parameters. By
induction over the fuel; for every primitives, fuel, parameter list and body. -/
theorem readyBodyCheck_sound {primitives : CertiLean.Runtime.Primitives} :
    ∀ {fuel : Nat} {parameters : List FVarId} {code : Code .impure},
      readyBodyCheck fuel parameters code = true → ReadyBody primitives parameters code := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ _ checked
      simp only [readyBodyCheck, Bool.false_eq_true] at checked
  | succ fuel continued =>
      intro parameters code checked
      cases code with
      | «let» decl next =>
          simp only [readyBodyCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
            at checked
          obtain ⟨⟨kept, fresh⟩, next⟩ := checked
          exact .letKept fresh (keptLetValue_sound kept) (continued next)
      | jp decl next =>
          simp only [readyBodyCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
          obtain ⟨⟨distinct, body⟩, next⟩ := checked
          exact .joinPoint distinct (continued body) (continued next)
      | jmp joinId args =>
          simp only [readyBodyCheck] at checked
          split at checked
          · rename_i argumentIds found
            rw [List.all_eq_true] at checked
            exact .jump argumentIds (fvarArguments_eq found) fun argumentId passed =>
              parameter_mem_of_name (checked argumentId passed)
          · cases checked
      | cases split =>
          simp only [readyBodyCheck, List.all_eq_true] at checked
          exact .cases fun alternative member => continued (checked alternative member)
      | «return» localId =>
          simp only [readyBodyCheck] at checked
          exact .returned (parameter_mem_of_name checked)
      | unreach type => exact .unreachable type
      | _ => simp only [readyBodyCheck, Bool.false_eq_true] at checked

/-- **Every body `readyBodyCheck` accepts keeps worklists ready** (`BodyKeepsReady`), by
`readyBodyCheck_sound` and `ReadyBody.keepsReady`. For every primitives, fuel, parameter list and
accepted body. -/
theorem readyBodyCheck_keepsReady {primitives : CertiLean.Runtime.Primitives} {fuel : Nat}
    {parameters : List FVarId} {code : Code .impure}
    (checked : readyBodyCheck fuel parameters code = true) :
    BodyKeepsReady primitives parameters code :=
  (readyBodyCheck_sound checked).keepsReady

/-- **The body runs of a closed model whose bodies `readyBodyCheck` accepts keep worklists ready.**
When the calls of `primitives` keep worklists ready (`base`) and `readyBodyCheck` accepts the body
of every declaration of `P` on its parameters (distinct names), the body runs of every declaration
of `P` in `primitives.closeCallsAt globals P` keep worklists ready with released closures
(`RunCallTarget.bodyRuns_keepsReadyClosed` with the laws from `readyBodyCheck_keepsReady`). For
every module, fuel, primitives and table of arities. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.RunCallTarget.bodyRuns_keepsReadyChecked
    {primitives : CertiLean.Runtime.Primitives}
    (base : CertiLean.CompCert.V318.Concrete.Runtime.CallsKeepReady primitives.call)
    {globals : GlobalInfo} {P : List (Decl .impure)} (fuel : Nat)
    (checked : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      readyBodyCheck fuel (declaration.params.toList.map Param.fvarId) body = true)
    (nodup : ∀ declaration ∈ P,
      (declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    {declaration : Decl .impure} (member : declaration ∈ P) {body : Code .impure}
    (value : declaration.value = .code body) :
    CertiLean.CompCert.V318.Concrete.Runtime.CallsKeepReady
      (CertiLean.CompCert.V318.Concrete.Runtime.RunCallTarget.bodyRuns
        (primitives.closeCallsAt globals P) declaration body) :=
  CertiLean.CompCert.V318.Concrete.Runtime.RunCallTarget.bodyRuns_keepsReadyClosed base
    (fun _ _ declaration member body value =>
      readyBodyCheck_keepsReady (checked declaration member body value))
    nodup member value

end CertiLean.EndToEnd
