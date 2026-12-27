/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Model
public import CertiLean.Runtime.Ownership.SelectAlt

import all Lean.Compiler.LCNF.Basic

/-!
# Guarded setters

A setter (`setTag`, `oset`, `uset`, `sset`) writes into the block of its object. An uncounted
object is a static of the module, which the generated C places in a `const` global, so a setter
on it has no target step. In the code that Lean emits a setter acts on an object that the body
allocated, or that the expansion of reset and reuse found exclusive:
`let c := isShared x; cases c | 0 => … goto j x c | 1 => … goto j ◾ c` with the join point
`jp j y d := …; cases d | 0 => setTag y …` (`RefCount.sharedFlag` is `1` at an uncounted
object). This module states that guard as a check over the code and proves the facts that it
carries over the source steps.

* `State.CountedAt state x`: if `x` reads an address, the object there is counted.
* `State.KeepsCounted state later`: `later` has the locals of `state`, and each uncounted object
  of `later` is at an address where `state` has an uncounted object. The source steps of
  allocations (`ConstructorAllocation.keepsCounted`), increments (`Increment.keepsCounted`) and
  setters (`SetTag.keepsCounted`, `ObjectSet.keepsCounted`, `USizeSet.keepsCounted`,
  `ScalarSet.keepsCounted`) have it, and so does every `let` evaluation when the steps of the
  primitives have it (`Primitives.KeepsCounted`, `EvalLet.keepsCounted`), and every `let` that is
  not a call or a closure application when the other steps have it
  (`Primitives.KeepsCountedSteps`, `Primitives.KeepsCountedAt`, `EvalLet.keepsCountedAt`).
* `SetGuard`: a fact at a point of a body, `counted x` (`State.CountedAt`) or `flag c x` (`c`
  reads a byte, and if the byte is `0` then `x` is counted); `SetGuard.All guards state`: every
  fact of `guards` holds.
* `JoinContract`: the facts that every jump to a join point must establish: for the pairs
  `(i, k)` of its parameters where its body sets or forwards the `i`-th to a setter and has a
  `cases` on the `k`-th, the
  fact `flag` of the `k`-th at the `i`-th, and the facts `outer` before the join point that do not
  name a parameter. A setter before any branch needs a counted argument directly,
  represented by the pair `(i, i)`.
* `setsGuarded calls contracts guards code`: every setter of `code` acts on a local of a
  `counted` fact; an `isShared` let adds its `flag`, a constructor `let` the `counted` fact of its
  fresh object; a `let` drops the facts that name its variable, and at `calls = false` a call or
  a closure application drops all facts; the arm of the constructor index `0` of
  a `cases` on `c` adds `counted x` for every `flag c x`; a join point body starts at the facts
  of its contract, and every jump establishes the contract of its target.
* `SetGuard.All.keep`, `SetGuard.All.afterLet`, `SetGuard.All.isShared` and
  `SetGuard.All.constructor`: the facts after a step that keeps counted objects counted, after a
  `let` in the form of the transports of the counted steps (an evaluation, then the write of its
  variable), after an `isShared` let and after a constructor `let`.
* `SetGuard.All.arm`, `SetGuard.All.select` and `setsGuardedAltList_mem`: the facts of an arm at a
  state where it is selected, those of the arm that a tag selects, and the check of every arm at
  them.
* `SetGuard.All.jump`: a jump that passes the check binds the parameters of its join point in a
  state where the facts of the contract hold.
* `GuardedAt calls joins state code`: `code` passes the check at facts that hold at `state`, with
  contracts whose join points `joins` binds (`JoinsReady`). Each source step from a `GuardedAt`
  point leads to a `GuardedAt` point (`GuardedAt.letStep`, `.joinPoint`, `.jump`, `.arm`, `.cases`,
  `.increment`, `.decrement`, `.delete`), and each setter step acts on a counted object
  (`GuardedAt.objectSet`, `.usizeSet`, `.scalarSet`, `.setTag`), so an induction over a run
  carries `GuardedAt` to every setter of the run.

All results hold for every code, state and primitives.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- `state.CountedAt x`: if `x` reads an address, the object at it, if any, is counted. -/
def State.CountedAt (state : State) (fvarId : FVarId) : Prop :=
  ∀ address, state.read fvarId = some (.heap address) →
    ∀ object, state.heap address = some object → object.header.references ≠ .uncounted

/-- `state.KeepsCounted later`: `later` has the locals of `state`, and every uncounted object of
`later` is at an address where `state` has an uncounted object. -/
def State.KeepsCounted (state later : State) : Prop :=
  later.locals = state.locals ∧
    ∀ address found, later.heap address = some found → found.header.references = .uncounted →
      ∃ previous, state.heap address = some previous ∧ previous.header.references = .uncounted

/-- A fact at a point of a counted body: `counted x`, the object of `x` is counted, or
`flag c x`, `c` reads a byte, and if that byte is `0` then the object of `x` is counted. -/
inductive SetGuard where
  | counted (object : FVarId)
  | flag (check object : FVarId)

/-- The fact `guard` at `state`. -/
def SetGuard.Holds (state : State) : SetGuard → Prop
  | .counted object => state.CountedAt object
  | .flag check object =>
      ∃ byte, state.read check = some (.scalar (.uint8 byte)) ∧
        (byte = 0 → state.CountedAt object)

/-- Every fact of `guards` holds at `state`. -/
def SetGuard.All (guards : List SetGuard) (state : State) : Prop :=
  ∀ guard ∈ guards, guard.Holds state

/-- The contract of the join point `name` with parameters `params`: for every pair `(i, k)` of
`pairs`, the fact `counted params[i]` if the indices coincide,
otherwise `flag params[k] params[i]`, and the facts `outer`. -/
structure JoinContract where
  name : FVarId
  params : List FVarId
  pairs : List (Nat × Nat)
  outer : List SetGuard

/-- The facts at the start of the body of a join point of contract `contract`. -/
def JoinContract.entry (contract : JoinContract) : List SetGuard :=
  contract.pairs.filterMap (fun pair =>
      match contract.params[pair.1]?, contract.params[pair.2]? with
      | some object, some check =>
          some (if pair.1 == pair.2 then .counted object else .flag check object)
      | _, _ => none) ++
    contract.outer

section ByteComparisons

attribute [local instance high] EmitC.Utf8.FVarId.bytesBEq

/-- Whether the fact `guard` names the variable `fvarId`. -/
def SetGuard.mentions (fvarId : FVarId) : SetGuard → Bool
  | .counted object => object == fvarId
  | .flag check object => check == fvarId || object == fvarId

/-- Whether the fact `guard` is `counted fvarId`. -/
def SetGuard.isCounted (fvarId : FVarId) : SetGuard → Bool
  | .counted object => object == fvarId
  | .flag _ _ => false

/-- Whether the fact `guard` is `flag check object`. -/
def SetGuard.isFlag (check object : FVarId) : SetGuard → Bool
  | .counted _ => false
  | .flag check' object' => check' == check && object' == object

/-- Whether the fact `guard` is a `flag` of the check `check`. -/
def SetGuard.isCheck (check : FVarId) : SetGuard → Bool
  | .counted _ => false
  | .flag check' _ => check' == check

/-- Whether two facts are the same fact. -/
def SetGuard.same : SetGuard → SetGuard → Bool
  | .counted object, guard => guard.isCounted object
  | .flag check object, guard => guard.isFlag check object

/-- The object of the fact `guard` when it is a `flag` of the check `check`. -/
def SetGuard.objectOf? (check : FVarId) : SetGuard → Option FVarId
  | .counted _ => none
  | .flag candidate object => if candidate == check then some object else none

/-- The facts of `guards` that do not name `fvarId`. -/
def SetGuard.afterLet (guards : List SetGuard) (fvarId : FVarId) : List SetGuard :=
  guards.filter (fun guard => !guard.mentions fvarId)

/-- The facts after `let check := isShared object`: the facts that do not name `check`, and the
`flag` of `check` at `object` when the two differ. -/
def SetGuard.afterIsShared (guards : List SetGuard) (check object : FVarId) : List SetGuard :=
  SetGuard.afterLet guards check ++ if object == check then [] else [.flag check object]

/-- The facts of the arm `alternative` of a `cases` on `discriminant`: for the arm of the
constructor index `0`, also the `counted` fact of the object of every `flag` of the
discriminant. -/
def SetGuard.arm (guards : List SetGuard) (discriminant : FVarId) :
    Alt .impure → List SetGuard
  | .ctorAlt info _ _ =>
      if info.cidx == 0 then
        guards ++ (guards.filterMap (SetGuard.objectOf? discriminant)).map .counted
      else guards
  | _ => guards

/-- Whether a jump with arguments `arguments` at the facts `guards` establishes the fact of the
pair `(i, k)` of a contract. For equal indices the argument must itself have a `counted` fact.
Otherwise the `k`-th argument is the check of a `flag`, and the `i`-th is
erased, of a `counted` fact or of a `flag` of that check. -/
def SetGuard.pairReady (guards : List SetGuard) (arguments : List (Arg .impure))
    (pair : Nat × Nat) : Bool :=
  if pair.1 == pair.2 then
    match arguments[pair.1]? with
    | some (.fvar object) => guards.any (·.isCounted object)
    | _ => false
  else match arguments[pair.2]? with
  | some (.fvar check) =>
      guards.any (·.isCheck check) &&
        match arguments[pair.1]? with
        | some .erased => true
        | some (.fvar object) =>
            guards.any (·.isCounted object) || guards.any (·.isFlag check object)
        | _ => false
  | _ => false

/-- A write to the incoming binding before any branch or rebinding. A join can merge
a reused object from the zero arm of an `isShared` test with a fresh allocation. The setter
then has no flag to test. Require the counted fact from every jump to that join.
A nested join may write a captured local before a branch in its own body. Its parameters
can shadow that local, so only propagate the obligation for genuine captures. -/
def SetGuard.writesBeforeBranch (id : FVarId) : Code .impure → Bool
  | .let d next => d.fvarId != id && writesBeforeBranch id next
  | .jp (.mk _ _ params _ body) next =>
      (!params.toList.any (·.fvarId == id) && writesBeforeBranch id body) || writesBeforeBranch id next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .del _ next _ =>
      writesBeforeBranch id next
  | .oset x _ _ next _ | .uset x _ _ next _ | .sset x _ _ _ _ next _ | .setTag x _ next _ =>
      x == id || writesBeforeBranch id next
  | _ => false
  termination_by structural code => code

mutual
/-- Actual arguments of jumps to `target` whose corresponding parameter is written
before branching. These locals also need a counted fact, possibly from an outer flag. -/
def SetGuard.writtenArgs (target : FVarId) (writes : List Bool) :
    Code .impure → List FVarId
  | .let _ k | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
      writtenArgs target writes k
  | .jp (.mk _ _ _ _ body) k => writtenArgs target writes body ++ writtenArgs target writes k
  | .jmp j args =>
      if j == target then
        (writes.zip args.toList).filterMap fun
          | (true, .fvar x) => some x
          | _ => none
      else []
  | .cases (.mk _ _ _ ⟨alts⟩) => writtenAlts target writes alts
  | _ => []
  termination_by structural code => code

/-- Arguments forwarded to written parameters in any arm of a branch. -/
def SetGuard.writtenAlts (target : FVarId) (writes : List Bool) :
    List (Alt .impure) → List FVarId
  | [] => []
  | .alt _ _ body _ :: rest | .ctorAlt _ body _ :: rest | .default body :: rest =>
      writtenArgs target writes body ++ writtenAlts target writes rest
  termination_by structural alts => alts
end

mutual
/-- `SetGuard.names setters code`: the objects of setters, including arguments forwarded
to written parameters of nested joins (`setters = true`), or the
discriminants of its `cases` (`setters = false`), in join point bodies too. -/
def SetGuard.names (setters : Bool) : Code .impure → List FVarId
  | .let _ next => SetGuard.names setters next
  | .fun _ _ _ => []
  | .jp declaration next =>
      let forwarded := if setters then
        let writes := declaration.params.toList.map fun p =>
          writesBeforeBranch p.fvarId declaration.value
        if writes.contains true then writtenArgs declaration.fvarId writes next else []
      else []
      SetGuard.namesFunDecl setters declaration ++ forwarded ++ SetGuard.names setters next
  | .jmp _ _ => []
  | .cases cases => SetGuard.namesCases setters cases
  | .return _ => []
  | .unreach _ => []
  | .oset object _ _ next _ =>
      (if setters then [object] else []) ++ SetGuard.names setters next
  | .uset object _ _ next _ =>
      (if setters then [object] else []) ++ SetGuard.names setters next
  | .sset object _ _ _ _ next _ =>
      (if setters then [object] else []) ++ SetGuard.names setters next
  | .setTag object _ next _ =>
      (if setters then [object] else []) ++ SetGuard.names setters next
  | .inc _ _ _ _ next _ => SetGuard.names setters next
  | .dec _ _ _ _ _ next _ => SetGuard.names setters next
  | .del _ next _ => SetGuard.names setters next
  termination_by structural code => code
/-- `SetGuard.names` of the body of a join point. -/
def SetGuard.namesFunDecl (setters : Bool) : FunDecl .impure → List FVarId
  | .mk _ _ _ _ body => SetGuard.names setters body
  termination_by structural declaration => declaration
/-- `SetGuard.names` of a `cases`, with its discriminant when `setters = false`. -/
def SetGuard.namesCases (setters : Bool) : Cases .impure → List FVarId
  | .mk _ _ discriminant alternatives =>
      (if setters then [] else [discriminant]) ++ SetGuard.namesAlts setters alternatives
  termination_by structural cases => cases
/-- `SetGuard.names` of every alternative in an array. -/
def SetGuard.namesAlts (setters : Bool) : Array (Alt .impure) → List FVarId
  | ⟨alternatives⟩ => SetGuard.namesAltList setters alternatives
  termination_by structural alternatives => alternatives
/-- `SetGuard.names` of every alternative in a list. -/
def SetGuard.namesAltList (setters : Bool) : List (Alt .impure) → List FVarId
  | [] => []
  | alternative :: alternatives =>
      SetGuard.namesAlt setters alternative ++ SetGuard.namesAltList setters alternatives
  termination_by structural alternatives => alternatives
/-- `SetGuard.names` of the code of an alternative. -/
def SetGuard.namesAlt (setters : Bool) : Alt .impure → List FVarId
  | .alt _ _ code _ => SetGuard.names setters code
  | .ctorAlt _ code _ => SetGuard.names setters code
  | .default code => SetGuard.names setters code
  termination_by structural alternative => alternative
end

/-- Whether `fvarId` occurs exactly once in `params`. -/
def SetGuard.once (params : List FVarId) (fvarId : FVarId) : Bool :=
  params.countP (· == fvarId) == 1

/-- The contract of the join point `declaration` defined at the facts `guards`: the pairs
`(i, k)` of distinct parameters, each occurring once, where the body sets or forwards the `i`-th
to a setter and has a `cases` on the `k`-th,
`(i, i)` for a unique parameter written before branching, and the facts of `guards` that name
no parameter. -/
def JoinContract.of (guards : List SetGuard) (declaration : FunDecl .impure) : JoinContract :=
  let params := declaration.params.toList.map (·.fvarId)
  let setters := SetGuard.names true declaration.value
  let checks := SetGuard.names false declaration.value
  { name := declaration.fvarId
    params
    pairs := (List.range params.length).flatMap fun object =>
      (List.range params.length).filterMap fun check =>
        match params[object]?, params[check]? with
        | some objectId, some checkId =>
            if setters.contains objectId && SetGuard.once params objectId &&
                SetGuard.once params checkId &&
                ((object == check && SetGuard.writesBeforeBranch objectId declaration.value) ||
                 (object != check && checks.contains checkId)) then
              some (object, check)
            else none
        | _, _ => none
    outer := guards.filter fun guard => !params.any guard.mentions }

/-- `SetGuard.isCall value`: `value` is a full application or a closure application, the `let`
values whose steps are calls of the primitives. -/
def SetGuard.isCall : LetValue .impure → Bool
  | .fap _ _ | .fvar _ _ => true
  | _ => false

/-- The facts after a `let` of `declaration` that is neither `isShared` nor a constructor: the
facts of `guards` that do not name its variable (`SetGuard.afterLet`), and none after a call or a
closure application at `calls = false`. -/
def SetGuard.afterValue (calls : Bool) (guards : List SetGuard) (declaration : LetDecl .impure) :
    List SetGuard :=
  if calls || !SetGuard.isCall declaration.value then SetGuard.afterLet guards declaration.fvarId
  else []

mutual
/-- `setsGuarded calls contracts guards code`: every setter of `code` acts on a local of a `counted`
fact of the facts at its point, which start as `guards`, where `contracts` are the contracts of
the join points in scope. A `let` drops the facts that name its variable; an `isShared` let adds
its `flag` (`SetGuard.afterIsShared`) and a constructor `let` the `counted` fact of its
variable; setters, count steps and deletions keep the facts; a join point name must be new, its
body passes at the facts of its contract (`JoinContract.of`), and every jump to it establishes
its contract (`SetGuard.pairReady`, and every fact of `outer`); a jump to a name with no contract
fails; an arm of a `cases` passes at its facts (`SetGuard.arm`). -/
def setsGuarded (calls : Bool) (contracts : List JoinContract) (guards : List SetGuard) :
    Code .impure → Bool
  | .let declaration next =>
      match declaration.value with
      | .isShared object =>
          setsGuarded calls contracts (SetGuard.afterIsShared guards declaration.fvarId object) next
      | .ctor _ _ =>
          setsGuarded calls contracts
            (SetGuard.afterLet guards declaration.fvarId ++ [.counted declaration.fvarId]) next
      | _ => setsGuarded calls contracts (SetGuard.afterValue calls guards declaration) next
  | .fun _ _ _ => true
  | .jp declaration next =>
      setsGuardedFunDecl calls contracts guards declaration &&
        setsGuarded calls (JoinContract.of guards declaration :: contracts) guards next
  | .jmp target arguments =>
      match contracts.find? (·.name == target) with
      | some contract =>
          contract.outer.all (fun guard => guards.any guard.same) &&
            contract.pairs.all (SetGuard.pairReady guards arguments.toList)
      | none => false
  | .cases cases => setsGuardedCases calls contracts guards cases
  | .return _ => true
  | .unreach _ => true
  | .oset object _ _ next _ =>
      guards.any (·.isCounted object) && setsGuarded calls contracts guards next
  | .uset object _ _ next _ =>
      guards.any (·.isCounted object) && setsGuarded calls contracts guards next
  | .sset object _ _ _ _ next _ =>
      guards.any (·.isCounted object) && setsGuarded calls contracts guards next
  | .setTag object _ next _ =>
      guards.any (·.isCounted object) && setsGuarded calls contracts guards next
  | .inc _ _ _ _ next _ => setsGuarded calls contracts guards next
  | .dec _ _ _ _ _ next _ => setsGuarded calls contracts guards next
  | .del _ next _ => setsGuarded calls contracts guards next
  termination_by structural code => code
/-- The body of a join point with a new name passes `setsGuarded` at the facts of its
contract. -/
def setsGuardedFunDecl (calls : Bool) (contracts : List JoinContract) (guards : List SetGuard) :
    FunDecl .impure → Bool
  | .mk fvarId binderName params type body =>
      !contracts.any (·.name == fvarId) &&
        setsGuarded calls contracts
          (JoinContract.of guards (.mk fvarId binderName params type body)).entry body
  termination_by structural declaration => declaration
/-- Every alternative of a `cases` passes at the facts of its arm. -/
def setsGuardedCases (calls : Bool) (contracts : List JoinContract) (guards : List SetGuard) :
    Cases .impure → Bool
  | .mk _ _ discriminant alternatives =>
      setsGuardedAlts calls contracts guards discriminant alternatives
  termination_by structural cases => cases
/-- `setsGuardedAlt` of every alternative in an array. -/
def setsGuardedAlts (calls : Bool) (contracts : List JoinContract) (guards : List SetGuard)
    (discriminant : FVarId) : Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => setsGuardedAltList calls contracts guards discriminant alternatives
  termination_by structural alternatives => alternatives
/-- `setsGuardedAlt` of every alternative in a list. -/
def setsGuardedAltList (calls : Bool) (contracts : List JoinContract) (guards : List SetGuard)
    (discriminant : FVarId) : List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      setsGuardedAlt calls contracts guards discriminant alternative &&
        setsGuardedAltList calls contracts guards discriminant alternatives
  termination_by structural alternatives => alternatives
/-- The code of an alternative passes `setsGuarded` at the facts of its arm
(`SetGuard.arm`). -/
def setsGuardedAlt (calls : Bool) (contracts : List JoinContract) (guards : List SetGuard)
    (discriminant : FVarId) : Alt .impure → Bool
  | .alt _ _ code _ => setsGuarded calls contracts guards code
  | .ctorAlt info code _ =>
      setsGuarded calls contracts
        (if info.cidx == 0 then
          guards ++ (guards.filterMap (SetGuard.objectOf? discriminant)).map .counted
        else guards) code
  | .default code => setsGuarded calls contracts guards code
  termination_by structural alternative => alternative
end

variable {calls : Bool}

/-- A local of a `counted` fact of `guards` reads a counted object. -/
theorem SetGuard.All.counted {guards : List SetGuard} {state : State} {object : FVarId}
    (all : SetGuard.All guards state) (member : guards.any (·.isCounted object) = true) :
    state.CountedAt object := by
  obtain ⟨guard, mem, counted⟩ := List.any_eq_true.mp member
  cases guard with
  | counted candidate =>
      have same : candidate = object := by simpa [SetGuard.isCounted] using counted
      subst same
      exact all _ mem
  | flag => simp [SetGuard.isCounted] at counted

/-- A `flag` of the check `check` found by `SetGuard.objectOf?` is a fact of `guards`. -/
theorem SetGuard.objectOf?_mem {guards : List SetGuard} {check object : FVarId}
    (found : object ∈ guards.filterMap (SetGuard.objectOf? check)) :
    SetGuard.flag check object ∈ guards := by
  obtain ⟨guard, member, some⟩ := List.mem_filterMap.mp found
  cases guard with
  | counted => simp [SetGuard.objectOf?] at some
  | flag candidate object' =>
      simp only [SetGuard.objectOf?] at some
      split at some
      · rename_i same
        have same : candidate = check := by simpa using same
        cases some
        subst same
        exact member
      · simp at some

/-- A name that `mentions` does not find is a different name. -/
private theorem name_ne_of_beq_false {first second : FVarId}
    (different : (first == second) = false) :
    first.name ≠ second.name := by
  intro same
  have : first = second := by cases first; cases second; simp_all
  simp [this] at different

/-- A counted local stays counted after a step that keeps counted objects counted. -/
theorem State.CountedAt.keep {state later : State} {fvarId : FVarId}
    (keeps : state.KeepsCounted later) (counted : state.CountedAt fvarId) :
    later.CountedAt fvarId := by
  intro address read found lookup uncounted
  obtain ⟨previous, previous_at, previous_uncounted⟩ := keeps.2 address found lookup uncounted
  have read' : state.read fvarId = some (.heap address) := by
    change state.locals fvarId = _
    rw [← keeps.1]
    exact read
  exact counted address read' previous previous_at previous_uncounted

/-- Every fact survives a step that keeps counted objects counted. -/
theorem SetGuard.All.keep {guards : List SetGuard} {state later : State}
    (keeps : state.KeepsCounted later) (all : SetGuard.All guards state) :
    SetGuard.All guards later := by
  intro guard member
  have holds := all guard member
  cases guard with
  | counted object => exact State.CountedAt.keep keeps holds
  | flag check object =>
      obtain ⟨byte, read, zero⟩ := holds
      refine ⟨byte, ?_, fun isZero => State.CountedAt.keep keeps (zero isZero)⟩
      change later.locals check = _
      rw [keeps.1]
      exact read

/-- A state keeps its counted objects counted. -/
theorem State.KeepsCounted.refl (state : State) : state.KeepsCounted state :=
  ⟨rfl, fun _ found lookup uncounted => ⟨found, lookup, uncounted⟩⟩

/-- A replacement of the object at an address with an object that is uncounted only if the old
one is keeps counted objects counted. -/
theorem State.KeepsCounted.replaceObject {state : State} {address : Address}
    {object replacement : HeapObject} (lookup : state.heap address = some object)
    (stays : replacement.header.references = .uncounted → object.header.references = .uncounted) :
    state.KeepsCounted (state.replaceObject address replacement) := by
  refine ⟨rfl, fun other found found_at uncounted => ?_⟩
  by_cases hit : other = address
  · subst hit
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at found_at
    subst found_at
    exact ⟨object, lookup, stays uncounted⟩
  · simp only [State.replaceObject, Heap.insert_other _ _ _ _ hit] at found_at
    exact ⟨found, found_at, uncounted⟩

/-- Two steps that keep counted objects counted keep them counted. -/
theorem State.KeepsCounted.trans {first second third : State} (kept : first.KeepsCounted second)
    (next : second.KeepsCounted third) : first.KeepsCounted third :=
  ⟨next.1.trans kept.1, fun address found lookup uncounted =>
    have ⟨middle, middleLookup, middleUncounted⟩ := next.2 address found lookup uncounted
    kept.2 address middle middleLookup middleUncounted⟩

/-- An allocation of a counted object keeps counted objects counted: the only object it adds,
at the frontier, is counted. -/
theorem State.KeepsCounted.allocate (state : State) {object : HeapObject}
    (counted : object.header.references ≠ .uncounted) :
    state.KeepsCounted (state.allocate object).1 := by
  refine ⟨rfl, fun address found found_at uncounted => ?_⟩
  change (Heap.insert _ _ _) _ = _ at found_at
  by_cases hit : address = state.next
  · subst hit
    rw [Heap.insert_self] at found_at
    cases found_at
    exact absurd uncounted counted
  · rw [Heap.insert_other _ _ _ _ hit] at found_at
    exact ⟨found, found_at, uncounted⟩

/-- A constructor allocation keeps counted objects counted: it leaves the state, or adds a
counted object at a new address. -/
theorem ConstructorAllocation.keepsCounted {info : CtorInfo} {fields : List Value}
    {state later : State} {result : Value}
    (allocation : ConstructorAllocation info fields state later result) :
    state.KeepsCounted later := by
  unfold ConstructorAllocation at allocation
  split at allocation
  · rw [allocation.1]
    exact State.KeepsCounted.refl state
  · have equal : (state.allocateConstructor info fields).1 = later := congrArg Prod.fst allocation
    rw [← equal]
    exact State.KeepsCounted.allocate state (by simp [HeapObject.initialConstructor])

/-- `setTag` keeps counted objects counted. -/
theorem SetTag.keepsCounted {state next : State} {object : Value} {tag : Nat}
    (step : SetTag object tag state next) : state.KeepsCounted next := by
  cases step with
  | constructor lookup _ => exact State.KeepsCounted.replaceObject lookup id

/-- `oset` keeps counted objects counted. -/
theorem ObjectSet.keepsCounted {state next : State} {object value : Value} {index : Nat}
    (step : ObjectSet object index value state next) : state.KeepsCounted next := by
  cases step with
  | constructor lookup _ _ _ =>
      exact State.KeepsCounted.replaceObject lookup
        (fun uncounted => by rw [← uncounted]; unfold HeapObject.withObjectField; split <;> rfl)

/-- `uset` keeps counted objects counted. -/
theorem USizeSet.keepsCounted {state next : State} {object value : Value} {index : Nat}
    (step : USizeSet object index value state next) : state.KeepsCounted next := by
  cases step with
  | constructor lookup _ _ _ =>
      exact State.KeepsCounted.replaceObject lookup
        (fun uncounted => by rw [← uncounted]; unfold HeapObject.withUSizeField; split <;> rfl)

/-- `sset` keeps counted objects counted. -/
theorem ScalarSet.keepsCounted {byteOrder : ByteOrder} {state next : State}
    {object value : Value} {wordIndex offset : Nat} {type : Expr}
    (step : ScalarSet byteOrder object wordIndex offset value type state next) :
    state.KeepsCounted next := by
  cases step with
  | constructor lookup _ _ _ _ _ =>
      exact State.KeepsCounted.replaceObject lookup
        (fun uncounted => by rw [← uncounted]; unfold HeapObject.withScalarBytes; split <;> rfl)

/-- An increment keeps counted objects counted: the increment of a count is uncounted only at an
uncounted count. -/
theorem Increment.keepsCounted {state next : State} {value : Value} {count : Nat}
    {check persistent : Bool} (step : Increment value count check persistent state next) :
    state.KeepsCounted next := by
  cases step with
  | persistent | taggedChecked => exact State.KeepsCounted.refl _
  | heap lookup =>
      refine State.KeepsCounted.replaceObject lookup (fun uncounted => ?_)
      change RefCount.increment _ count = .uncounted at uncounted
      revert uncounted
      unfold RefCount.increment
      split
      · intro _
        assumption
      all_goals
        intro uncounted
        first
          | (split at uncounted <;> cases uncounted)
          | cases uncounted

/-- `primitives.KeepsCountedSteps`: every step of the primitives `primitives` other than a call
and a closure application keeps the locals and leaves no uncounted object where its first state
has none (`State.KeepsCounted`). -/
structure Primitives.KeepsCountedSteps (primitives : Primitives) : Prop where
  /-- Literals keep counted objects counted. -/
  literal : ∀ {literal state later value}, primitives.literal literal state later value →
    state.KeepsCounted later
  /-- Partial applications keep counted objects counted. -/
  partialApply : ∀ {name arguments state later result},
    primitives.partialApply name arguments state later result → state.KeepsCounted later
  /-- Resets keep counted objects counted. -/
  reset : ∀ {fields object state later result},
    primitives.reset fields object state later result → state.KeepsCounted later
  /-- Reuses keep counted objects counted. -/
  reuse : ∀ {object info updateHeader arguments state later result},
    primitives.reuse object info updateHeader arguments state later result →
      state.KeepsCounted later
  /-- Boxing keeps counted objects counted. -/
  box : ∀ {type value state later result}, primitives.box type value state later result →
    state.KeepsCounted later
  /-- Unboxing keeps counted objects counted. -/
  unbox : ∀ {type value state later result}, primitives.unbox type value state later result →
    state.KeepsCounted later
  /-- Decrements keep counted objects counted. -/
  decrement : ∀ {value count check persistent objects state later},
    primitives.decrement value count check persistent objects state later →
      state.KeepsCounted later
  /-- Deletions keep counted objects counted. -/
  delete : ∀ {value state later}, primitives.delete value state later → state.KeepsCounted later

/-- `primitives.KeepsCounted`: every step of the primitives `primitives`, calls and closure
applications too, keeps the locals and leaves no uncounted object where its first state has none
(`State.KeepsCounted`). -/
structure Primitives.KeepsCounted (primitives : Primitives) : Prop
    extends Primitives.KeepsCountedSteps primitives where
  /-- Calls keep counted objects counted. -/
  call : ∀ {name arguments state later result},
    primitives.call name arguments state later result → state.KeepsCounted later
  /-- Closure applications keep counted objects counted. -/
  applyClosure : ∀ {closure arguments state later result},
    primitives.applyClosure closure arguments state later result → state.KeepsCounted later

/-- `primitives.KeepsCountedAt calls`: the steps of `primitives` keep counted objects counted,
calls and closure applications too at `calls = true` (`Primitives.KeepsCounted`), the other
steps at `calls = false` (`Primitives.KeepsCountedSteps`). -/
def Primitives.KeepsCountedAt (primitives : Primitives) : Bool → Prop
  | true => primitives.KeepsCounted
  | false => primitives.KeepsCountedSteps

/-- The steps other than calls and closure applications keep counted objects counted at every
`calls`. -/
theorem Primitives.KeepsCountedAt.steps {primitives : Primitives} :
    ∀ {calls : Bool}, primitives.KeepsCountedAt calls → primitives.KeepsCountedSteps
  | true, keeps => keeps.toKeepsCountedSteps
  | false, steps => steps

/-- The steps other than calls and closure applications keep counted objects counted at every
calls `call` and closure applications `applyClosure` put in place of those of `primitives`. -/
theorem Primitives.KeepsCountedSteps.withCalls {primitives : Primitives}
    (keeps : primitives.KeepsCountedSteps) (call : Name → List Value → State → State → Value → Prop)
    (applyClosure : Value → List Value → State → State → Value → Prop) :
    ({ primitives with call, applyClosure } : Primitives).KeepsCountedSteps :=
  { literal := keeps.literal, partialApply := keeps.partialApply, reset := keeps.reset,
    reuse := keeps.reuse, box := keeps.box, unbox := keeps.unbox, decrement := keeps.decrement,
    delete := keeps.delete }

/-- Every `let` evaluation of the runtime model of primitives that keep counted objects counted
(`Primitives.KeepsCountedAt calls`) keeps them counted, a call or a closure application only at
`calls = true`: projections and `isShared` keep the state, a constructor allocation writes a
counted object or nothing (`ConstructorAllocation.keepsCounted`), and the other values are steps
of the primitives. -/
theorem EvalLet.keepsCountedAt {primitives : Primitives} {calls : Bool}
    (keeps : primitives.KeepsCountedAt calls)
    {state evaluated : (model primitives).State} {type : Expr} {value : LetValue .impure}
    {result : (model primitives).Value} (allowed : calls = true ∨ SetGuard.isCall value = false)
    (evaluation : EvalLet (model primitives) state type value evaluated result) :
    State.KeepsCounted state evaluated := by
  have steps := keeps.steps
  cases evaluation with
  | literal step => exact steps.literal step
  | erased => exact State.KeepsCounted.refl _
  | closureApply _ _ step =>
      cases calls with
      | true => exact (show primitives.KeepsCounted from keeps).applyClosure step
      | false => simp [SetGuard.isCall] at allowed
  | constructor _ allocation => exact ConstructorAllocation.keepsCounted allocation
  | objectProjection _ projection =>
      rw [ObjectProjection.preservesState projection]
      exact State.KeepsCounted.refl _
  | usizeProjection _ projection =>
      rw [USizeProjection.preservesState projection]
      exact State.KeepsCounted.refl _
  | scalarProjection _ projection =>
      rw [ScalarProjection.preservesState projection]
      exact State.KeepsCounted.refl _
  | fullApply _ step =>
      cases calls with
      | true => exact (show primitives.KeepsCounted from keeps).call step
      | false => simp [SetGuard.isCall] at allowed
  | partialApply _ step => exact steps.partialApply step
  | reset _ step => exact steps.reset step
  | reuse _ _ step => exact steps.reuse step
  | box _ step => exact steps.box step
  | unbox _ step => exact steps.unbox step
  | isShared _ shared =>
      rw [IsShared.preservesState shared]
      exact State.KeepsCounted.refl _

/-- Every `let` evaluation of the runtime model of primitives whose steps keep counted objects
counted keeps them counted. -/
theorem EvalLet.keepsCounted {primitives : Primitives} (keeps : primitives.KeepsCounted)
    {state evaluated : (model primitives).State} {type : Expr} {value : LetValue .impure}
    {result : (model primitives).Value}
    (evaluation : EvalLet (model primitives) state type value evaluated result) :
    State.KeepsCounted state evaluated :=
  EvalLet.keepsCountedAt (calls := true) keeps (.inl rfl) evaluation

/-- A fact that does not name `fvarId` survives the write of `fvarId`. -/
theorem SetGuard.Holds.write {guard : SetGuard} {state : State} {fvarId : FVarId} {value : Value}
    (fresh : guard.mentions fvarId = false) (holds : guard.Holds state) :
    guard.Holds (state.write fvarId value) := by
  cases guard with
  | counted object =>
      have different := name_ne_of_beq_false (by simpa [SetGuard.mentions] using fresh)
      intro address read
      rw [State.read_write_of_name_ne _ _ _ _ different] at read
      exact holds address read
  | flag check object =>
      have both : (check == fvarId) = false ∧ (object == fvarId) = false := by
        simpa [SetGuard.mentions] using fresh
      obtain ⟨byte, read, zero⟩ := holds
      refine ⟨byte, ?_, fun isZero address readObject => ?_⟩
      · rw [State.read_write_of_name_ne _ _ _ _ (name_ne_of_beq_false both.1)]
        exact read
      · rw [State.read_write_of_name_ne _ _ _ _ (name_ne_of_beq_false both.2)] at readObject
        exact zero isZero address readObject

/-- The facts after a `let` whose evaluation keeps counted objects counted, in the form of the
transports of the counted steps: the facts that do not name its variable hold after the write of
the variable. -/
theorem SetGuard.All.afterLet {guards : List SetGuard} {state evaluated : State}
    {fvarId : FVarId} {value : Value} (all : SetGuard.All guards state)
    (keeps : state.KeepsCounted evaluated) :
    SetGuard.All (SetGuard.afterLet guards fvarId) (evaluated.write fvarId value) := by
  intro guard member
  simp only [SetGuard.afterLet, List.mem_filter] at member
  exact SetGuard.Holds.write (by simpa using member.2) (all.keep keeps guard member.1)

/-- A shared flag `0` is the flag of a counted object. -/
private theorem references_ne_uncounted_of_sharedFlag {references : RefCount}
    (flag : references.sharedFlag = 0) : references ≠ .uncounted := by
  rintro rfl
  simp [RefCount.sharedFlag, RefCount.isExclusive] at flag

/-- The facts after `let check := isShared object`, in the form of the transports of the counted
steps: an evaluation of the `let` at facts `guards`, then the write of `check`, gives the facts
`SetGuard.afterIsShared guards check object`. -/
theorem SetGuard.All.isShared {primitives : Primitives} {guards : List SetGuard}
    {state evaluated : State} {resultType : Expr} {check object : FVarId} {value : Value}
    (all : SetGuard.All guards state)
    (evaluation : EvalLet (model primitives) state resultType (.isShared object) evaluated value) :
    SetGuard.All (SetGuard.afterIsShared guards check object)
      ((model primitives).write evaluated check value) := by
  obtain ⟨read, readObject, shared⟩ :=
    (EvalLet.isShared_iff (model primitives) state evaluated resultType object value).mp evaluation
  cases shared with
  | heap lookup =>
  rename_i heapObject _
  intro guard member
  simp only [SetGuard.afterIsShared, List.mem_append] at member
  rcases member with kept | added
  · exact all.afterLet (State.KeepsCounted.refl state) guard kept
  · split at added
    · simp at added
    · rename_i different
      simp only [List.mem_singleton] at added
      subst added
      refine ⟨heapObject.header.references.sharedFlag, ?_,
        fun zero address' readObject' found' lookup' => ?_⟩
      · change (state.write check _).read check = _
        simp [State.read_write]
      · change (state.write check _).read object = _ at readObject'
        change state.read object = _ at readObject
        rw [State.read_write_of_name_ne _ _ _ _ (name_ne_of_beq_false (by simpa using different)),
          readObject] at readObject'
        cases readObject'
        change state.heap _ = _ at lookup'
        rw [lookup] at lookup'
        cases lookup'
        exact references_ne_uncounted_of_sharedFlag zero

/-- The facts after `let x := ctor ...`, in the form of the transports of the counted steps: the
facts that do not name `x` and the fact `counted x` (the variable reads a boxed scalar or a fresh
object of count `1`). -/
theorem SetGuard.All.constructor {primitives : Primitives} {guards : List SetGuard}
    {state evaluated : State} {resultType : Expr} {info : CtorInfo}
    {arguments : Array (Arg .impure)} {fvarId : FVarId} {value : Value}
    (all : SetGuard.All guards state)
    (evaluation :
      EvalLet (model primitives) state resultType (.ctor info arguments) evaluated value) :
    SetGuard.All (SetGuard.afterLet guards fvarId ++ [.counted fvarId])
      ((model primitives).write evaluated fvarId value) := by
  obtain ⟨_, _, allocation⟩ :=
    (EvalLet.constructor_iff (model primitives) state evaluated resultType info arguments
      value).mp evaluation
  intro guard member
  rcases List.mem_append.mp member with kept | added
  · exact all.afterLet (ConstructorAllocation.keepsCounted allocation) guard kept
  simp only [List.mem_singleton] at added
  subst added
  intro address read object lookup
  change (evaluated.write fvarId value).read fvarId = _ at read
  simp only [State.read_write, ite_true, Option.some.injEq] at read
  subst read
  change ConstructorAllocation info _ state evaluated (.heap address) at allocation
  unfold ConstructorAllocation at allocation
  split at allocation
  · exact absurd allocation.2 (by simp)
  · simp only [State.allocateConstructor, State.allocate, Prod.mk.injEq] at allocation
    obtain ⟨rfl, same⟩ := allocation
    cases same
    change (Heap.insert _ _ _) _ = _ at lookup
    rw [Heap.insert_self] at lookup
    cases lookup
    simp [HeapObject.initialConstructor]

/-- The facts of one arm hold at a state where the arm is selected, that is where the discriminant
of a constructor arm reads a value with the arm's constructor index (`selected`): at the index `0`
the byte of every `flag` of the discriminant is `0`, so its object is counted. -/
theorem SetGuard.All.arm {guards : List SetGuard} {state : State} {discriminant : FVarId}
    {alternative : Alt .impure}
    (all : SetGuard.All guards state)
    (selected :
      ∀ info code, alternative = .ctorAlt info code →
        ∃ value, state.read discriminant = some value ∧
          Value.caseTag? value state = some info.cidx) :
    SetGuard.All (SetGuard.arm guards discriminant alternative) state := by
  cases alternative with
  | alt _ _ _ impossible => nomatch impossible
  | default _ => exact all
  | ctorAlt info code _ =>
      simp only [SetGuard.arm]
      split
      · rename_i zero
        obtain ⟨value, read, tagged⟩ := selected info code rfl
        rw [show info.cidx = 0 by simpa using zero] at tagged
        intro guard member'
        rcases List.mem_append.mp member' with kept | added
        · exact all guard kept
        · obtain ⟨object, found, rfl⟩ := List.mem_map.mp added
          obtain ⟨byte, readCheck, counted⟩ := all _ (SetGuard.objectOf?_mem found)
          rw [read] at readCheck
          cases readCheck
          apply counted
          simp only [Value.caseTag?, Scalar.caseTag?, Option.some.injEq] at tagged
          exact UInt8.toNat_inj.mp (by rw [tagged]; rfl)
      · exact all

/-- The facts of the arm that the tag of the discriminant selects hold (`SetGuard.All.arm`). -/
theorem SetGuard.All.select {guards : List SetGuard} {state : State} {discriminant : FVarId}
    {alternatives : List (Alt .impure)} {value : Value} {tag : Nat} {code : Code .impure}
    (all : SetGuard.All guards state)
    (read : state.read discriminant = some value)
    (tagged : Value.caseTag? value state = some tag)
    (selection : selectAlt? tag alternatives = some code) :
    ∃ alternative ∈ alternatives, alternative.getCode = code ∧
      SetGuard.All (SetGuard.arm guards discriminant alternative) state := by
  obtain ⟨alternative, member, same, index⟩ :=
    Source.Ownership.Invariant.selectAlt?_alt selection
  refine ⟨alternative, member, same, all.arm fun info code found => ⟨value, read, ?_⟩⟩
  rw [index info code found]
  exact tagged

/-- The code of every alternative of a checked list passes `setsGuarded` at the facts of its
arm. -/
theorem setsGuardedAltList_mem {contracts : List JoinContract} {guards : List SetGuard}
    {discriminant : FVarId} :
    ∀ {alternatives : List (Alt .impure)} {alternative : Alt .impure},
      setsGuardedAltList calls contracts guards discriminant alternatives = true →
        alternative ∈ alternatives →
          setsGuarded calls contracts (SetGuard.arm guards discriminant alternative)
            alternative.getCode = true
  | [], _, _, member => nomatch member
  | head :: tail, alternative, checked, member => by
      simp only [setsGuardedAltList, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with same | later
      · subst same
        cases alternative with
        | alt _ _ _ impossible => nomatch impossible
        | ctorAlt _ _ _ => exact checked.1
        | default _ => exact checked.1
      · exact setsGuardedAltList_mem checked.2 later

/-- The binding of parameters writes only locals. -/
private theorem bindParams_heap_eq {primitives : Primitives} :
    ∀ {params : List (Param .impure)} {values : List Value} {start later : State},
      bindParams (model primitives) params values start = some later → later.heap = start.heap
  | [], [], _, _, bound => by
      simp only [bindParams] at bound
      cases bound
      rfl
  | [], _ :: _, _, _, bound => by simp [bindParams] at bound
  | _ :: _, [], _, _, bound => by simp [bindParams] at bound
  | _ :: _, _ :: _, _, _, bound => by
      simp only [bindParams] at bound
      have kept := bindParams_heap_eq bound
      exact kept

/-- The binding of parameters keeps the value of a local that no parameter names. -/
private theorem bindParams_read_of_fresh {primitives : Primitives} {fvarId : FVarId} :
    ∀ {params : List (Param .impure)} {values : List Value} {start later : State},
      bindParams (model primitives) params values start = some later →
        (∀ param ∈ params, (param.fvarId == fvarId) = false) →
          later.read fvarId = start.read fvarId
  | [], [], _, _, bound, _ => by
      simp only [bindParams] at bound
      cases bound
      rfl
  | [], _ :: _, _, _, bound, _ => by simp [bindParams] at bound
  | _ :: _, [], _, _, bound, _ => by simp [bindParams] at bound
  | param :: _, _ :: _, _, _, bound, fresh => by
      simp only [bindParams] at bound
      rw [bindParams_read_of_fresh bound
        (fun other member => fresh other (List.mem_cons_of_mem _ member))]
      exact State.read_write_of_name_ne _ _ _ _
        (name_ne_of_beq_false (fresh param (by simp))).symm

/-- After the binding of the parameters to the values of the arguments of a jump, a parameter
that occurs once reads the value of its argument. -/
private theorem bindParams_read_once {primitives : Primitives} {site : State} :
    ∀ {arguments : List (Arg .impure)} {values : List Value},
      EvalArgs (model primitives) site arguments values →
      ∀ {params : List (Param .impure)} {start later : State} {index : Nat}
        {param : Param .impure} {argument : Arg .impure},
        bindParams (model primitives) params values start = some later →
        params[index]? = some param → arguments[index]? = some argument →
        SetGuard.once (params.map (·.fvarId)) param.fvarId = true →
        ∃ value, later.read param.fvarId = some value ∧
          EvalArg (model primitives) site argument value
  | _, _, .nil, _, _, _, _, _, _, _, _, found, _ => by simp at found
  | _, _, .cons _ _, [], _, _, _, _, _, bound, _, _, _ => by simp [bindParams] at bound
  | _, _, .cons first _, head :: tail, start, later, 0, param, argument, bound, foundParam,
      foundArgument, once => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at foundParam foundArgument
      subst foundParam foundArgument
      simp only [bindParams] at bound
      refine ⟨_, ?_, first⟩
      have none : (tail.map (·.fvarId)).countP (· == head.fvarId) = 0 := by
        simp only [SetGuard.once, List.map_cons, List.countP_cons, beq_self_eq_true,
          ↓reduceIte, beq_iff_eq] at once
        omega
      rw [bindParams_read_of_fresh bound (fun other member => Bool.eq_false_iff.mpr
        (List.countP_eq_zero.mp none _ (List.mem_map_of_mem member)))]
      exact (State.read_write _ _ _ _).trans (by simp)
  | _, _, .cons _ rest, head :: tail, start, later, index + 1, param, argument, bound,
      foundParam, foundArgument, once => by
      simp only [List.getElem?_cons_succ] at foundParam foundArgument
      simp only [bindParams] at bound
      have positive : 0 < (tail.map (·.fvarId)).countP (· == param.fvarId) :=
        List.countP_pos_iff.mpr
          ⟨_, List.mem_map_of_mem (List.mem_of_getElem? foundParam), beq_self_eq_true _⟩
      have different : (head.fvarId == param.fvarId) = false := by
        apply Bool.eq_false_iff.mpr
        intro same
        simp only [SetGuard.once, List.map_cons, List.countP_cons, same, ↓reduceIte,
          beq_iff_eq] at once
        omega
      have onceTail : SetGuard.once (tail.map (·.fvarId)) param.fvarId = true := by
        simpa only [SetGuard.once, List.map_cons, List.countP_cons, different,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using once
      exact bindParams_read_once rest bound foundParam foundArgument onceTail

/-- A fact that names no parameter survives the binding of the parameters. -/
private theorem holds_bindParams {primitives : Primitives} {guard : SetGuard} :
    ∀ {params : List (Param .impure)} {values : List Value} {start later : State},
      bindParams (model primitives) params values start = some later →
        (∀ param ∈ params, guard.mentions param.fvarId = false) → guard.Holds start →
          guard.Holds later
  | [], [], _, _, bound, _, holds => by
      simp only [bindParams] at bound
      cases bound
      exact holds
  | [], _ :: _, _, _, bound, _, _ => by simp [bindParams] at bound
  | _ :: _, [], _, _, bound, _, _ => by simp [bindParams] at bound
  | param :: _, _ :: _, _, _, bound, fresh, holds => by
      simp only [bindParams] at bound
      exact holds_bindParams bound (fun other member => fresh other (List.mem_cons_of_mem _ member))
        (SetGuard.Holds.write (fresh param (by simp)) holds)

/-- A fact that `SetGuard.same` finds is the same fact. -/
private theorem SetGuard.eq_of_same {guard other : SetGuard} (same : guard.same other = true) :
    other = guard := by
  cases guard <;> cases other <;> simp_all [SetGuard.same, SetGuard.isCounted, SetGuard.isFlag]

/-- A local that reads the value of a counted local over the same heap is counted. -/
private theorem State.CountedAt.transfer {state later : State} {source target : FVarId}
    (counted : state.CountedAt source) (read : later.read target = state.read source)
    (heap : later.heap = state.heap) : later.CountedAt target := by
  intro address readTarget found lookup
  rw [read] at readTarget
  rw [heap] at lookup
  exact counted address readTarget found lookup

/-- **The facts at the start of a join point body.** A jump that passes the check of
`setsGuarded` for the contract `JoinContract.of outer declaration` (every fact of `outer` that
names no parameter is a fact at the jump, and `SetGuard.pairReady` for every pair), at a state
where the facts of the jump hold, binds the parameters of `declaration` to the values of its
arguments in a state where the facts of the contract hold: a fact that names no parameter
survives the binding, an unconditional counted fact transfers along the argument read,
and the check and object parameters of a pair occur once, so they read the
values of their arguments, a byte and an erased value, a counted object or the object of a
`flag` of the same byte. -/
theorem SetGuard.All.jump {primitives : Primitives} {guards outer : List SetGuard}
    {declaration : FunDecl .impure} {arguments : List (Arg .impure)} {values : List Value}
    {state later : State} (all : SetGuard.All guards state)
    (outerReady :
      (JoinContract.of outer declaration).outer.all (fun guard => guards.any guard.same) = true)
    (pairsReady :
      (JoinContract.of outer declaration).pairs.all (SetGuard.pairReady guards arguments) = true)
    (evaluated : EvalArgs (model primitives) state arguments values)
    (bound : bindParams (model primitives) declaration.params.toList values state = some later) :
    SetGuard.All (JoinContract.of outer declaration).entry later := by
  intro guard member
  simp only [JoinContract.entry, List.mem_append] at member
  rcases member with paired | kept
  · obtain ⟨pair, pairMember, made⟩ := List.mem_filterMap.mp paired
    have ready := List.all_eq_true.mp pairsReady pair pairMember
    simp only [JoinContract.of, List.mem_flatMap, List.mem_filterMap, List.mem_range]
      at pairMember
    obtain ⟨objectIndex, -, checkIndex, -, chosen⟩ := pairMember
    split at chosen
    · rename_i objectId checkId foundObject foundCheck
      split at chosen
      · rename_i conditions
        cases chosen
        simp only [Bool.and_eq_true] at conditions
        obtain ⟨⟨⟨-, onceObject⟩, onceCheck⟩, -⟩ := conditions
        simp only [JoinContract.of, foundObject, foundCheck, Option.some.injEq] at made
        simp only [List.getElem?_map, Option.map_eq_some_iff] at foundObject foundCheck
        obtain ⟨objectParam, foundObjectParam, rfl⟩ := foundObject
        obtain ⟨checkParam, foundCheckParam, rfl⟩ := foundCheck
        -- Read the argument in the caller, before binding any parameters. Even if
        -- arguments alias or a parameter shadows a caller local, the heap is unchanged.
        by_cases sameIndex : objectIndex == checkIndex
        · simp only [SetGuard.pairReady, sameIndex, ↓reduceIte] at ready made
          subst made
          split at ready
          · rename_i object foundArgument
            obtain ⟨_, readObject, argument⟩ :=
              bindParams_read_once evaluated bound foundObjectParam foundArgument onceObject
            exact (all.counted ready).transfer
              (readObject.trans (EvalArg.fvar_read argument).symm) (bindParams_heap_eq bound)
          · cases ready
        simp only [SetGuard.pairReady, ite_eq_right sameIndex] at ready made
        subst made
        split at ready
        · rename_i check foundCheckArgument
          simp only [Bool.and_eq_true] at ready
          obtain ⟨isCheck, objectReady⟩ := ready
          obtain ⟨checkValue, readCheck, checkArgument⟩ :=
            bindParams_read_once evaluated bound foundCheckParam foundCheckArgument onceCheck
          have siteCheck := EvalArg.fvar_read checkArgument
          obtain ⟨checkGuard, checkMember, checkFound⟩ := List.any_eq_true.mp isCheck
          cases checkGuard with
          | counted => simp [SetGuard.isCheck] at checkFound
          | flag check' object' =>
          have same : check' = check := by simpa [SetGuard.isCheck] using checkFound
          subst same
          obtain ⟨byte, readByte, _⟩ := all _ checkMember
          have valueByte : checkValue = .scalar (.uint8 byte) := by
            change state.read check' = some checkValue at siteCheck
            rw [siteCheck] at readByte
            exact Option.some.inj readByte
          subst valueByte
          refine ⟨byte, readCheck, fun zero => ?_⟩
          have heap := bindParams_heap_eq bound
          split at objectReady
          · rename_i foundObjectArgument
            obtain ⟨objectValue, readObject, objectArgument⟩ :=
              bindParams_read_once evaluated bound foundObjectParam foundObjectArgument
                onceObject
            have erased := EvalArg.erased_value objectArgument
            subst erased
            intro address read
            rw [readObject] at read
            cases read
          · rename_i object foundObjectArgument
            obtain ⟨objectValue, readObject, objectArgument⟩ :=
              bindParams_read_once evaluated bound foundObjectParam foundObjectArgument
                onceObject
            have siteObject := EvalArg.fvar_read objectArgument
            have counted : state.CountedAt object := by
              rcases Bool.or_eq_true _ _ ▸ objectReady with countedReady | flagReady
              · exact all.counted countedReady
              · obtain ⟨flagGuard, flagMember, flagFound⟩ := List.any_eq_true.mp flagReady
                cases flagGuard with
                | counted => simp [SetGuard.isFlag] at flagFound
                | flag check'' object'' =>
                have both : check'' = check' ∧ object'' = object := by
                  simpa [SetGuard.isFlag] using flagFound
                obtain ⟨rfl, rfl⟩ := both
                obtain ⟨byte', readByte', zero'⟩ := all _ flagMember
                change state.read check'' = some _ at siteCheck
                rw [siteCheck] at readByte'
                cases readByte'
                exact zero' zero
            exact counted.transfer (readObject.trans siteObject.symm) heap
          · simp at objectReady
        · simp at ready
      · cases chosen
    · cases chosen
  · obtain ⟨other, otherMember, same⟩ :=
      List.any_eq_true.mp (List.all_eq_true.mp outerReady guard kept)
    obtain rfl := SetGuard.eq_of_same same
    simp only [JoinContract.of, List.mem_filter] at kept
    refine holds_bindParams bound (fun param member => ?_) (all _ otherMember)
    have fresh := kept.2
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_map] at fresh
    exact Bool.eq_false_iff.mpr (fresh _ ⟨param, member, rfl⟩)

/-- `JoinsReady calls joins contracts`: each contract of `contracts` is the contract
`JoinContract.of outer declaration` of the join point `declaration` that `joins` binds to its
name, and the body of `declaration` passes `setsGuarded` at the facts of the contract with the
contracts after it in the list (the contracts in scope where the join point is defined). -/
def JoinsReady (calls : Bool) (joins : JoinEnv) : List JoinContract → Prop
  | [] => True
  | contract :: rest =>
      (∃ declaration outer, joins contract.name = some declaration ∧
        contract = JoinContract.of outer declaration ∧
        setsGuarded calls rest contract.entry declaration.value = true) ∧
      JoinsReady calls joins rest

/-- `GuardedAt calls joins state code`: `code` passes `setsGuarded calls` at facts that hold at
`state`, with contracts that `joins` makes ready. -/
def GuardedAt (calls : Bool) (joins : JoinEnv) (state : State) (code : Code .impure) : Prop :=
  ∃ contracts guards, JoinsReady calls joins contracts ∧
    setsGuarded calls contracts guards code = true ∧
    SetGuard.All guards state

/-- The contract that a jump finds is ready: its join point is bound to its name, and its body
passes at the facts of the contract with the contracts after it, which are ready too. -/
theorem JoinsReady.find {joins : JoinEnv} {target : FVarId} :
    ∀ {contracts : List JoinContract} {contract : JoinContract},
      JoinsReady calls joins contracts → contracts.find? (·.name == target) = some contract →
        contract.name = target ∧ ∃ rest declaration outer,
          joins contract.name = some declaration ∧ contract = JoinContract.of outer declaration ∧
            setsGuarded calls rest contract.entry declaration.value = true ∧
              JoinsReady calls joins rest
  | [], _, _, found => by simp at found
  | head :: tail, contract, ready, found => by
      rw [List.find?_cons] at found
      split at found
      · rename_i same
        cases found
        obtain ⟨⟨declaration, outer, lookup, made, checked⟩, rest⟩ := ready
        exact ⟨by simpa using same, tail, declaration, outer, lookup, made, checked, rest⟩
      · exact JoinsReady.find ready.2 found

/-- The contracts stay ready when a join point with a new name is bound. -/
theorem JoinsReady.insert {joins : JoinEnv} {declaration : FunDecl .impure} :
    ∀ {contracts : List JoinContract}, JoinsReady calls joins contracts →
      contracts.any (·.name == declaration.fvarId) = false →
        JoinsReady calls (joins.insert declaration) contracts
  | [], _, _ => trivial
  | _ :: _, ⟨⟨found, outer, lookup, made, checked⟩, rest⟩, fresh => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at fresh
      refine ⟨⟨found, outer, ?_, made, checked⟩, JoinsReady.insert rest fresh.2⟩
      unfold JoinEnv.insert
      rw [← EmitC.Utf8.FVarId.bytesBEq_eq, fresh.1]
      exact lookup

/-- The facts after a `let` of primitives that keep counted objects counted, calls and closure
applications too at `calls = true` (`Primitives.KeepsCountedAt`). -/
theorem GuardedAt.letStep {primitives : Primitives} {joins : JoinEnv} {state evaluated : State}
    {declaration : LetDecl .impure} {next : Code .impure} {value : Value}
    (guarded : GuardedAt calls joins state (.let declaration next))
    (keeps : primitives.KeepsCountedAt calls)
    (evaluation :
      EvalLet (model primitives) state declaration.type declaration.value evaluated value) :
    GuardedAt calls joins ((model primitives).write evaluated declaration.fvarId value) next := by
  obtain ⟨contracts, guards, ready, checked, all⟩ := guarded
  simp only [setsGuarded] at checked
  split at checked
  · rename_i object shared
    rw [shared] at evaluation
    exact ⟨contracts, _, ready, checked, all.isShared evaluation⟩
  · rename_i info arguments constructed
    rw [constructed] at evaluation
    exact ⟨contracts, _, ready, checked, all.constructor evaluation⟩
  · refine ⟨contracts, _, ready, checked, ?_⟩
    unfold SetGuard.afterValue
    split
    · rename_i allowed
      exact all.afterLet (EvalLet.keepsCountedAt keeps (by simpa using allowed) evaluation)
    · exact fun _ absent => nomatch absent

/-- The facts after a `let` whose value is neither `isShared` nor a constructor, for every state
`evaluated` that keeps the counted objects of `state` counted and every value written. -/
theorem GuardedAt.write {joins : JoinEnv} {state evaluated : State} {declaration : LetDecl .impure}
    {next : Code .impure} (value : Value)
    (guarded : GuardedAt calls joins state (.let declaration next))
    (notShared : ∀ object, declaration.value ≠ .isShared object)
    (notConstructor : ∀ info arguments, declaration.value ≠ .ctor info arguments)
    (keeps : state.KeepsCounted evaluated) :
    GuardedAt calls joins (evaluated.write declaration.fvarId value) next := by
  obtain ⟨contracts, guards, ready, checked, all⟩ := guarded
  rw [setsGuarded] at checked
  split at checked
  · rename_i object shared
    exact absurd shared (notShared object)
  · rename_i info arguments constructed
    exact absurd constructed (notConstructor info arguments)
  · refine ⟨contracts, _, ready, checked, ?_⟩
    unfold SetGuard.afterValue
    split
    · exact all.afterLet keeps
    · exact fun _ absent => nomatch absent

/-- The facts after the definition of a join point. -/
theorem GuardedAt.joinPoint {joins : JoinEnv} {state : State} {declaration : FunDecl .impure}
    {next : Code .impure} (guarded : GuardedAt calls joins state (.jp declaration next)) :
    GuardedAt calls (joins.insert declaration) state next := by
  obtain ⟨contracts, guards, ready, checked, all⟩ := guarded
  simp only [setsGuarded, Bool.and_eq_true] at checked
  obtain ⟨body, rest⟩ := checked
  cases declaration with
  | mk fvarId binderName params type value =>
  simp only [setsGuardedFunDecl, Bool.and_eq_true, Bool.not_eq_true'] at body
  refine ⟨JoinContract.of guards (.mk fvarId binderName params type value) :: contracts, guards,
    ⟨⟨_, guards, ?_, rfl, body.2⟩, ready.insert body.1⟩, rest, all⟩
  simp [JoinEnv.insert, JoinContract.of]

/-- The facts at the start of the body of the join point of a jump. -/
theorem GuardedAt.jump {primitives : Primitives} {joins : JoinEnv} {state later : State}
    {target : FVarId} {arguments : Array (Arg .impure)} {declaration : FunDecl .impure}
    {values : List Value} (guarded : GuardedAt calls joins state (.jmp target arguments))
    (join : joins target = some declaration)
    (evaluated : EvalArgs (model primitives) state arguments.toList values)
    (bound : bindParams (model primitives) declaration.params.toList values state = some later) :
    GuardedAt calls joins later declaration.value := by
  obtain ⟨contracts, guards, ready, checked, all⟩ := guarded
  simp only [setsGuarded] at checked
  split at checked
  · rename_i contract found
    simp only [Bool.and_eq_true] at checked
    obtain ⟨named, rest, found', outer, lookup, rfl, body, restReady⟩ := ready.find found
    rw [named, join] at lookup
    cases lookup
    exact ⟨rest, _, restReady, body, all.jump checked.1 checked.2 evaluated bound⟩
  · simp at checked

/-- The facts of one arm of a `cases` at a state where the arm is selected
(`SetGuard.All.arm`). -/
theorem GuardedAt.arm {joins : JoinEnv} {state : State} {typeName : Name} {resultType : Expr}
    {discriminant : FVarId} {alternatives : List (Alt .impure)} {alternative : Alt .impure}
    (guarded :
      GuardedAt calls joins state (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)))
    (member : alternative ∈ alternatives)
    (selected :
      ∀ info code, alternative = .ctorAlt info code →
        ∃ value, state.read discriminant = some value ∧
          Value.caseTag? value state = some info.cidx) :
    GuardedAt calls joins state alternative.getCode := by
  obtain ⟨contracts, guards, ready, checked, all⟩ := guarded
  simp only [setsGuarded, setsGuardedCases, setsGuardedAlts] at checked
  exact ⟨contracts, _, ready, setsGuardedAltList_mem checked member, all.arm selected⟩

/-- The facts of the arm that a `cases` selects. -/
theorem GuardedAt.cases {joins : JoinEnv} {state : State} {cases : Cases .impure}
    {discriminant : Value} {tag : Nat} {body : Code .impure}
    (guarded : GuardedAt calls joins state (.cases cases))
    (read : state.read cases.discr = some discriminant)
    (tagged : Value.caseTag? discriminant state = some tag)
    (selection : selectAlt? tag cases.alts.toList = some body) :
    GuardedAt calls joins state body := by
  obtain ⟨contracts, guards, ready, checked, all⟩ := guarded
  cases cases with
  | mk typeName resultType discr alternatives =>
  cases alternatives with
  | mk alternatives =>
  simp only [setsGuarded, setsGuardedCases, setsGuardedAlts] at checked
  obtain ⟨alternative, member, code, arm⟩ := all.select read tagged selection
  subst code
  exact ⟨contracts, _, ready, setsGuardedAltList_mem checked member, arm⟩

/-- A step that the check passes through: the facts after it, when the step keeps counted
objects counted. -/
private theorem GuardedAt.step {joins : JoinEnv} {state later : State} {code next : Code .impure}
    (guarded : GuardedAt calls joins state code)
    (passes : ∀ contracts guards,
      setsGuarded calls contracts guards code = true →
        setsGuarded calls contracts guards next = true)
    (keeps : state.KeepsCounted later) : GuardedAt calls joins later next :=
  have ⟨contracts, guards, ready, checked, all⟩ := guarded
  ⟨contracts, guards, ready, passes _ _ checked, all.keep keeps⟩

/-- A setter whose check asks a `counted` fact of its object: the object is counted. -/
theorem GuardedAt.counted {joins : JoinEnv} {state : State} {code next : Code .impure}
    {object : FVarId} (guarded : GuardedAt calls joins state code)
    (passes : ∀ contracts guards, setsGuarded calls contracts guards code = true →
      guards.any (·.isCounted object) && setsGuarded calls contracts guards next) :
    state.CountedAt object :=
  have ⟨contracts, guards, _, checked, all⟩ := guarded
  all.counted (Bool.and_eq_true_iff.mp (passes contracts guards checked)).1

/-- **`oset` acts on a counted object**, and the facts hold after it. -/
theorem GuardedAt.objectSet {joins : JoinEnv} {state later : State} {fvarId : FVarId}
    {index : Nat} {argument : Arg .impure} {next : Code .impure} {object value : Value}
    (guarded : GuardedAt calls joins state (.oset fvarId index argument next))
    (set : ObjectSet object index value state later) :
    state.CountedAt fvarId ∧ GuardedAt calls joins later next :=
  ⟨guarded.counted fun _ _ checked => by simpa [setsGuarded] using checked,
    guarded.step (fun _ _ checked => by simp_all [setsGuarded]) (ObjectSet.keepsCounted set)⟩

/-- **`uset` acts on a counted object**, and the facts hold after it. -/
theorem GuardedAt.usizeSet {joins : JoinEnv} {state later : State} {fvarId valueId : FVarId}
    {index : Nat} {next : Code .impure} {object value : Value}
    (guarded : GuardedAt calls joins state (.uset fvarId index valueId next))
    (set : USizeSet object index value state later) :
    state.CountedAt fvarId ∧ GuardedAt calls joins later next :=
  ⟨guarded.counted fun _ _ checked => by simpa [setsGuarded] using checked,
    guarded.step (fun _ _ checked => by simp_all [setsGuarded]) (USizeSet.keepsCounted set)⟩

/-- **`sset` acts on a counted object**, and the facts hold after it. -/
theorem GuardedAt.scalarSet {byteOrder : ByteOrder} {joins : JoinEnv} {state later : State}
    {fvarId valueId : FVarId} {index offset : Nat} {type : Expr} {next : Code .impure}
    {object value : Value}
    (guarded : GuardedAt calls joins state (.sset fvarId index offset valueId type next))
    (set : ScalarSet byteOrder object index offset value type state later) :
    state.CountedAt fvarId ∧ GuardedAt calls joins later next :=
  ⟨guarded.counted fun _ _ checked => by simpa [setsGuarded] using checked,
    guarded.step (fun _ _ checked => by simp_all [setsGuarded]) (ScalarSet.keepsCounted set)⟩

/-- **`setTag` acts on a counted object**, and the facts hold after it. -/
theorem GuardedAt.setTag {joins : JoinEnv} {state later : State} {fvarId : FVarId} {tag : Nat}
    {next : Code .impure} {object : Value}
    (guarded : GuardedAt calls joins state (.setTag fvarId tag next))
    (set : SetTag object tag state later) :
    state.CountedAt fvarId ∧ GuardedAt calls joins later next :=
  ⟨guarded.counted fun _ _ checked => by simpa [setsGuarded] using checked,
    guarded.step (fun _ _ checked => by simp_all [setsGuarded]) (SetTag.keepsCounted set)⟩

/-- The facts after an increment. -/
theorem GuardedAt.increment {joins : JoinEnv} {state later : State} {fvarId : FVarId}
    {count : Nat} {check persistent : Bool} {next : Code .impure} {value : Value}
    (guarded : GuardedAt calls joins state (.inc fvarId count check persistent next))
    (step : Increment value count check persistent state later) :
    GuardedAt calls joins later next :=
  guarded.step (fun _ _ checked => by simpa [setsGuarded] using checked)
    (Increment.keepsCounted step)

/-- The facts after a decrement of primitives whose decrements keep counted objects counted. -/
theorem GuardedAt.decrement {primitives : Primitives}
    {joins : JoinEnv} {state later : State} {fvarId : FVarId} {count steps : Nat}
    {check checked persistent frozen : Bool} {objects fields : Option Nat} {next : Code .impure}
    {value : Value}
    (guarded : GuardedAt calls joins state (.dec fvarId count check persistent objects next))
    (keeps : primitives.KeepsCountedAt calls)
    (step : primitives.decrement value steps checked frozen fields state later) :
    GuardedAt calls joins later next :=
  guarded.step (fun _ _ checked => by simpa [setsGuarded] using checked)
    (keeps.steps.decrement step)

/-- The facts after a deletion of primitives whose deletions keep counted objects counted. -/
theorem GuardedAt.delete {primitives : Primitives}
    {joins : JoinEnv} {state later : State} {fvarId : FVarId} {next : Code .impure}
    {value : Value} (guarded : GuardedAt calls joins state (.del fvarId next))
    (keeps : primitives.KeepsCountedAt calls)
    (step : primitives.delete value state later) : GuardedAt calls joins later next :=
  guarded.step (fun _ _ checked => by simpa [setsGuarded] using checked) (keeps.steps.delete step)

/-- The facts hold at every state that keeps the counted objects counted. -/
theorem GuardedAt.keep {joins : JoinEnv} {state later : State} {code : Code .impure}
    (guarded : GuardedAt calls joins state code) (keeps : state.KeepsCounted later) :
    GuardedAt calls joins later code :=
  guarded.step (fun _ _ checked => checked) keeps

/-- The facts at an `sset` hold at its continuation. -/
theorem GuardedAt.passScalarSet {joins : JoinEnv} {state : State} {fvarId valueId : FVarId}
    {index offset : Nat} {type : Expr} {next : Code .impure}
    (guarded : GuardedAt calls joins state (.sset fvarId index offset valueId type next)) :
    GuardedAt calls joins state next :=
  guarded.step (fun _ _ checked => by simp_all [setsGuarded]) (State.KeepsCounted.refl state)

/-- The facts at a `uset` hold at its continuation. -/
theorem GuardedAt.passUSizeSet {joins : JoinEnv} {state : State} {fvarId valueId : FVarId}
    {index : Nat} {next : Code .impure}
    (guarded : GuardedAt calls joins state (.uset fvarId index valueId next)) :
    GuardedAt calls joins state next :=
  guarded.step (fun _ _ checked => by simp_all [setsGuarded]) (State.KeepsCounted.refl state)

end ByteComparisons

/-- `declsGuarded calls P`: every declaration of `P` with a body passes the setter check
(`setsGuarded calls [] []`); a declaration without a body passes. One kernel evaluation decides
it. -/
def declsGuarded (calls : Bool) (P : List (Decl .impure)) : Bool :=
  P.all fun d => match d.value with
    | .code body => setsGuarded calls [] [] body
    | _ => true

/-- Every body of the declarations of a list that passes `declsGuarded` passes the setter check. -/
theorem setsGuarded_of_declsGuarded {P : List (Decl .impure)}
    (checked : declsGuarded calls P = true) :
    ∀ d ∈ P, ∀ body, d.value = .code body → setsGuarded calls [] [] body = true := by
  intro d member body value_eq
  have passed := List.all_eq_true.mp checked d member
  rw [value_eq] at passed
  exact passed

end CertiLean.Runtime
