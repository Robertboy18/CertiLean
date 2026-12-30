/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.HeapLaw
public import CertiLean.Runtime.SetGuard
public import CertiLean.Simulation.Concrete.Heap.Counted.Keeping
public import CertiLean.Simulation.Concrete.Heap.DeleteReset

import all CertiLean.Simulation.Concrete.Main.Ops
import all Lean.Compiler.LCNF.Basic

/-!
# Guarded deletions

`del x` frees the block of the object of `x` without a read of its fields, so that object must be a
counted constructor (`DeleteLive`). In the code that Lean emits, a `del` replaces the decrement of
the token of an expanded reset, in the body of a join point:
`let y := oproj[i] x; …; let c := isShared x; jp j t d := (… del t; …); cases c | 0 => goto j x c |
1 => goto j ◾ c`. This module states the guard as a check over the code and proves that it holds at
every step of a run. It has no case for this shape: a deleted local may be a parameter of a join
point, a local outside of it, or a local after an `isShared` test.

* `State.ConstructorAt state x`: if `x` reads an address, it is below the heap frontier and the
  object there is a constructor. An object projection of `x` and a constructor `let` give it.
  In the C simulation, a selected constructor tag below the reserved tags also gives this fact
  when the heap is well formed. `DeleteReads.tags` enables that check at `InPlaceAtWith.armValid`.
* `DeleteContract`: what the jumps to a join point must establish for the deletions in its body.
* `deletesLive contracts guards constructors code`: at every `del x` of `code`, `x` has a `counted`
  fact of the setter check and is one of the locals `constructors` that name constructors.
* `DeletesAt joins state code`: `code` passes the check at facts that hold at `state`.
* `InPlaceAt joins state code`: the setter check (`GuardedAt`) and the deletion check hold. Each
  source step leads from such a point to such a point (`InPlaceAt.letStep`, `.joinPoint`, `.jump`,
  `.arm`, `.cases`, `.increment`, `.decrement`, `.objectSet`, `.usizeSet`, `.scalarSet`, `.setTag`,
  `.delete`), under primitives that keep the counted objects counted and the constructors
  constructors (`Primitives.KeepsInPlace`), and a `del x` acts on a live constructor
  (`InPlaceAt.live`).
* `declsInPlace P`: the check of a module, and `declsInPlace_of_declsGuarded`: a module without a
  `del` passes it when it passes the setter check.

`declsInPlaceWith true` and `InPlaceAtWith true` additionally track constructor payloads revealed by
scalar and machine-word projections. Only a successful source evaluation supplies such a fact.
The original policy remains available at `false`, including `InPlaceAt.plainLet`, which can skip a
scalar read even without an evaluation.

All results hold for every code, state and primitives.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- `state.ConstructorAt x`: if `x` reads an address, the address is below the heap frontier and the
object at it, if any, is a constructor. -/
def State.ConstructorAt (state : State) (fvarId : FVarId) : Prop :=
  ∀ address, state.read fvarId = some (.heap address) →
    address < state.next ∧ ∀ object, state.heap address = some object → object.IsConstructor

/-- `primitives.KeepsInPlace`: every step of `primitives` keeps the counted objects counted
(`Primitives.KeepsCounted`) and the constructors below the heap frontier constructors
(`State.KeepsConstructors`), what the facts of `InPlaceAt` need. -/
structure Primitives.KeepsInPlace (primitives : Primitives) : Prop where
  counted : primitives.KeepsCounted
  constructors : primitives.KeepsAll State.KeepsConstructors

/-- The source primitives keep the facts of `InPlaceAt`. -/
theorem _root_.CertiLean.Source.Model.prims_keepsInPlace : Source.Model.prims.KeepsInPlace :=
  ⟨Source.Model.prims_keepsCounted, State.keepsConstructors_law.prims⟩

/-- The concrete partial applications keep the facts of `InPlaceAt`. -/
theorem Primitives.KeepsInPlace.withPartialApply {primitives : Primitives}
    (keeps : primitives.KeepsInPlace) (globals : GlobalInfo) :
    (primitives.withPartialApply globals).KeepsInPlace :=
  ⟨keeps.counted.withPartialApply globals,
    keeps.constructors.withPartialApply State.keepsConstructors_law globals⟩

/-- The warm reads of once cells keep the facts of `InPlaceAt`. -/
theorem Primitives.KeepsInPlace.withWarmCells {primitives : Primitives}
    (keeps : primitives.KeepsInPlace) (cells : Name → Option Value) :
    (primitives.withWarmCells cells).KeepsInPlace :=
  ⟨keeps.counted.withWarmCells cells,
    keeps.constructors.withWarmCells State.keepsConstructors_law cells⟩

/-- **The closed calls of a module keep the facts of `InPlaceAt`** when the primitives do. -/
theorem Primitives.KeepsInPlace.closedCall {primitives : Primitives}
    (keeps : primitives.KeepsInPlace) {P : List (Decl .impure)}
    {R : Source.CallRel (model primitives)}
    (closed :
      ∀ name arguments state later result, R name arguments state later result →
        Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state later result) :
    Primitives.KeepsInPlace { primitives with call := R } :=
  ⟨keeps.counted.closedCall closed,
    keeps.constructors.closedCall State.keepsConstructors_law closed⟩

/-- What the jumps to the join point `name` with parameters `params` must establish for the
deletions in its body: every argument of a parameter of `deleted` is erased or names a counted
constructor, and the facts `guards` and `constructors`, which name no parameter, hold. -/
structure DeleteContract where
  name : FVarId
  params : List FVarId
  deleted : List FVarId
  guards : List SetGuard
  constructors : List FVarId

section ByteComparisons

attribute [local instance high] EmitC.Utf8.FVarId.bytesBEq EmitC.Utf8.Name.bytesDecEq

mutual
/-- The locals that `code` deletes, in join point bodies too. -/
def deletedIds : Code .impure → List FVarId
  | .let _ next => deletedIds next
  | .fun _ _ _ => []
  | .jp declaration next => deletedIdsFunDecl declaration ++ deletedIds next
  | .jmp _ _ => []
  | .cases cases => deletedIdsCases cases
  | .return _ => []
  | .unreach _ => []
  | .oset _ _ _ next _ => deletedIds next
  | .uset _ _ _ next _ => deletedIds next
  | .sset _ _ _ _ _ next _ => deletedIds next
  | .setTag _ _ next _ => deletedIds next
  | .inc _ _ _ _ next _ => deletedIds next
  | .dec _ _ _ _ _ next _ => deletedIds next
  | .del object next _ => object :: deletedIds next
  termination_by structural code => code
/-- `deletedIds` of the body of a join point. -/
def deletedIdsFunDecl : FunDecl .impure → List FVarId
  | .mk _ _ _ _ body => deletedIds body
  termination_by structural declaration => declaration
/-- `deletedIds` of a `cases`. -/
def deletedIdsCases : Cases .impure → List FVarId
  | .mk _ _ _ alternatives => deletedIdsAlts alternatives
  termination_by structural cases => cases
/-- `deletedIds` of every alternative in an array. -/
def deletedIdsAlts : Array (Alt .impure) → List FVarId
  | ⟨alternatives⟩ => deletedIdsAltList alternatives
  termination_by structural alternatives => alternatives
/-- `deletedIds` of every alternative in a list. -/
def deletedIdsAltList : List (Alt .impure) → List FVarId
  | [] => []
  | alternative :: alternatives => deletedIdsAlt alternative ++ deletedIdsAltList alternatives
  termination_by structural alternatives => alternatives
/-- `deletedIds` of the code of an alternative. -/
def deletedIdsAlt : Alt .impure → List FVarId
  | .alt _ _ code _ => deletedIds code
  | .ctorAlt _ code _ => deletedIds code
  | .default code => deletedIds code
  termination_by structural alternative => alternative
end

/-- A join can jump to an enclosing join that deletes a captured local. Keep the
constructor and count facts for those locals through intermediate joins, even if the
intermediate body has no deletion. Never carry a fact across a parameter that shadows it.
Every incoming jump must establish the resulting contract. -/
def DeleteContract.inScope (rest : List DeleteContract) (guards : List SetGuard)
    (constructors : List FVarId) (declaration : FunDecl .impure) : DeleteContract :=
  let params := declaration.params.toList.map (·.fvarId)
  let ids := deletedIds declaration.value
  let needed := rest.flatMap (·.constructors) ++ ids
  { name := declaration.fvarId
    params
    deleted := if (params.map (·.name)).Nodup then params.filter ids.contains else []
    guards := guards.filter fun guard => needed.any guard.mentions && !params.any guard.mentions
    constructors := constructors.filter fun id => needed.contains id && !params.contains id }

/-- The contract of the join point `declaration` defined at the facts `guards` and `constructors`:
its parameters that its body deletes, when the names of its parameters are distinct, and the facts
about the other locals that its body deletes. -/
def DeleteContract.of (guards : List SetGuard) (constructors : List FVarId)
    (declaration : FunDecl .impure) : DeleteContract :=
  inScope [] guards constructors declaration

/-- The `counted` and `flag` facts at the start of the body of a join point. -/
def DeleteContract.entryGuards (contract : DeleteContract) : List SetGuard :=
  contract.deleted.map .counted ++ contract.guards

/-- The locals that name constructors at the start of the body of a join point. -/
def DeleteContract.entryConstructors (contract : DeleteContract) : List FVarId :=
  contract.deleted ++ contract.constructors

/-- Whether a jump with arguments `arguments` at the facts `guards` and `constructors` establishes
the contract: its facts are facts at the jump, and the argument of every deleted parameter is erased
or a local with a `counted` fact that names a constructor. -/
def DeleteContract.ready (contract : DeleteContract) (guards : List SetGuard)
    (constructors : List FVarId) (arguments : List (Arg .impure)) : Bool :=
  contract.guards.all (fun guard => guards.any guard.same) &&
    contract.constructors.all constructors.contains &&
      (contract.params.zip arguments).all fun pair =>
        !contract.deleted.contains pair.1 ||
          match pair.2 with
          | .erased => true
          | .fvar object => guards.any (·.isCounted object) && constructors.contains object
          | .type _ _ => false

/-- The `counted` and `flag` facts after a `let`, those of the setter check. -/
def guardsAfter (guards : List SetGuard) (declaration : LetDecl .impure) : List SetGuard :=
  match declaration.value with
  | .isShared object => SetGuard.afterIsShared guards declaration.fvarId object
  | .ctor _ _ => SetGuard.afterLet guards declaration.fvarId ++ [.counted declaration.fvarId]
  | _ => SetGuard.afterLet guards declaration.fvarId

/-- The locals that name constructors after a `let`: those before it without its variable, the
variable of a constructor, and the object of an object projection. -/
def constructorsAfter (constructors : List FVarId) (declaration : LetDecl .impure) :
    List FVarId :=
  match declaration.value with
  | .ctor _ _ => declaration.fvarId :: constructors.filter (· != declaration.fvarId)
  | .oproj _ object =>
      (if constructors.contains object then constructors else object :: constructors).filter
        (· != declaration.fvarId)
  | _ => constructors.filter (· != declaration.fvarId)

/-- A successful scalar or machine-word projection also identifies its object as a constructor.
With `fieldReads` off, only object projections and allocations contribute facts, as in
`constructorsAfter`. In both modes the write must kill any fact about the destination. -/
def constructorsAfterWith (fieldReads : Bool) (constructors : List FVarId)
    (declaration : LetDecl .impure) : List FVarId :=
  if fieldReads then
    match declaration.value with
    | .sproj _ _ object | .uproj _ object =>
        constructorsAfter
          (if constructors.contains object then constructors else object :: constructors)
          declaration
    | _ => constructorsAfter constructors declaration
  else constructorsAfter constructors declaration

/-- Evidence the deletion check may use in addition to object projections.
A tag test is useful for constructors with no fields to project. It requires
a well-formed heap at the branch, which the C simulation supplies. -/
inductive DeleteReads where
  /-- Object projections, optionally including scalar and word projections. -/
  | fields (scalar : Bool)
  /-- All projections and the selected arm of a tag test. -/
  | tags

/-- The two projection-only checks never require a well-formed heap at a branch. -/
instance : Coe Bool DeleteReads := ⟨DeleteReads.fields⟩

/-- Whether to collect scalar and word projections. -/
def DeleteReads.scalar : DeleteReads → Bool
  | .fields enabled => enabled
  | .tags => true

/-- Only a selected constructor alternative below the first reserved tag
can establish a new fact. The default arm makes no such promise. -/
def DeleteReads.arm (policy : DeleteReads) (constructors : List FVarId)
    (discr : FVarId) (alt : Alt .impure) : List FVarId :=
  match policy with
  | .fields _ => constructors
  | .tags =>
    match alt with
    | .ctorAlt info _ _ =>
      if info.cidx < SpecialTag.promise.encode then discr :: constructors else constructors
    | _ => constructors

/-- A valid heap object having an ordinary tag has constructor payload.
The implication needs validity. Arbitrary headers alone cannot identify a payload. -/
theorem HeapObject.Valid.constructor_of_tag {limits : RuntimeLimits} {o : HeapObject}
    (valid : o.Valid limits) (small : o.header.tag < SpecialTag.promise.encode) :
    o.IsConstructor := by
  obtain ⟨_, shape⟩ := valid
  unfold HeapObject.IsConstructor
  cases eq : o.payload
  · exact ⟨_, _, _, rfl⟩
  all_goals simp [eq, SpecialTag.encode] at shape small <;> omega

/-- A tag read on a well-formed heap either observes an immediate value or
names a live object below the frontier. The count check is independent. -/
theorem State.ConstructorAt.of_tag {state : State} {id : FVarId} {value : Value} {tag : Nat}
    (valid : state.WellFormed RuntimeLimits.lean64) (read : state.read id = some value)
    (seen : value.caseTag? state = some tag) (small : tag < SpecialTag.promise.encode) :
    state.ConstructorAt id := by
  intro address found
  obtain rfl := Option.some.inj (read.symm.trans found)
  change (state.heap address).map (·.header.tag) = some tag at seen
  obtain ⟨obj, lookup, rfl⟩ := Option.map_eq_some_iff.mp seen
  refine ⟨valid.heapBelowNext _ _ lookup, fun other eq => ?_⟩
  obtain rfl := Option.some.inj (lookup.symm.trans eq)
  exact (valid.validObjects _ _ lookup).constructor_of_tag small

mutual
/-- `deletesLiveWith fieldReads contracts guards constructors code`: at every `del x` of `code`, `x` has a
`counted` fact and names a constructor, by the facts at its point, which start as `guards` and
`constructors`. `contracts` are the contracts of the join points in scope. A `let` gives
`guardsAfter` and `constructorsAfterWith`; the arms of a `cases` have the facts of the setter check
(`SetGuard.arm`); a join point name must be new, its body passes at the facts of its contract, and
every jump to it establishes the contract (`DeleteContract.ready`). -/
def deletesLiveWith (fieldReads : DeleteReads) (contracts : List DeleteContract) (guards : List SetGuard)
    (constructors : List FVarId) : Code .impure → Bool
  | .let declaration next =>
      deletesLiveWith fieldReads contracts (guardsAfter guards declaration)
        (constructorsAfterWith fieldReads.scalar constructors declaration) next
  | .fun _ _ _ => true
  | .jp declaration next =>
      deletesLiveFunDeclWith fieldReads contracts guards constructors declaration &&
        deletesLiveWith fieldReads
          (DeleteContract.inScope contracts guards constructors declaration :: contracts)
          guards constructors next
  | .jmp target arguments =>
      match contracts.find? (·.name == target) with
      | some contract => contract.ready guards constructors arguments.toList
      | none => false
  | .cases cases => deletesLiveCasesWith fieldReads contracts guards constructors cases
  | .return _ => true
  | .unreach _ => true
  | .oset _ _ _ next _ => deletesLiveWith fieldReads contracts guards constructors next
  | .uset _ _ _ next _ => deletesLiveWith fieldReads contracts guards constructors next
  | .sset _ _ _ _ _ next _ => deletesLiveWith fieldReads contracts guards constructors next
  | .setTag _ _ next _ => deletesLiveWith fieldReads contracts guards constructors next
  | .inc _ _ _ _ next _ => deletesLiveWith fieldReads contracts guards constructors next
  | .dec _ _ _ _ _ next _ => deletesLiveWith fieldReads contracts guards constructors next
  | .del object next _ =>
      guards.any (·.isCounted object) && constructors.contains object &&
        deletesLiveWith fieldReads contracts guards constructors next
  termination_by structural code => code
/-- The body of a join point with a new name passes `deletesLiveWith` at the facts of its contract. -/
def deletesLiveFunDeclWith (fieldReads : DeleteReads) (contracts : List DeleteContract) (guards : List SetGuard)
    (constructors : List FVarId) : FunDecl .impure → Bool
  | .mk fvarId binderName params type body =>
      let contract := DeleteContract.inScope contracts guards constructors
        (.mk fvarId binderName params type body)
      !contracts.any (·.name == fvarId) &&
        deletesLiveWith fieldReads contracts contract.entryGuards contract.entryConstructors body
  termination_by structural declaration => declaration
/-- Every alternative of a `cases` passes at the facts of its arm. -/
def deletesLiveCasesWith (fieldReads : DeleteReads) (contracts : List DeleteContract) (guards : List SetGuard)
    (constructors : List FVarId) : Cases .impure → Bool
  | .mk _ _ discriminant alternatives =>
      deletesLiveAltsWith fieldReads contracts guards constructors discriminant alternatives
  termination_by structural cases => cases
/-- `deletesLiveAltWith` of every alternative in an array. -/
def deletesLiveAltsWith (fieldReads : DeleteReads) (contracts : List DeleteContract) (guards : List SetGuard)
    (constructors : List FVarId) (discriminant : FVarId) : Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => deletesLiveAltListWith fieldReads contracts guards constructors discriminant alternatives
  termination_by structural alternatives => alternatives
/-- `deletesLiveAltWith` of every alternative in a list. -/
def deletesLiveAltListWith (fieldReads : DeleteReads) (contracts : List DeleteContract) (guards : List SetGuard)
    (constructors : List FVarId) (discriminant : FVarId) : List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      deletesLiveAltWith fieldReads contracts guards constructors discriminant alternative &&
        deletesLiveAltListWith fieldReads contracts guards constructors discriminant alternatives
  termination_by structural alternatives => alternatives
/-- The code of an alternative passes `deletesLiveWith` at the facts of its arm. -/
def deletesLiveAltWith (fieldReads : DeleteReads) (contracts : List DeleteContract) (guards : List SetGuard)
    (constructors : List FVarId) (discriminant : FVarId) : Alt .impure → Bool
  | .alt _ _ code _ => deletesLiveWith fieldReads contracts guards constructors code
  | .ctorAlt info code _ =>
      deletesLiveWith fieldReads contracts
        (if info.cidx == 0 then
          guards ++ (guards.filterMap (SetGuard.objectOf? discriminant)).map .counted
        else guards) (fieldReads.arm constructors discriminant (.ctorAlt info code)) code
  | .default code => deletesLiveWith fieldReads contracts guards constructors code
  termination_by structural alternative => alternative
end

/-- `deletesLiveWith` with the original projection policy. -/
abbrev deletesLive := deletesLiveWith false

/-- `deletesLiveFunDeclWith` with the original projection policy. -/
abbrev deletesLiveFunDecl := deletesLiveFunDeclWith false

/-- `deletesLiveAltsWith` with the original projection policy. -/
abbrev deletesLiveAlts := deletesLiveAltsWith false

/-- `deletesLiveAltListWith` with the original projection policy. -/
abbrev deletesLiveAltList := deletesLiveAltListWith false

/-- A counted local that names constructors is live for a deletion. -/
theorem State.CountedAt.deleteLive {state : State} {fvarId : FVarId}
    (counted : state.CountedAt fvarId) (constructor : state.ConstructorAt fvarId) :
    DeleteLive fvarId state := fun read lookup =>
  ⟨counted _ read _ lookup, (constructor _ read).2 _ lookup⟩

/-- A local that reads the value of a local that names constructors over the same heap names
constructors. -/
theorem State.ConstructorAt.congr {state later : State} {source target : FVarId}
    (constructor : state.ConstructorAt source) (read : later.read target = state.read source)
    (heap : later.heap = state.heap) (next : later.next = state.next) :
    later.ConstructorAt target := by
  intro address readTarget
  rw [read] at readTarget
  rw [heap, next]
  exact constructor address readTarget

/-- A local that names constructors does so after a step that keeps the locals and the
constructors. -/
theorem State.ConstructorAt.keep {state later : State} {fvarId : FVarId}
    (constructor : state.ConstructorAt fvarId) (bounded : state.HeapBelowNext)
    (locals : later.locals = state.locals) (keeps : state.KeepsConstructors later) :
    later.ConstructorAt fvarId := by
  intro address read
  have ⟨below, found⟩ := constructor address (by rw [State.read, ← locals]; exact read)
  have ⟨_, frontier, objects⟩ := keeps bounded
  exact ⟨Nat.lt_of_lt_of_le below frontier, fun object lookup =>
    have ⟨before, beforeLookup, stays⟩ := objects address below object lookup
    stays (found before beforeLookup)⟩

/-- The locals that name constructors after a `let`, in the form of the transports of the counted
steps: an evaluation, then the write of the variable. -/
theorem constructorsAfter_hold {primitives : Primitives} (keeps : primitives.KeepsInPlace)
    {constructors : List FVarId} {state evaluated : State} {declaration : LetDecl .impure}
    {value : Value} (bounded : state.HeapBelowNext)
    (all : ∀ fvarId ∈ constructors, state.ConstructorAt fvarId)
    (evaluation :
      EvalLet (model primitives) state declaration.type declaration.value evaluated value) :
    ∀ fvarId ∈ constructorsAfter constructors declaration,
      ((model primitives).write evaluated declaration.fvarId value).ConstructorAt fvarId := by
  have kept : ∀ fvarId, state.ConstructorAt fvarId → fvarId ≠ declaration.fvarId →
      ((model primitives).write evaluated declaration.fvarId value).ConstructorAt fvarId := by
    intro fvarId constructor different
    refine (constructor.keep bounded (EvalLet.keepsCounted keeps.counted evaluation).1
      (State.keepsConstructors_law.evalLet keeps.constructors evaluation)).congr
      (State.read_write_of_name_ne _ _ _ _ fun same => different ?_) rfl rfl
    cases fvarId
    exact congrArg FVarId.mk same
  intro fvarId member
  unfold constructorsAfter at member
  split at member
  · rename_i constructed
    rcases List.mem_cons.mp member with rfl | member
    · rw [constructed] at evaluation
      obtain ⟨_, _, allocation⟩ := (EvalLet.constructor_iff ..).mp evaluation
      intro address read
      change (evaluated.write declaration.fvarId value).read declaration.fvarId = _ at read
      simp only [State.read_write, ite_true, Option.some.injEq] at read
      subst read
      change ConstructorAllocation _ _ state evaluated (.heap address) at allocation
      unfold ConstructorAllocation at allocation
      split at allocation
      · exact absurd allocation.2 (by simp)
      · simp only [State.allocateConstructor, State.allocate, Prod.mk.injEq] at allocation
        obtain ⟨rfl, same⟩ := allocation
        cases same
        refine ⟨Nat.lt_succ_self _, fun object lookup => ?_⟩
        change (Heap.insert _ _ _) _ = _ at lookup
        rw [Heap.insert_self] at lookup
        cases lookup
        exact ⟨_, _, _, rfl⟩
    · obtain ⟨member, different⟩ := List.mem_filter.mp member
      exact kept fvarId (all fvarId member) (by simpa using different)
  · rename_i index object projected
    obtain ⟨member, different⟩ := List.mem_filter.mp member
    refine kept fvarId ?_ (by simpa using different)
    split at member
    · exact all fvarId member
    · rcases List.mem_cons.mp member with rfl | member
      · rw [projected] at evaluation
        obtain ⟨_, read, projection⟩ := (EvalLet.objectProjection_iff ..).mp evaluation
        cases projection with
        | constructor lookup payload =>
            intro address readAddress
            change state.read fvarId = _ at read
            rw [read] at readAddress
            cases readAddress
            refine ⟨bounded _ _ lookup, fun object found => ?_⟩
            obtain rfl := Option.some.inj (lookup.symm.trans found)
            exact ⟨_, _, _, payload⟩
      · exact all fvarId member
  · obtain ⟨member, different⟩ := List.mem_filter.mp member
    exact kept fvarId (all fvarId member) (by simpa using different)


/-- The additional facts in the field-sensitive check come from the constructor payload in
the source projection step. No tag or result type alone is evidence for the payload. -/
theorem constructorsAfterWith_hold {fieldReads : Bool} {primitives : Primitives}
    (keeps : primitives.KeepsInPlace)
    {constructors : List FVarId} {state evaluated : State} {declaration : LetDecl .impure}
    {value : Value} (bounded : state.HeapBelowNext)
    (all : ∀ fvarId ∈ constructors, state.ConstructorAt fvarId)
    (evaluation :
      EvalLet (model primitives) state declaration.type declaration.value evaluated value) :
    ∀ fvarId ∈ constructorsAfterWith fieldReads constructors declaration,
      ((model primitives).write evaluated declaration.fvarId value).ConstructorAt fvarId := by
  have fromRead {object : FVarId} {address : Address} {entry : HeapObject}
      (read : state.read object = some (.heap address))
      (lookup : state.heap address = some entry) (payload : entry.IsConstructor) :
      state.ConstructorAt object := by
    intro other readOther
    rw [read] at readOther
    cases readOther
    refine ⟨bounded _ _ lookup, fun found actual => ?_⟩
    obtain rfl := Option.some.inj (lookup.symm.trans actual)
    exact payload
  have add (object : FVarId) (known : state.ConstructorAt object) :
      ∀ fvarId ∈ (if constructors.contains object then constructors else object :: constructors),
        state.ConstructorAt fvarId := by
    split
    · exact all
    · simpa only [List.forall_mem_cons] using And.intro known all
  unfold constructorsAfterWith
  split
  · split
    · rename_i _ _ object projected
      refine constructorsAfter_hold keeps bounded (add object ?_) evaluation
      rw [projected] at evaluation
      obtain ⟨_, read, projection⟩ := (EvalLet.scalarProjection_iff ..).mp evaluation
      cases projection with
      | constructor lookup payload =>
          exact fromRead read lookup ⟨_, _, _, payload⟩
    · rename_i _ object projected
      refine constructorsAfter_hold keeps bounded (add object ?_) evaluation
      rw [projected] at evaluation
      obtain ⟨_, read, projection⟩ := (EvalLet.usizeProjection_iff ..).mp evaluation
      cases projection with
      | constructor lookup payload =>
          exact fromRead read lookup ⟨_, _, _, payload⟩
    · exact constructorsAfter_hold keeps bounded all evaluation
  · exact constructorsAfter_hold keeps bounded all evaluation

/-- The `counted` and `flag` facts after a `let`, in the form of the transports of the counted
steps. -/
theorem guardsAfter_hold {primitives : Primitives} (keeps : primitives.KeepsCounted)
    {guards : List SetGuard} {state evaluated : State} {declaration : LetDecl .impure}
    {value : Value} (all : SetGuard.All guards state)
    (evaluation :
      EvalLet (model primitives) state declaration.type declaration.value evaluated value) :
    SetGuard.All (guardsAfter guards declaration)
      ((model primitives).write evaluated declaration.fvarId value) := by
  unfold guardsAfter
  split
  · rename_i shared
    rw [shared] at evaluation
    exact all.isShared evaluation
  · rename_i constructed
    rw [constructed] at evaluation
    exact all.constructor evaluation
  · exact all.afterLet (EvalLet.keepsCounted keeps evaluation)

/-- **The facts at the start of a join point body.** A jump that establishes the contract
`DeleteContract.inScope rest outer constructors declaration` at a state where the facts of the jump hold
binds the parameters of `declaration` in a state where the facts of the contract hold: a deleted
parameter reads the value of its argument, erased or a counted constructor, and a local that is no
parameter keeps its value. -/
theorem DeleteContract.inScope_hold {rest : List DeleteContract} {primitives : Primitives}
    {guards outer : List SetGuard}
    {constructors outerConstructors : List FVarId} {declaration : FunDecl .impure}
    {arguments : List (Arg .impure)} {values : List Value} {state later : State}
    (all : SetGuard.All guards state)
    (named : ∀ fvarId ∈ constructors, state.ConstructorAt fvarId)
    (ready :
      (DeleteContract.inScope rest outer outerConstructors declaration).ready guards constructors
        arguments = true)
    (evaluated : EvalArgs (model primitives) state arguments values)
    (bound : bindParams (model primitives) declaration.params.toList values state = some later) :
    SetGuard.All (DeleteContract.inScope rest outer outerConstructors declaration).entryGuards later ∧
      ∀ fvarId ∈ (DeleteContract.inScope rest outer outerConstructors declaration).entryConstructors,
        later.ConstructorAt fvarId := by
  have heap := State.heap_next_of_bindParams bound
  have length : declaration.params.toList.length = arguments.length :=
    (bindParams_length_eq_of_some bound).trans evaluated.length_eq
  have outside : ∀ fvarId : FVarId, fvarId ∉ declaration.params.toList.map (·.fvarId) →
      later.read fvarId = state.read fvarId := by
    intro fvarId absent
    refine CompCert.V318.Concrete.Runtime.bindParams_read_of_forall_ne bound
      fun parameter member same => absent (List.mem_map.mpr ⟨parameter, member, ?_⟩)
    cases fvarId
    exact congrArg FVarId.mk same
  simp only [DeleteContract.ready, Bool.and_eq_true] at ready
  obtain ⟨⟨guardsReady, constructorsReady⟩, argumentsReady⟩ := ready
  have deleted : ∀ fvarId ∈ (DeleteContract.inScope rest outer outerConstructors declaration).deleted,
      later.CountedAt fvarId ∧ later.ConstructorAt fvarId := by
    intro fvarId member
    have inside := member
    simp only [DeleteContract.inScope] at inside
    split at inside
    · rename_i distinct
      obtain ⟨parameter, parameterMember, rfl⟩ :=
        List.mem_map.mp (List.mem_filter.mp inside).1
      obtain ⟨argument, zipped⟩ :=
        CompCert.V318.Concrete.Runtime.exists_mem_zip_of_length_eq length parameterMember
      have passed := List.all_eq_true.mp argumentsReady (parameter.fvarId, argument) (by
        change _ ∈ (declaration.params.toList.map (·.fvarId)).zip arguments
        rw [List.zip_map_left]
        exact List.mem_map.mpr ⟨_, zipped, rfl⟩)
      obtain ⟨value, zippedValue, argumentValue⟩ := evaluated.exists_mem_zip zipped
      have read := CompCert.V318.Concrete.Runtime.bindParams_read_of_mem_zip
        (by simpa [List.map_map, Function.comp_def] using distinct) bound zippedValue
      have listed : (DeleteContract.inScope rest outer outerConstructors declaration).deleted.contains
          parameter.fvarId = true := List.contains_iff_mem.mpr member
      simp only [listed, Bool.not_true, Bool.false_or] at passed
      split at passed
      · have erased := argumentValue.erased_value
        subst erased
        refine ⟨fun address found => ?_, fun address found => ?_⟩ <;>
          exact nomatch Option.some.inj (read.symm.trans found)
      · rename_i object
        rw [Bool.and_eq_true] at passed
        have same : later.read parameter.fvarId = state.read object :=
          read.trans argumentValue.fvar_read.symm
        refine ⟨fun address found other lookup => ?_,
          (named object (List.contains_iff_mem.mp passed.2)).congr same heap.1 heap.2⟩
        rw [same] at found
        rw [heap.1] at lookup
        exact all.counted passed.1 address found other lookup
      · exact absurd passed Bool.false_ne_true
    · cases inside
  refine ⟨fun guard member => ?_, fun fvarId member => ?_⟩
  · rcases List.mem_append.mp member with member | member
    · obtain ⟨fvarId, inside, rfl⟩ := List.mem_map.mp member
      exact (deleted fvarId inside).1
    · obtain ⟨other, otherMember, same⟩ :=
        List.any_eq_true.mp (List.all_eq_true.mp guardsReady guard member)
      have fresh : ∀ fvarId, guard.mentions fvarId = true →
          fvarId ∉ declaration.params.toList.map (·.fvarId) := fun fvarId mentioned inside => by
        have absent := (Bool.and_eq_true_iff.mp (List.mem_filter.mp member).2).2
        rw [Bool.not_eq_true', List.any_eq_false] at absent
        exact absent fvarId inside mentioned
      have holds := all other otherMember
      have counted : ∀ object, guard.mentions object = true → state.CountedAt object →
          later.CountedAt object := fun object mentioned counted address read found lookup => by
        rw [outside object (fresh object mentioned)] at read
        rw [heap.1] at lookup
        exact counted address read found lookup
      cases guard with
      | counted object =>
          cases other with
          | flag => simp [SetGuard.same, SetGuard.isCounted] at same
          | counted object' =>
              obtain rfl : object' = object := by
                simpa [SetGuard.same, SetGuard.isCounted] using same
              exact counted object' (by simp [SetGuard.mentions]) holds
      | flag check object =>
          cases other with
          | counted => simp [SetGuard.same, SetGuard.isFlag] at same
          | flag check' object' =>
              obtain ⟨rfl, rfl⟩ : check' = check ∧ object' = object := by
                simpa [SetGuard.same, SetGuard.isFlag] using same
              obtain ⟨byte, readByte, zero⟩ := holds
              exact ⟨byte, (outside check' (fresh check' (by simp [SetGuard.mentions]))).trans
                readByte, fun isZero => counted object' (by simp [SetGuard.mentions])
                  (zero isZero)⟩
  · rcases List.mem_append.mp member with member | member
    · exact (deleted fvarId member).2
    · have fresh := (Bool.and_eq_true_iff.mp (List.mem_filter.mp member).2).2
      have found := List.contains_iff_mem.mp
        (List.all_eq_true.mp constructorsReady fvarId member)
      exact (named fvarId found).congr (outside fvarId fun inside => by
        rw [List.contains_iff_mem.mpr inside] at fresh
        exact Bool.noConfusion fresh) heap.1 heap.2

/-- The jump rule with no enclosing contracts. -/
theorem DeleteContract.ready_hold {primitives : Primitives} {guards outer : List SetGuard}
    {constructors outerConstructors : List FVarId} {declaration : FunDecl .impure}
    {arguments : List (Arg .impure)} {values : List Value} {state later : State}
    (all : SetGuard.All guards state)
    (named : ∀ fvarId ∈ constructors, state.ConstructorAt fvarId)
    (ready :
      (DeleteContract.of outer outerConstructors declaration).ready guards constructors
        arguments = true)
    (evaluated : EvalArgs (model primitives) state arguments values)
    (bound : bindParams (model primitives) declaration.params.toList values state = some later) :
    SetGuard.All (DeleteContract.of outer outerConstructors declaration).entryGuards later ∧
      ∀ fvarId ∈ (DeleteContract.of outer outerConstructors declaration).entryConstructors,
        later.ConstructorAt fvarId :=
  DeleteContract.inScope_hold (rest := []) all named ready evaluated bound

/-- The code of every alternative of a checked list passes `deletesLiveWith` at the facts of its
arm. -/
theorem deletesLiveAltListWith_mem {fieldReads : DeleteReads} {contracts : List DeleteContract} {guards : List SetGuard}
    {constructors : List FVarId} {discriminant : FVarId} {alternative : Alt .impure} :
    ∀ {alternatives : List (Alt .impure)},
      deletesLiveAltListWith fieldReads contracts guards constructors discriminant alternatives = true →
        alternative ∈ alternatives →
          deletesLiveWith fieldReads contracts (SetGuard.arm guards discriminant alternative)
            (fieldReads.arm constructors discriminant alternative)
            alternative.getCode = true
  | head :: tail, checked, member => by
      rw [deletesLiveAltListWith, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | later
      · cases alternative <;> cases fieldReads <;> exact checked.1
      · exact deletesLiveAltListWith_mem checked.2 later

/-! ### The invariant of a run -/

/-- `ContractsReady name fits joins contracts`: `joins` binds the name of each contract of
`contracts` to a join point `declaration` such that `fits rest contract declaration`, where `rest`
are the contracts after it in the list, those in scope where the join point is defined. -/
def ContractsReady {Contract : Type} (name : Contract → FVarId)
    (fits : List Contract → Contract → FunDecl .impure → Prop) (joins : JoinEnv) :
    List Contract → Prop
  | [] => True
  | contract :: rest =>
      (∃ declaration, joins (name contract) = some declaration ∧ fits rest contract declaration) ∧
        ContractsReady name fits joins rest

variable {fieldReads : DeleteReads}
variable {Contract : Type} {name : Contract → FVarId}
  {fits : List Contract → Contract → FunDecl .impure → Prop} {joins : JoinEnv}

/-- The join point of the target of a jump fits the contract that the jump finds, with the contracts
after it, which are ready too. -/
theorem ContractsReady.find {target : FVarId} {contract : Contract} :
    ∀ {contracts : List Contract}, ContractsReady name fits joins contracts →
      contracts.find? (name · == target) = some contract →
        ∃ rest declaration, joins target = some declaration ∧ fits rest contract declaration ∧
          ContractsReady name fits joins rest
  | head :: tail, ready, found => by
      rw [List.find?_cons] at found
      split at found
      · rename_i same
        cases found
        obtain ⟨⟨declaration, lookup, fit⟩, rest⟩ := ready
        exact ⟨tail, declaration, (beq_iff_eq.mp same) ▸ lookup, fit, rest⟩
      · exact ContractsReady.find ready.2 found

/-- The contracts stay ready when a join point with a new name is bound. -/
theorem ContractsReady.insert {declaration : FunDecl .impure} :
    ∀ {contracts : List Contract}, ContractsReady name fits joins contracts →
      contracts.any (name · == declaration.fvarId) = false →
        ContractsReady name fits (joins.insert declaration) contracts
  | [], _, _ => trivial
  | _ :: _, ⟨⟨found, lookup, fit⟩, rest⟩, fresh => by
      rw [List.any_cons, Bool.or_eq_false_iff] at fresh
      refine ⟨⟨found, ?_, fit⟩, rest.insert fresh.2⟩
      rw [JoinEnv.insert, ← EmitC.Utf8.FVarId.bytesBEq_eq, fresh.1]
      exact lookup

/-- `DeleteContract.PassesWith rest contract declaration`: `contract` is the contract of the join point
`declaration` at some facts, and the body of `declaration` passes `deletesLiveWith` at the facts of the
contract with the contracts `rest`. -/
def DeleteContract.PassesWith (fieldReads : DeleteReads) (rest : List DeleteContract) (contract : DeleteContract)
    (declaration : FunDecl .impure) : Prop :=
  ∃ guards constructors, contract = .inScope rest guards constructors declaration ∧
    deletesLiveWith fieldReads rest contract.entryGuards contract.entryConstructors declaration.value = true

/-- `DeletesAtWith fieldReads joins state code`: the objects of `state` are below its heap frontier, and `code`
passes `deletesLiveWith` at facts that hold at `state`, with contracts that `joins` makes ready. -/
def DeletesAtWith (fieldReads : DeleteReads) (joins : JoinEnv) (state : State) (code : Code .impure) : Prop :=
  state.HeapBelowNext ∧ ∃ contracts guards constructors,
    ContractsReady DeleteContract.name (DeleteContract.PassesWith fieldReads) joins contracts ∧
      deletesLiveWith fieldReads contracts guards constructors code = true ∧
        SetGuard.All guards state ∧ ∀ fvarId ∈ constructors, state.ConstructorAt fvarId

/-- `InPlaceAtWith fieldReads joins state code`: at `state` the setters of `code` act on counted objects
(`GuardedAt`, calls included) and its deletions on counted constructors (`DeletesAtWith`), as the two
checks see it. -/
def InPlaceAtWith (fieldReads : DeleteReads) (joins : JoinEnv) (state : State) (code : Code .impure) : Prop :=
  GuardedAt true joins state code ∧ DeletesAtWith fieldReads joins state code

/-- `DeleteContract.Passes rest contract declaration`: `contract` is the contract of the join point
`declaration` at some facts, and the body of `declaration` passes `deletesLive` at the facts of the
contract with the contracts `rest`. -/
def DeleteContract.Passes (rest : List DeleteContract) (contract : DeleteContract)
    (declaration : FunDecl .impure) : Prop :=
  ∃ guards constructors, contract = .inScope rest guards constructors declaration ∧
    deletesLive rest contract.entryGuards contract.entryConstructors declaration.value = true

/-- `DeletesAt joins state code`: the objects of `state` are below its heap frontier, and `code`
passes `deletesLive` at facts that hold at `state`, with contracts that `joins` makes ready. -/
def DeletesAt (joins : JoinEnv) (state : State) (code : Code .impure) : Prop :=
  state.HeapBelowNext ∧ ∃ contracts guards constructors,
    ContractsReady DeleteContract.name DeleteContract.Passes joins contracts ∧
      deletesLive contracts guards constructors code = true ∧
        SetGuard.All guards state ∧ ∀ fvarId ∈ constructors, state.ConstructorAt fvarId

/-- `InPlaceAt joins state code`: at `state` the setters of `code` act on counted objects
(`GuardedAt`, calls included) and its deletions on counted constructors (`DeletesAt`), as the two
checks see it. -/
def InPlaceAt (joins : JoinEnv) (state : State) (code : Code .impure) : Prop :=
  GuardedAt true joins state code ∧ DeletesAt joins state code

variable {primitives : Primitives} {state later evaluated : State} {code next : Code .impure}
  {object value : Value}

/-- The invariant after a `let`. -/
theorem InPlaceAtWith.letStep {declaration : LetDecl .impure}
    (held : InPlaceAtWith fieldReads joins state (.let declaration next)) (keeps : primitives.KeepsInPlace)
    (evaluation :
      EvalLet (model primitives) state declaration.type declaration.value evaluated value) :
    InPlaceAtWith fieldReads joins ((model primitives).write evaluated declaration.fvarId value) next := by
  obtain ⟨guarded, bounded, contracts, guards, constructors, ready, checked, all, named⟩ := held
  rw [deletesLiveWith] at checked
  exact ⟨guarded.letStep keeps.counted evaluation,
    (State.keepsConstructors_law.evalLet keeps.constructors evaluation bounded).1,
    contracts, _, _, ready, checked, guardsAfter_hold keeps.counted all evaluation,
    constructorsAfterWith_hold keeps bounded named evaluation⟩

/-- At a `let` whose value is no `isShared`, no constructor and no object projection (`plain`), the
invariant passes to every state after the `let`, which only drops the facts that name its variable,
and it gives the invariant of the code after the `let` at the same state. -/
theorem InPlaceAt.plainLet {declaration : LetDecl .impure} (keeps : primitives.KeepsInPlace)
    (plain :
      (∀ object, declaration.value ≠ .isShared object) ∧
        (∀ info arguments, declaration.value ≠ .ctor info arguments) ∧
          ∀ index object, declaration.value ≠ .oproj index object) :
    (∀ ⦃state evaluated : (model primitives).State⦄ ⦃value : (model primitives).Value⦄,
        InPlaceAt joins state (.let declaration next) →
          EvalLet (model primitives) state declaration.type declaration.value evaluated value →
            InPlaceAt joins ((model primitives).write evaluated declaration.fvarId value)
              (.let declaration next)) ∧
      ∀ ⦃state : State⦄, InPlaceAt joins state (.let declaration next) →
        InPlaceAt joins state next := by
  have setters : ∀ contracts guards,
      setsGuarded true contracts guards (.let declaration next) =
        setsGuarded true contracts (SetGuard.afterLet guards declaration.fvarId) next := by
    intro contracts guards
    rw [setsGuarded]
    split
    · exact absurd ‹_› (plain.1 _)
    · exact absurd ‹_› (plain.2.1 _ _)
    · rfl
  have facts : ∀ guards,
      guardsAfter guards declaration = SetGuard.afterLet guards declaration.fvarId := by
    intro guards
    unfold guardsAfter
    split
    · exact absurd ‹_› (plain.1 _)
    · exact absurd ‹_› (plain.2.1 _ _)
    · rfl
  have objects : ∀ constructors, constructorsAfter constructors declaration =
      constructors.filter (· != declaration.fvarId) := by
    intro constructors
    unfold constructorsAfter
    split
    · exact absurd ‹_› (plain.2.1 _ _)
    · exact absurd ‹_› (plain.2.2 _ _)
    · rfl
  have twice : ∀ {α : Type} (test : α → Bool) (list : List α),
      (list.filter test).filter test = list.filter test := fun test list => by
    simp [List.filter_filter]
  refine ⟨?_, ?_⟩
  · rintro state evaluated value ⟨⟨contracts, guards, ready, checked, all⟩, bounded, others,
      otherGuards, constructors, othersReady, otherChecked, otherAll, named⟩ evaluation
    refine ⟨⟨contracts, _, ready, ?_,
        all.afterLet (EvalLet.keepsCounted keeps.counted evaluation)⟩,
      (State.keepsConstructors_law.evalLet keeps.constructors evaluation bounded).1, others, _, _,
      othersReady, ?_, guardsAfter_hold keeps.counted otherAll evaluation,
      constructorsAfter_hold keeps bounded named evaluation⟩
    · rw [setters] at checked ⊢
      rwa [SetGuard.afterLet, SetGuard.afterLet, twice]
    · rw [deletesLive, deletesLiveWith,
        show constructorsAfterWith (DeleteReads.fields false).scalar = constructorsAfter from rfl, facts, objects] at otherChecked ⊢
      rwa [facts, objects, SetGuard.afterLet, SetGuard.afterLet, twice, twice]
  · rintro state ⟨⟨contracts, guards, ready, checked, all⟩, bounded, others, otherGuards,
      constructors, othersReady, otherChecked, otherAll, named⟩
    rw [deletesLive, deletesLiveWith,
        show constructorsAfterWith (DeleteReads.fields false).scalar = constructorsAfter from rfl, facts, objects] at otherChecked
    exact ⟨⟨contracts, _, ready, setters contracts guards ▸ checked,
        fun guard member => all guard (List.mem_filter.mp member).1⟩, bounded, others, _, _,
      othersReady, otherChecked, fun guard member => otherAll guard (List.mem_filter.mp member).1,
      fun fvarId member => named fvarId (List.mem_filter.mp member).1⟩

/-- The invariant after the definition of a join point. -/
theorem InPlaceAtWith.joinPoint {declaration : FunDecl .impure}
    (held : InPlaceAtWith fieldReads joins state (.jp declaration next)) :
    InPlaceAtWith fieldReads (joins.insert declaration) state next := by
  obtain ⟨guarded, bounded, contracts, guards, constructors, ready, checked, all, named⟩ := held
  rw [deletesLiveWith, Bool.and_eq_true] at checked
  obtain ⟨body, rest⟩ := checked
  cases declaration with
  | mk fvarId binderName params type value =>
  rw [deletesLiveFunDeclWith, Bool.and_eq_true, Bool.not_eq_true'] at body
  refine ⟨guarded.joinPoint, bounded,
    .inScope contracts guards constructors (.mk fvarId binderName params type value) :: contracts,
    guards, constructors, ⟨⟨_, ?_, guards, constructors, rfl, body.2⟩, ready.insert body.1⟩, rest, all,
    named⟩
  simp [JoinEnv.insert, DeleteContract.inScope]

/-- The invariant at the start of the body of the join point of a jump. -/
theorem InPlaceAtWith.jump {target : FVarId} {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure} {values : List Value}
    (held : InPlaceAtWith fieldReads joins state (.jmp target arguments))
    (join : joins target = some declaration)
    (evaluated : EvalArgs (model primitives) state arguments.toList values)
    (bound : bindParams (model primitives) declaration.params.toList values state = some later) :
    InPlaceAtWith fieldReads joins later declaration.value := by
  obtain ⟨guarded, bounded, contracts, guards, constructors, ready, checked, all, named⟩ := held
  rw [deletesLiveWith] at checked
  split at checked
  · rename_i contract found
    obtain ⟨rest, _, lookup, ⟨outer, outerConstructors, rfl, body⟩, restReady⟩ := ready.find found
    cases join.symm.trans lookup
    have heap := State.heap_next_of_bindParams bound
    exact ⟨guarded.jump join evaluated bound,
      (State.keepsConstructors_law.ofHeap heap.1 heap.2 bounded).1, rest, _, _, restReady, body,
      DeleteContract.inScope_hold all named checked evaluated bound⟩
  · cases checked

/-- The invariant of one arm of a `cases` at a state where the arm is selected
(`SetGuard.All.arm`). -/
theorem InPlaceAtWith.armOf {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)} {alternative : Alt .impure}
    (held : InPlaceAtWith fieldReads joins state (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)))
    (member : alternative ∈ alternatives)
    (selected :
      ∀ info code, alternative = .ctorAlt info code →
        ∃ value, state.read discriminant = some value ∧
          Value.caseTag? value state = some info.cidx)
    (learn : fieldReads = DeleteReads.tags → ∀ info code, alternative = .ctorAlt info code →
      info.cidx < SpecialTag.promise.encode → state.ConstructorAt discriminant) :
    InPlaceAtWith fieldReads joins state alternative.getCode := by
  obtain ⟨guarded, bounded, contracts, guards, constructors, ready, checked, all, named⟩ := held
  rw [deletesLiveWith, deletesLiveCasesWith, deletesLiveAltsWith] at checked
  refine ⟨guarded.arm member selected, bounded, contracts, _, _, ready,
    deletesLiveAltListWith_mem checked member, all.arm selected, ?_⟩
  cases fieldReads with
  | fields => exact named
  | tags =>
    cases alternative with
    | ctorAlt info code =>
      simp only [DeleteReads.arm]
      split
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact learn rfl _ _ rfl (by assumption)
        · exact named _ mem
      · exact named
    | _ => exact named

/-- At a represented program state a constructor branch identifies its payload. -/
theorem InPlaceAtWith.armValid {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)} {alternative : Alt .impure}
    (held : InPlaceAtWith fieldReads joins state (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)))
    (valid : state.WellFormed RuntimeLimits.lean64) (member : alternative ∈ alternatives)
    (selected : ∀ info code, alternative = .ctorAlt info code →
      ∃ value, state.read discriminant = some value ∧ value.caseTag? state = some info.cidx) :
    InPlaceAtWith fieldReads joins state alternative.getCode := by
  refine held.armOf member selected fun _ info code eq small => ?_
  obtain ⟨_, read, seen⟩ := selected info code eq
  exact State.ConstructorAt.of_tag valid read seen small

/-- The invariant of one arm of a `cases` at a state where the arm is selected
(`SetGuard.All.arm`). -/
theorem InPlaceAtWith.arm {fieldReads : Bool} {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)} {alternative : Alt .impure}
    (held : InPlaceAtWith fieldReads joins state (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)))
    (member : alternative ∈ alternatives)
    (selected :
      ∀ info code, alternative = .ctorAlt info code →
        ∃ value, state.read discriminant = some value ∧
          Value.caseTag? value state = some info.cidx) :
    InPlaceAtWith fieldReads joins state alternative.getCode := by
  exact held.armOf member selected (fun impossible => nomatch impossible)

/-- The invariant of the arm that a `cases` selects. -/
theorem InPlaceAtWith.scalarCases {cases : Cases .impure} {discriminant : Scalar} {tag : Nat}
    (held : InPlaceAtWith fieldReads joins state (.cases cases))
    (read : state.read cases.discr = some (.scalar discriminant))
    (tagged : Value.caseTag? (.scalar discriminant) state = some tag)
    (selection : selectAlt? tag cases.alts.toList = some next) : InPlaceAtWith fieldReads joins state next := by
  obtain ⟨_, _, _, ⟨alternatives⟩⟩ := cases
  obtain ⟨alternative, member, rfl, index⟩ :=
    Source.Ownership.Invariant.selectAlt?_alt selection
  refine held.armOf member (fun info code found =>
    ⟨_, read, (index info code found).symm ▸ tagged⟩) ?_
  intro _ _ _ _ _ _ found
  exact nomatch read.symm.trans found

/-- The invariant of the arm that a `cases` selects. -/
theorem InPlaceAtWith.cases {fieldReads : Bool} {cases : Cases .impure} {discriminant : Value} {tag : Nat}
    (held : InPlaceAtWith fieldReads joins state (.cases cases))
    (read : state.read cases.discr = some discriminant)
    (tagged : Value.caseTag? discriminant state = some tag)
    (selection : selectAlt? tag cases.alts.toList = some next) : InPlaceAtWith fieldReads joins state next := by
  obtain ⟨_, _, _, ⟨alternatives⟩⟩ := cases
  obtain ⟨alternative, member, rfl, index⟩ :=
    Source.Ownership.Invariant.selectAlt?_alt selection
  exact held.arm member fun info code found =>
    ⟨discriminant, read, (index info code found).symm ▸ tagged⟩

/-- A step that the deletion check passes through: the invariant after it, when it keeps the counted
objects counted and the constructors constructors. -/
private theorem DeletesAtWith.step (held : DeletesAtWith fieldReads joins state code)
    (passes : ∀ contracts guards constructors,
      deletesLiveWith fieldReads contracts guards constructors code = true →
        deletesLiveWith fieldReads contracts guards constructors next = true)
    (counted : state.KeepsCounted later) (keeps : state.KeepsConstructors later) :
    DeletesAtWith fieldReads joins later next :=
  have ⟨bounded, contracts, guards, constructors, ready, checked, all, named⟩ := held
  ⟨(keeps bounded).1, contracts, guards, constructors, ready, passes _ _ _ checked,
    all.keep counted, fun fvarId member => (named fvarId member).keep bounded counted.1 keeps⟩

/-- The invariant after an `oset`. -/
theorem InPlaceAtWith.objectSet {fvarId : FVarId} {index : Nat} {argument : Arg .impure}
    (held : InPlaceAtWith fieldReads joins state (.oset fvarId index argument next))
    (set : ObjectSet object index value state later) : InPlaceAtWith fieldReads joins later next :=
  ⟨(held.1.objectSet set).2, held.2.step (fun _ _ _ checked => by rwa [deletesLiveWith] at checked)
    (ObjectSet.keepsCounted set) (State.keepsConstructors_law.objectSet set)⟩

/-- The invariant after a `uset`. -/
theorem InPlaceAtWith.usizeSet {fvarId valueId : FVarId} {index : Nat}
    (held : InPlaceAtWith fieldReads joins state (.uset fvarId index valueId next))
    (set : USizeSet object index value state later) : InPlaceAtWith fieldReads joins later next :=
  ⟨(held.1.usizeSet set).2, held.2.step (fun _ _ _ checked => by rwa [deletesLiveWith] at checked)
    (USizeSet.keepsCounted set) (State.keepsConstructors_law.usizeSet set)⟩

/-- The invariant after an `sset`. -/
theorem InPlaceAtWith.scalarSet {byteOrder : ByteOrder} {fvarId valueId : FVarId}
    {index offset : Nat} {type : Expr}
    (held : InPlaceAtWith fieldReads joins state (.sset fvarId index offset valueId type next))
    (set : ScalarSet byteOrder object index offset value type state later) :
    InPlaceAtWith fieldReads joins later next :=
  ⟨(held.1.scalarSet set).2, held.2.step (fun _ _ _ checked => by rwa [deletesLiveWith] at checked)
    (ScalarSet.keepsCounted set) (State.keepsConstructors_law.scalarSet set)⟩

/-- The invariant after a `setTag`. -/
theorem InPlaceAtWith.setTag {fvarId : FVarId} {tag : Nat}
    (held : InPlaceAtWith fieldReads joins state (.setTag fvarId tag next))
    (set : SetTag object tag state later) : InPlaceAtWith fieldReads joins later next :=
  ⟨(held.1.setTag set).2, held.2.step (fun _ _ _ checked => by rwa [deletesLiveWith] at checked)
    (SetTag.keepsCounted set) (State.keepsConstructors_law.setTag set)⟩

/-- The invariant after an increment. -/
theorem InPlaceAtWith.increment {fvarId : FVarId} {count : Nat} {check persistent : Bool}
    (held : InPlaceAtWith fieldReads joins state (.inc fvarId count check persistent next))
    (step : Increment value count check persistent state later) : InPlaceAtWith fieldReads joins later next :=
  ⟨held.1.increment step, held.2.step (fun _ _ _ checked => by rwa [deletesLiveWith] at checked)
    (Increment.keepsCounted step) (Increment.keeps State.keepsConstructors_law.refl
      State.keepsConstructors_law.references step)⟩

/-- The invariant after a decrement. -/
theorem InPlaceAtWith.decrement {fvarId : FVarId} {count steps : Nat}
    {check checked persistent frozen : Bool} {objects fields : Option Nat}
    (held : InPlaceAtWith fieldReads joins state (.dec fvarId count check persistent objects next))
    (keeps : primitives.KeepsInPlace)
    (step : primitives.decrement value steps checked frozen fields state later) :
    InPlaceAtWith fieldReads joins later next :=
  ⟨held.1.decrement keeps.counted step,
    held.2.step (fun _ _ _ checked => by rwa [deletesLiveWith] at checked)
      (keeps.counted.decrement step) (keeps.constructors.decrement step)⟩

/-- The invariant after a deletion. -/
theorem InPlaceAtWith.delete {fvarId : FVarId} (held : InPlaceAtWith fieldReads joins state (.del fvarId next))
    (keeps : primitives.KeepsInPlace) (step : primitives.delete value state later) :
    InPlaceAtWith fieldReads joins later next :=
  ⟨held.1.delete keeps.counted step,
    held.2.step (fun _ _ _ checked => by
        rw [deletesLiveWith, Bool.and_eq_true] at checked
        exact checked.2)
      (keeps.counted.delete step) (keeps.constructors.delete step)⟩

/-- **A deletion acts on a live constructor**: every object that `x` names at a `del x` under the
invariant is counted and a constructor. -/
theorem InPlaceAtWith.live {fvarId : FVarId} (held : InPlaceAtWith fieldReads joins state (.del fvarId next)) :
    DeleteLive fvarId state := by
  obtain ⟨_, _, _, _, _, _, checked, all, named⟩ := held
  rw [deletesLiveWith, Bool.and_eq_true, Bool.and_eq_true] at checked
  exact (all.counted checked.1.1).deleteLive (named fvarId (List.contains_iff_mem.mp checked.1.2))

/-! ### The original projection policy -/

@[inherit_doc InPlaceAtWith.letStep]
theorem InPlaceAt.letStep {declaration : LetDecl .impure}
    (held : InPlaceAt joins state (.let declaration next)) (keeps : primitives.KeepsInPlace)
    (evaluation :
      EvalLet (model primitives) state declaration.type declaration.value evaluated value) :
    InPlaceAt joins ((model primitives).write evaluated declaration.fvarId value) next :=
  InPlaceAtWith.letStep (fieldReads := false) held keeps evaluation

@[inherit_doc InPlaceAtWith.joinPoint]
theorem InPlaceAt.joinPoint {declaration : FunDecl .impure}
    (held : InPlaceAt joins state (.jp declaration next)) :
    InPlaceAt (joins.insert declaration) state next :=
  InPlaceAtWith.joinPoint (fieldReads := false) held

@[inherit_doc InPlaceAtWith.jump]
theorem InPlaceAt.jump {target : FVarId} {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure} {values : List Value}
    (held : InPlaceAt joins state (.jmp target arguments))
    (join : joins target = some declaration)
    (evaluated : EvalArgs (model primitives) state arguments.toList values)
    (bound : bindParams (model primitives) declaration.params.toList values state = some later) :
    InPlaceAt joins later declaration.value :=
  InPlaceAtWith.jump (fieldReads := false) held join evaluated bound

@[inherit_doc InPlaceAtWith.arm]
theorem InPlaceAt.arm {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)} {alternative : Alt .impure}
    (held : InPlaceAt joins state (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)))
    (member : alternative ∈ alternatives)
    (selected :
      ∀ info code, alternative = .ctorAlt info code →
        ∃ value, state.read discriminant = some value ∧
          Value.caseTag? value state = some info.cidx) :
    InPlaceAt joins state alternative.getCode :=
  InPlaceAtWith.arm (fieldReads := false) held member selected

@[inherit_doc InPlaceAtWith.cases]
theorem InPlaceAt.cases {cases : Cases .impure} {discriminant : Value} {tag : Nat}
    (held : InPlaceAt joins state (.cases cases))
    (read : state.read cases.discr = some discriminant)
    (tagged : Value.caseTag? discriminant state = some tag)
    (selection : selectAlt? tag cases.alts.toList = some next) : InPlaceAt joins state next :=
  InPlaceAtWith.cases (fieldReads := false) held read tagged selection

@[inherit_doc InPlaceAtWith.objectSet]
theorem InPlaceAt.objectSet {fvarId : FVarId} {index : Nat} {argument : Arg .impure}
    (held : InPlaceAt joins state (.oset fvarId index argument next))
    (set : ObjectSet object index value state later) : InPlaceAt joins later next :=
  InPlaceAtWith.objectSet (fieldReads := false) held set

@[inherit_doc InPlaceAtWith.usizeSet]
theorem InPlaceAt.usizeSet {fvarId valueId : FVarId} {index : Nat}
    (held : InPlaceAt joins state (.uset fvarId index valueId next))
    (set : USizeSet object index value state later) : InPlaceAt joins later next :=
  InPlaceAtWith.usizeSet (fieldReads := false) held set

@[inherit_doc InPlaceAtWith.scalarSet]
theorem InPlaceAt.scalarSet {byteOrder : ByteOrder} {fvarId valueId : FVarId}
    {index offset : Nat} {type : Expr}
    (held : InPlaceAt joins state (.sset fvarId index offset valueId type next))
    (set : ScalarSet byteOrder object index offset value type state later) :
    InPlaceAt joins later next :=
  InPlaceAtWith.scalarSet (fieldReads := false) held set

@[inherit_doc InPlaceAtWith.setTag]
theorem InPlaceAt.setTag {fvarId : FVarId} {tag : Nat}
    (held : InPlaceAt joins state (.setTag fvarId tag next))
    (set : SetTag object tag state later) : InPlaceAt joins later next :=
  InPlaceAtWith.setTag (fieldReads := false) held set

@[inherit_doc InPlaceAtWith.increment]
theorem InPlaceAt.increment {fvarId : FVarId} {count : Nat} {check persistent : Bool}
    (held : InPlaceAt joins state (.inc fvarId count check persistent next))
    (step : Increment value count check persistent state later) : InPlaceAt joins later next :=
  InPlaceAtWith.increment (fieldReads := false) held step

@[inherit_doc InPlaceAtWith.decrement]
theorem InPlaceAt.decrement {fvarId : FVarId} {count steps : Nat}
    {check checked persistent frozen : Bool} {objects fields : Option Nat}
    (held : InPlaceAt joins state (.dec fvarId count check persistent objects next))
    (keeps : primitives.KeepsInPlace)
    (step : primitives.decrement value steps checked frozen fields state later) :
    InPlaceAt joins later next :=
  InPlaceAtWith.decrement (fieldReads := false) held keeps step

@[inherit_doc InPlaceAtWith.delete]
theorem InPlaceAt.delete {fvarId : FVarId} (held : InPlaceAt joins state (.del fvarId next))
    (keeps : primitives.KeepsInPlace) (step : primitives.delete value state later) :
    InPlaceAt joins later next :=
  InPlaceAtWith.delete (fieldReads := false) held keeps step

@[inherit_doc InPlaceAtWith.live]
theorem InPlaceAt.live {fvarId : FVarId} (held : InPlaceAt joins state (.del fvarId next)) :
    DeleteLive fvarId state :=
  InPlaceAtWith.live (fieldReads := false) held


/-! ### The check of a module -/

/-- `contract.IsEmpty`: the contract asks nothing of a jump and has no fact. -/
def DeleteContract.IsEmpty (contract : DeleteContract) : Prop :=
  contract.deleted = [] ∧ contract.guards = [] ∧ contract.constructors = []

mutual
/-- **Code without a `del` passes the deletion check when it passes the setter check**, at all
facts and under contracts without facts for the same join points: the deletion check then asks only
that the names of the join points are new and that the jumps have contracts, as the setter check
does. -/
theorem deletesLive_of_setsGuarded {calls : Bool} :
    ∀ {contracts : List JoinContract} {facts guards : List SetGuard}
      {empty : List DeleteContract} {constructors : List FVarId} (code : Code .impure),
      setsGuarded calls contracts facts code = true → deletedIds code = [] →
        empty.map (·.name) = contracts.map (·.name) → (∀ contract ∈ empty, contract.IsEmpty) →
          deletesLive empty guards constructors code = true
  | _, _, _, _, _, .let declaration next, checked, free, names, nothing => by
      rw [setsGuarded] at checked
      rw [deletedIds] at free
      rw [deletesLive, deletesLiveWith]
      split at checked <;> exact deletesLive_of_setsGuarded next checked free names nothing
  | _, _, _, _, _, .fun .., _, _, _, _ => by simp only [deletesLive, deletesLiveWith]
  | _, _, guards, empty, constructors, .jp declaration next, checked, free, names, nothing => by
      rw [setsGuarded, Bool.and_eq_true] at checked
      rw [deletedIds, List.append_eq_nil_iff] at free
      rw [deletesLive, deletesLiveWith, Bool.and_eq_true]
      refine ⟨deletesLiveFunDecl_of_setsGuarded declaration checked.1 free.1 names nothing,
        deletesLive_of_setsGuarded next checked.2 free.2 ?_ fun contract member => ?_⟩
      · rw [List.map_cons, List.map_cons, names]
        rfl
      · rcases List.mem_cons.mp member with rfl | member
        · cases declaration with
          | mk _ _ _ _ body =>
            have nil : deletedIds body = [] := by simpa only [deletedIdsFunDecl] using free.1
            have none : empty.flatMap DeleteContract.constructors = [] :=
              List.flatMap_eq_nil_iff.mpr fun c hc => (nothing c hc).2.2
            simp [DeleteContract.IsEmpty, DeleteContract.inScope, FunDecl.value, nil, none]
        · exact nothing contract member
  | contracts, _, _, empty, _, .jmp target arguments, checked, _, names, nothing => by
      rw [setsGuarded] at checked
      rw [deletesLive, deletesLiveWith]
      split
      · rename_i contract found
        have ⟨deleted, guards, constructors⟩ := nothing contract (List.mem_of_find?_eq_some found)
        simp [DeleteContract.ready, deleted, guards, constructors]
      · rename_i absent
        have same : contracts.find? (·.name == target) = none := by
          rw [List.find?_eq_none] at absent ⊢
          intro contract member
          obtain ⟨other, otherMember, equal⟩ :=
            List.mem_map.mp (names ▸ List.mem_map_of_mem (f := JoinContract.name) member)
          rw [← equal]
          exact absent other otherMember
        rw [same] at checked
        exact checked
  | _, _, _, _, _, .cases ⟨_, _, _, alternatives⟩, checked, free, names, nothing => by
      rw [setsGuarded, setsGuardedCases] at checked
      rw [deletedIds, deletedIdsCases] at free
      rw [deletesLive, deletesLiveWith, deletesLiveCasesWith]
      exact deletesLiveAlts_of_setsGuarded alternatives checked free names nothing
  | _, _, _, _, _, .return _, _, _, _, _ => by rw [deletesLive, deletesLiveWith]
  | _, _, _, _, _, .unreach _, _, _, _, _ => by rw [deletesLive, deletesLiveWith]
  | _, _, _, _, _, .oset _ _ _ next _, checked, free, names, nothing
  | _, _, _, _, _, .uset _ _ _ next _, checked, free, names, nothing
  | _, _, _, _, _, .sset _ _ _ _ _ next _, checked, free, names, nothing
  | _, _, _, _, _, .setTag _ _ next _, checked, free, names, nothing => by
      rw [setsGuarded, Bool.and_eq_true] at checked
      rw [deletedIds] at free
      rw [deletesLive, deletesLiveWith]
      exact deletesLive_of_setsGuarded next checked.2 free names nothing
  | _, _, _, _, _, .inc _ _ _ _ next _, checked, free, names, nothing
  | _, _, _, _, _, .dec _ _ _ _ _ next _, checked, free, names, nothing => by
      rw [setsGuarded] at checked
      rw [deletedIds] at free
      rw [deletesLive, deletesLiveWith]
      exact deletesLive_of_setsGuarded next checked free names nothing
  | _, _, _, _, _, .del _ _ _, _, free, _, _ => by simp [deletedIds] at free
  termination_by structural _ _ _ _ _ code => code

/-- `deletesLive_of_setsGuarded` for the body of a join point. -/
theorem deletesLiveFunDecl_of_setsGuarded {calls : Bool} :
    ∀ {contracts : List JoinContract} {facts guards : List SetGuard}
      {empty : List DeleteContract} {constructors : List FVarId}
      (declaration : FunDecl .impure),
      setsGuardedFunDecl calls contracts facts declaration = true →
        deletedIdsFunDecl declaration = [] → empty.map (·.name) = contracts.map (·.name) →
          (∀ contract ∈ empty, contract.IsEmpty) →
            deletesLiveFunDecl empty guards constructors declaration = true
  | contracts, _, _, empty, _, .mk fvarId _ _ _ body, checked, free, names, nothing => by
      rw [setsGuardedFunDecl, Bool.and_eq_true] at checked
      rw [deletedIdsFunDecl] at free
      rw [deletesLiveFunDecl, deletesLiveFunDeclWith, Bool.and_eq_true]
      have same : empty.any (·.name == fvarId) = contracts.any (·.name == fvarId) := by
        have mapped := congrArg (·.any (· == fvarId)) names
        simpa only [List.any_map, Function.comp_def] using mapped
      exact ⟨same ▸ checked.1, deletesLive_of_setsGuarded body checked.2 free names nothing⟩
  termination_by structural _ _ _ _ _ declaration => declaration

/-- `deletesLive_of_setsGuarded` for every alternative in an array. -/
theorem deletesLiveAlts_of_setsGuarded {calls : Bool} :
    ∀ {contracts : List JoinContract} {facts guards : List SetGuard}
      {empty : List DeleteContract} {constructors : List FVarId} {discriminant : FVarId}
      (alternatives : Array (Alt .impure)),
      setsGuardedAlts calls contracts facts discriminant alternatives = true →
        deletedIdsAlts alternatives = [] → empty.map (·.name) = contracts.map (·.name) →
          (∀ contract ∈ empty, contract.IsEmpty) →
            deletesLiveAlts empty guards constructors discriminant alternatives = true
  | _, _, _, _, _, _, ⟨alternatives⟩, checked, free, names, nothing => by
      rw [setsGuardedAlts] at checked
      rw [deletedIdsAlts] at free
      rw [deletesLiveAlts, deletesLiveAltsWith]
      exact deletesLiveAltList_of_setsGuarded alternatives checked free names nothing
  termination_by structural _ _ _ _ _ _ alternatives => alternatives

/-- `deletesLive_of_setsGuarded` for every alternative in a list. -/
theorem deletesLiveAltList_of_setsGuarded {calls : Bool} :
    ∀ {contracts : List JoinContract} {facts guards : List SetGuard}
      {empty : List DeleteContract} {constructors : List FVarId} {discriminant : FVarId}
      (alternatives : List (Alt .impure)),
      setsGuardedAltList calls contracts facts discriminant alternatives = true →
        deletedIdsAltList alternatives = [] → empty.map (·.name) = contracts.map (·.name) →
          (∀ contract ∈ empty, contract.IsEmpty) →
            deletesLiveAltList empty guards constructors discriminant alternatives = true
  | _, _, _, _, _, _, [], _, _, _, _ => by rw [deletesLiveAltList, deletesLiveAltListWith]
  | _, _, _, _, _, _, .alt _ _ code _ :: alternatives, checked, free, names, nothing
  | _, _, _, _, _, _, .ctorAlt _ code _ :: alternatives, checked, free, names, nothing
  | _, _, _, _, _, _, .default code :: alternatives, checked, free, names, nothing => by
      simp only [setsGuardedAltList, setsGuardedAlt, Bool.and_eq_true] at checked
      simp only [deletedIdsAltList, deletedIdsAlt, List.append_eq_nil_iff] at free
      simp only [deletesLiveAltList, deletesLiveAltListWith, deletesLiveAltWith, Bool.and_eq_true]
      exact ⟨deletesLive_of_setsGuarded code checked.1 free.1 names nothing,
        deletesLiveAltList_of_setsGuarded alternatives checked.2 free.2 names nothing⟩
  termination_by structural _ _ _ _ _ _ alternatives => alternatives
end

end ByteComparisons

/-- `declsInPlace P`: every body of `P` passes the setter check, calls included, and the deletion
check. One kernel evaluation decides it. -/
def declsInPlace (P : List (Decl .impure)) : Bool :=
  declsGuarded true P && P.all fun d => match d.value with
    | .code body => deletesLive [] [] [] body
    | _ => true

/-- The module check with optional constructor facts from scalar and machine-word reads. -/
def declsInPlaceWith (fieldReads : DeleteReads) (P : List (Decl .impure)) : Bool :=
  declsGuarded true P && P.all fun d => match d.value with
    | .code body => deletesLiveWith fieldReads [] [] [] body
    | _ => true

/-- **The invariant at the entry of a body**: every body of a module that passes `declsInPlace`
satisfies it at every state whose objects are below the heap frontier. -/
theorem InPlaceAtWith.entry {P : List (Decl .impure)} (checked : declsInPlaceWith fieldReads P = true)
    {d : Decl .impure} (member : d ∈ P) {body : Code .impure} (value : d.value = .code body)
    {state : State} (bounded : state.HeapBelowNext) : InPlaceAtWith fieldReads .empty state body := by
  rw [declsInPlaceWith, Bool.and_eq_true] at checked
  have passed := List.all_eq_true.mp checked.2 d member
  rw [value] at passed
  exact ⟨⟨[], [], trivial, setsGuarded_of_declsGuarded checked.1 d member body value, nofun⟩,
    bounded, [], [], [], trivial, passed, nofun, nofun⟩

/-- **The invariant at the entry of a body**: every body of a module that passes `declsInPlace`
satisfies it at every state whose objects are below the heap frontier. -/
theorem InPlaceAt.entry {P : List (Decl .impure)} (checked : declsInPlace P = true)
    {d : Decl .impure} (member : d ∈ P) {body : Code .impure} (value : d.value = .code body)
    {state : State} (bounded : state.HeapBelowNext) : InPlaceAt .empty state body := by
  rw [declsInPlace, Bool.and_eq_true] at checked
  have passed := List.all_eq_true.mp checked.2 d member
  rw [value] at passed
  exact ⟨⟨[], [], trivial, setsGuarded_of_declsGuarded checked.1 d member body value, nofun⟩,
    bounded, [], [], [], trivial, passed, nofun, nofun⟩

/-- **A module without a `del` passes `declsInPlace` when it passes the setter check.** -/
theorem declsInPlace_of_declsGuarded {P : List (Decl .impure)}
    (checked : declsGuarded true P = true)
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → deletedIds body = []) :
    declsInPlace P = true := by
  rw [declsInPlace, checked, Bool.true_and, List.all_eq_true]
  intro d member
  split
  · rename_i body value
    exact deletesLive_of_setsGuarded body
      (setsGuarded_of_declsGuarded checked d member body value) (free d member body value) rfl
      nofun
  · rfl

end CertiLean.Runtime
