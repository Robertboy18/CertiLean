/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Data.IsSharedLet
import CertiLean.Simulation.Concrete.Data.ScalarProjLet
import CertiLean.Simulation.Concrete.Heap.Delete
import CertiLean.Simulation.Concrete.SelfTail.Bind
import CertiLean.Source.Ownership.ReuseArms

/-!
# The deletion fact at the entry of a `resetjp`

Lean's reset expansion puts `del t` only in the body of the join point `resetjp t f`, which the
`isShared` switch that `resetSwitchOf?` reads enters with `t` bound to the reset object (an
exclusive object, `f = 0`) or to `◾` (a shared one, `f = 1`).

* `Exec.resetSwitch_deleteLive`: in the counted model, every run of such a switch from a state in
  which the reset object is a constructor outside the reuse cells enters the body of the join point
  at a state where `DeleteLive t` holds: `t` names the exclusive constructor, or no heap object.

* `RelOutside.deleteObject`: a counted deletion keeps the relation `RelOutside` that the mixed
  arms of the switch give at the entry of the join point (`Exec.resetSwitch_mixed`): it erases at
  most one counted object and changes no local and not the next address.
* `Exec.delete_relOutside`: from states related by `RelOutside`, a counted run of `del x; next`
  in the model with concrete reference effects and a logical run of it in `logicalModel`, whose
  deletion is ghost, are runs of `next` from states related by `RelOutside` again.
* `DeleteLive.of_bindParams`: binding the values of the arguments of a jump to parameters with
  distinct names gives `DeleteLive p` for every parameter `p` whose argument is `◾` or a local `y`
  with `DeleteLive y` (`EvalArgs.exists_mem_zip`: each argument evaluates to the value paired with
  its parameter). This is the entry fact of a join body that deletes its parameter, from the
  arguments of the jump.
* `DeleteLive.referenceDecrement`, `DeleteLive.decrementNonfinal`, `DeleteLive.synchronousRelease`:
  every concrete decrement keeps `DeleteLive`. A release lowers counts that stay counted
  (`DeleteLive.replaceReferences`), stores `◾` into constructor fields
  (`DeleteLive.replaceObjectField`) and erases objects (`DeleteLive.eraseObject`), and
  `DeleteLive` asks nothing of an erased object. So the fact passes every counted `dec` step
  between the `isShared` switch and the jump into the join point.
* `ExclusiveLive.of_isShared`: after `let c := isShared x` from a state where `x` names
  constructors, `ExclusiveLive x` holds wherever `c` reads `0`, the answer for a count of exactly
  `1` (`RefCount.eq_singleThreaded_one_of_sharedFlag_eq_zero`): every object that `x` names is a
  constructor of single-threaded count `1`. It gives `DeleteLive x` (`ExclusiveLive.deleteLive`,
  `DeleteLive.of_isShared`). This is the fact of the exclusive arm of the switch, which jumps into
  the join point with `x` and reuses the object of `x`.
* `resetSwitchOf?_fast_selection`: in the switch that `resetSwitchOf?` reads, only the tag `0`
  selects the fast arm, the one that `releasedFields` parses: the slow arm, which `maskedFields`
  parses, is another code (`releasedFields_maskedFields_disjoint`).
* `resetSwitchOf?_shape`: that switch is `let c := isShared x` (`x` and `c` distinct) followed by a
  two-arm `cases c` that the case emitter optimizes to a C `if`.
* `resetSwitchOf?_arms`: every alternative of that `cases` is the fast arm, which `releasedFields`
  parses and only the tag `0` selects, or the slow arm, which `maskedFields` parses and only the
  tag `1` selects.
* `releasedFields_induction`, `maskedFields_induction`: a property of codes holds for every arm
  that `releasedFields` (`maskedFields`) parses when the final jump (`dec x` and the final jump) has
  it and every `let u := oproj[i] x; dec u` (`inc z`) in front keeps it; along the slow arm the
  property may also read the list of incremented variables that `maskedFields` returns.
* `DecrementReady.of_coversExcept`: a local that names an object in front of the roots of a
  `State.CoversExcept` state is ready for its final `dec` outside the reuse cells, when the roots
  own the counted cells, the heap lies below its frontier and cascades, and the objects outside
  the cells have present children; this is the field that the fast arm projects from the reuse
  cell, whose count `1` covers the projection but not also the field of the cell.
* `LocatedEntryRelation.countedIsSharedIfRecursive`: `let c := isShared x`, then an optimized `if`
  on `c`, has a counted simulation from every state where `x` names constructors, when each arm
  has one at a fact that gives `ExclusiveLive x` to the arm that only the byte `0` selects and the
  byte of `c` that selects the arm.
* `LocatedEntryRelation.countedReleasedPairRecursive`: one field that the fast arm releases,
  `let u := oproj[i] x; dec u`, has a counted simulation at every fact that makes the field ready
  for the final `dec` of `u` outside a list of reuse cells, when the code after it has one at
  every fact that the decrement reaches.
* `LocatedEntryRelation.countedReleasedFieldsRecursive`: every fast arm that `releasedFields`
  parses has a counted simulation under lexical entries anchored at any root, at a fact of each of
  its codes, when its final jump has one and each released field meets the premises of
  `countedReleasedPairRecursive` (`releasedFields_induction`).
* `LocatedEntryRelation.countedMaskedFieldsRecursive`: every slow arm `(inc z)*; dec x; jmp j ◾ c`
  that `maskedFields` parses has a counted simulation from one unit of headroom more per `inc`, under
  lexical entries anchored at any root, when its final jump has one, each `inc` reaches the fact of
  the code after it and the `dec x` is ready (`maskedFields_induction`).
* `LocatedEntryRelation.countedResetSwitchRecursive`: every switch that `resetSwitchOf?` reads has
  a counted simulation under lexical entries anchored at any root, from every state where `x`
  names constructors, when every fast arm has one at the fact that the observation reaches and
  `ExclusiveLive x`, and every slow arm has one at that fact where `c` reads `1`
  (`countedIsSharedIfRecursive` on the two arms; neither arm declares a join point).

The results hold for every program whose join point `resetSwitchOf?` reads, for every `del` from
states related by `RelOutside`, and for every jump and join point.
-/

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership CertiLean.Runtime

/-- In the counted model with the join point `decl` among the join points, a run of the `isShared`
switch that `resetSwitchOf?` reads off the continuation of `decl`, from a state in which `x` holds
the token `.heap cell` of a constructor below `next` and outside the reuse cells `cells` (which the
other roots `roots` own), with the hypotheses of `Exec.resetSwitch_exclusive`, enters the body of
`decl` at a state where `DeleteLive t` holds for the token parameter `t`: an exclusive object is
still at `cell` with count 1 and its constructor payload when the fast arm jumps with `t` bound to
`.heap cell`, and the slow arm binds `t` to `◾`, which names no heap object. -/
theorem Exec.resetSwitch_deleteLive {primitives : Primitives} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : ResetSwitch} {state : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {cells : List Address} {roots kept dropped : List Value}
    {cell : Address} {object : HeapObject} {objectFields : List Value}
    {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (hswitch : resetSwitchOf? fuel decl next = some sw)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) state
      next result)
    (hnames : ∀ p ∈ sw.released, p.1.name ≠ sw.origin.name ∧ p.1.name ≠ sw.check.name)
    (hx : state.read sw.origin = some (.heap cell))
    (hcovers : state.CoversExcept cells (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hcells : state.CellsOwnedBy cells roots)
    (hlookup : state.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept)) (hfresh : cell ∉ cells) :
    ∃ atEntry : Runtime.State,
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) atEntry
        decl.value result ∧
      DeleteLive sw.token atEntry := by
  cases hexclusive : object.header.references.isExclusive
  · obtain ⟨atJump, atEntry, hbind, hbody, -⟩ :=
      Exec.resetSwitch_jump hswitch hexec hnames hx hlookup
    simp only [hexclusive, Bool.false_eq_true, ↓reduceIte] at hbind
    obtain rfl := Option.some.inj ((bindParams_of_resetSwitchOf?
      (rt := Runtime.model primitives.withConcreteReferenceEffects) hswitch .erased
      (.scalar (.uint8 1)) atJump).symm.trans hbind)
    refine ⟨_, hbody, fun hread _ => ?_⟩
    change ((atJump.write sw.token .erased).write sw.flag (.scalar (.uint8 1))).read sw.token =
      _ at hread
    rw [State.read_write, State.read_write] at hread
    by_cases hname : sw.token.name = sw.flag.name
    · rw [ite_eq_left hname] at hread
      cases hread
    · rw [ite_eq_right hname, ite_eq_left rfl] at hread
      cases hread
  · obtain ⟨atJump, -, -, -, hheap, -, -, -, atEntry, hbind, hbody⟩ :=
      Exec.resetSwitch_exclusive hswitch hexec hnames hx hcovers hbelow hcells hlookup hpayload
        (RefCount.eq_of_isExclusive hexclusive) hdropped hfields hfresh
    obtain rfl := Option.some.inj ((bindParams_of_resetSwitchOf?
      (rt := Runtime.model primitives.withConcreteReferenceEffects) hswitch (.heap cell)
      (.scalar (.uint8 0)) atJump).symm.trans hbind)
    refine ⟨_, hbody, fun hread hlookup' => ?_⟩
    change ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))).read
      sw.token = _ at hread
    rw [State.read_write, State.read_write] at hread
    by_cases hname : sw.token.name = sw.flag.name
    · rw [ite_eq_left hname] at hread
      cases hread
    · rw [ite_eq_right hname, ite_eq_left rfl] at hread
      cases hread
      change atJump.heap cell = _ at hlookup'
      obtain rfl := Option.some.inj (hheap.symm.trans hlookup')
      refine ⟨fun h => ?_, _, _, _, hpayload⟩
      rw [RefCount.eq_of_isExclusive hexclusive] at h
      cases h

end CertiLean

namespace CertiLean.Source.Ownership.Invariant

open Lean CertiLean.Runtime

/-- A counted deletion keeps `RelOutside dead logical`: `DeleteObject` erases at most one counted
object and changes no local and not the next address, so every counted object left is still, up
to its count, the logical object at its address. -/
theorem RelOutside.deleteObject {dead : List Name} {logical counted counted' : Runtime.State}
    {value : Value} (hrel : RelOutside dead logical counted)
    (hdelete : DeleteObject value counted counted') : RelOutside dead logical counted' := by
  cases hdelete with
  | tagged => exact hrel
  | scalar => exact hrel
  | heap _ =>
    refine ⟨fun candidate object hcandidate => ?_, hrel.read, hrel.next⟩
    simp only [State.eraseObject, Heap.erase] at hcandidate
    split at hcandidate
    · cases hcandidate
    · exact hrel.objects candidate object hcandidate

end CertiLean.Source.Ownership.Invariant

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership Source.Ownership.Invariant CertiLean.Runtime

/-- `del x; next` from states related outside the names `dead`, such as those at the entry of a
`resetjp` after mixed arms (`Exec.resetSwitch_mixed`): a counted run in the model with concrete
reference effects deletes by `DeleteObject` and a logical run in `logicalModel` keeps its state
(the deletion is ghost), so both continue with runs of `next`, from states related by
`RelOutside dead` (`RelOutside.deleteObject`). -/
theorem Exec.delete_relOutside {primitives logicalPrimitives : Primitives}
    {joins logicalJoins : JoinEnv} {x : FVarId} {next : Code .impure} {dead : List Name}
    {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    (hrel : RelOutside dead logical counted)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
      (.del x next) result)
    (hlogical : Exec (logicalModel logicalPrimitives) logicalJoins logical (.del x next)
      logicalResult) :
    ∃ counted' : Runtime.State,
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted' next result ∧
      Exec (logicalModel logicalPrimitives) logicalJoins logical next logicalResult ∧
      RelOutside dead logical counted' := by
  obtain ⟨_, counted', _, hdelete, hnext⟩ := (Exec.delete_iff _ _ _ _ _ _).mp hexec
  obtain ⟨_, logical', _, hghost, hlogicalNext⟩ := (Exec.delete_iff _ _ _ _ _ _).mp hlogical
  change logical' = logical at hghost
  subst hghost
  exact ⟨counted', hnext, hlogicalNext, hrel.deleteObject hdelete⟩

end CertiLean

namespace CertiLean

open Lean Lean.Compiler.LCNF

/-- Every argument paired with a parameter evaluates to the value paired with that parameter. -/
theorem EvalArgs.exists_mem_zip {rt : RuntimeModel} {state : rt.State}
    {arguments : List (Arg .impure)} {values : List rt.Value}
    (evaluated : EvalArgs rt state arguments values) :
    ∀ {parameters : List (Param .impure)} {parameter : Param .impure} {argument : Arg .impure},
      (parameter, argument) ∈ parameters.zip arguments →
        ∃ value, (parameter, value) ∈ parameters.zip values ∧ EvalArg rt state argument value := by
  induction evaluated with
  | nil =>
      intro parameters _ _ member
      simp at member
  | cons first _ rest =>
      intro parameters parameter argument member
      cases parameters with
      | nil => simp at member
      | cons head parameters =>
          rw [List.zip_cons_cons, List.mem_cons] at member
          rcases member with same | member
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
            exact ⟨_, by rw [List.zip_cons_cons]; exact List.mem_cons_self, first⟩
          · obtain ⟨value, zipped, found⟩ := rest member
            exact ⟨value, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ zipped, found⟩

end CertiLean

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- Binding the values of the arguments `arguments` to parameters with distinct names gives
`DeleteLive parameter` for a parameter whose argument is `◾` or a local `y` with `DeleteLive y`:
the parameter reads the value of its argument (`EvalArgs.exists_mem_zip`,
`bindParams_read_of_mem_zip`), `◾` is no heap value, and binding keeps the heap. -/
theorem DeleteLive.of_bindParams {primitives : Primitives} {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)} {values : List Value} {state bound : State}
    {parameter : Param .impure} {argument : Arg .impure}
    (distinct : (parameters.map fun parameter => parameter.fvarId.name).Nodup)
    (evaluated : EvalArgs (model primitives) state arguments values)
    (binding : bindParams (model primitives) parameters values state = some bound)
    (member : (parameter, argument) ∈ parameters.zip arguments)
    (live : ∀ {fvarId : FVarId}, argument = .fvar fvarId → DeleteLive fvarId state) :
    DeleteLive parameter.fvarId bound := by
  intro address object read lookup
  obtain ⟨value, zipped, found⟩ := evaluated.exists_mem_zip member
  rw [CompCert.V318.Concrete.Runtime.bindParams_read_of_mem_zip distinct binding zipped] at read
  obtain rfl := Option.some.inj read
  rw [(State.heap_next_of_bindParams binding).1] at lookup
  cases argument with
  | erased => cases found.erased_value
  | fvar fvarId => exact live rfl found.fvar_read lookup
  | type _ impure => cases impure

/-- `DeleteLive` passes to a state with the same value of the local in which every present object
comes from an object at the same address before, and keeps its counted header and its
constructor payload. -/
theorem DeleteLive.of_heap {objectId : FVarId} {state state' : State}
    (live : DeleteLive objectId state) (read : state'.read objectId = state.read objectId)
    (heap :
      ∀ {address : Address} {object' : HeapObject}, state'.heap address = some object' →
        ∃ object, state.heap address = some object ∧
          (object.header.references ≠ .uncounted → object'.header.references ≠ .uncounted) ∧
          ∀ {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8},
            object.payload = .constructor objectFields usizeFields scalarBytes →
              ∃ objectFields' usizeFields' scalarBytes',
                object'.payload = .constructor objectFields' usizeFields' scalarBytes') :
    DeleteLive objectId state' := by
  intro address object' found lookup
  obtain ⟨object, before, counted, payload⟩ := heap lookup
  obtain ⟨notUncounted, _, _, _, constructor⟩ := live (read.symm.trans found) before
  exact ⟨counted notUncounted, payload constructor⟩

/-- Erasing an object keeps `DeleteLive`. -/
theorem DeleteLive.eraseObject {objectId : FVarId} {state : State}
    (live : DeleteLive objectId state) (address : Address) :
    DeleteLive objectId (state.eraseObject address) := by
  refine live.of_heap (state' := state.eraseObject address) rfl fun {candidate object'} found => ?_
  by_cases same : candidate = address
  · simp [State.eraseObject, Heap.erase, same] at found
  · simp only [State.eraseObject, Heap.erase, same, ite_false] at found
    exact ⟨object', found, id, fun constructor => ⟨_, _, _, constructor⟩⟩

/-- Replacing the count of an object by the one that `RefCount.decrementNonfinal` gives keeps
`DeleteLive`: an `uncounted` count stays `uncounted`, and no other count becomes it. -/
theorem DeleteLive.replaceReferences {objectId : FVarId} {state : State} {address : Address}
    {object : HeapObject} {references : RefCount} (live : DeleteLive objectId state)
    (lookup : state.heap address = some object)
    (decrement : object.header.references.decrementNonfinal = some references) :
    DeleteLive objectId (state.replaceObject address (object.withReferences references)) := by
  refine live.of_heap (State.replaceObject_read _ _ _ _) fun {candidate object'} found => ?_
  by_cases same : candidate = address
  · subst same
    simp only [State.replaceObject, Heap.insert, ite_true, Option.some.injEq] at found
    subst found
    refine ⟨object, lookup, fun counted uncounted => counted ?_,
      fun constructor => ⟨_, _, _, constructor⟩⟩
    change references = .uncounted at uncounted
    subst uncounted
    rcases hreferences : object.header.references with _ | (_ | _ | _) | (_ | _ | _) | _ <;>
      simp_all [RefCount.decrementNonfinal]
  · simp only [State.replaceObject, Heap.insert, same, ite_false] at found
    exact ⟨object', found, id, fun constructor => ⟨_, _, _, constructor⟩⟩

/-- Storing into an object field keeps `DeleteLive`: the header stays, and a constructor stays a
constructor. -/
theorem DeleteLive.replaceObjectField {objectId : FVarId} {state : State} {address : Address}
    {object : HeapObject} (live : DeleteLive objectId state)
    (lookup : state.heap address = some object) (index : Nat) (value : Value) :
    DeleteLive objectId (state.replaceObject address (object.withObjectField index value)) := by
  refine live.of_heap (State.replaceObject_read _ _ _ _) fun {candidate object'} found => ?_
  by_cases same : candidate = address
  · subst same
    simp only [State.replaceObject, Heap.insert, ite_true, Option.some.injEq] at found
    subst found
    refine ⟨object, lookup, ?_, fun {objectFields usizeFields scalarBytes} constructor =>
      ⟨objectFields.set index value, usizeFields, scalarBytes, ?_⟩⟩
    · unfold HeapObject.withObjectField
      split <;> exact id
    · simp [HeapObject.withObjectField, constructor]
  · simp only [State.replaceObject, Heap.insert, same, ite_false] at found
    exact ⟨object', found, id, fun constructor => ⟨_, _, _, constructor⟩⟩

/-- The synchronous release of a worklist keeps `DeleteLive`: it lowers counts that stay counted,
and erases objects. -/
theorem DeleteLive.synchronousRelease {objectId : FVarId} {worklist worklist' : List Value}
    {state state' : State} (release : SynchronousRelease worklist state worklist' state')
    (live : DeleteLive objectId state) : DeleteLive objectId state' := by
  induction release with
  | refl => exact live
  | tail step _ ih =>
      apply ih
      cases step with
      | tagged | uncounted => exact live
      | nonfinal lookup decrement => exact live.replaceReferences lookup decrement
      | final => exact live.eraseObject _

/-- Releasing constructor fields keeps `DeleteLive`: each field is released, then replaced by
`◾`. -/
theorem DeleteLive.constructorReleaseFields {objectId : FVarId} {address start count : Nat}
    {state state' : State} (fields : ConstructorReleaseFields address start count state state')
    (live : DeleteLive objectId state) : DeleteLive objectId state' := by
  induction fields with
  | zero => exact live
  | succ field _ ih =>
      apply ih
      cases field with
      | intro _ _ _ release lookupReleased _ _ =>
          exact DeleteLive.replaceObjectField (live.synchronousRelease release) lookupReleased _ _

/-- Every concrete reference decrement keeps `DeleteLive`, which is so the fact of every counted
`dec` step whose `transport` is a `ReferenceDecrement`. -/
theorem DeleteLive.referenceDecrement {objectId : FVarId} {value : Value} {count : Nat}
    {check isPersistent : Bool} {knownObjects : Option Nat} {state state' : State}
    (decrement : ReferenceDecrement value count check isPersistent knownObjects state state')
    (live : DeleteLive objectId state) : DeleteLive objectId state' := by
  cases decrement with
  | persistent | taggedChecked => exact live
  | genericHeap _ release | knownShared _ _ _ release => exact live.synchronousRelease release
  | knownExclusive _ _ _ _ _ release => exact DeleteLive.eraseObject (live.constructorReleaseFields release) _

/-- Every decrement that frees nothing keeps `DeleteLive`. -/
theorem DeleteLive.decrementNonfinal {objectId : FVarId} {value : Value}
    {check isPersistent : Bool} {knownObjects : Option Nat} {state state' : State}
    (decrement : DecrementNonfinal value check isPersistent knownObjects state state')
    (live : DeleteLive objectId state) : DeleteLive objectId state' := by
  cases decrement with
  | persistent | taggedChecked => exact live
  | heap lookup decrement => exact live.replaceReferences lookup decrement

/-- The flag `0` of `isShared` is the flag of exactly the single-threaded count `1`
(`RefCount.sharedFlag`), for every count. -/
theorem RefCount.eq_singleThreaded_one_of_sharedFlag_eq_zero {references : RefCount}
    (zero : references.sharedFlag = 0) : references = .singleThreaded 1 := by
  unfold RefCount.sharedFlag at zero
  split at zero
  · next exclusive =>
      cases references with
      | singleThreaded count =>
          by_cases one : count = 1
          · rw [one]
          · rw [RefCount.isExclusive_singleThreaded_eq_false _ one] at exclusive
            exact absurd exclusive Bool.false_ne_true
      | uncounted | multiThreaded _ | stuck => exact absurd exclusive Bool.false_ne_true
  · exact absurd zero (by decide)

/--
`ExclusiveLive objectId source`: every heap object that the local `objectId` names in `source` is a
constructor of single-threaded count `1`, the objects that the fast arm of a reset switch reuses.
-/
def ExclusiveLive (objectId : Lean.FVarId) (source : State) : Prop :=
  ∀ {address : Address} {object : HeapObject},
    source.read objectId = some (.heap address) → source.heap address = some object →
      object.header.references = .singleThreaded 1 ∧
        ∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes

/-- A state with `ExclusiveLive objectId` has `DeleteLive objectId`, for every local and state: a
count of `1` is counted. -/
theorem ExclusiveLive.deleteLive {objectId : Lean.FVarId} {source : State}
    (live : ExclusiveLive objectId source) : DeleteLive objectId source := by
  intro address object read lookup
  obtain ⟨single, constructor⟩ := live read lookup
  refine ⟨fun uncounted => ?_, constructor⟩
  rw [single] at uncounted
  cases uncounted

/-- After `let c := isShared x` from a state where every object that `x` names is a constructor,
`ExclusiveLive x` holds wherever `c` reads `0`, for every state, pair of distinct locals and
answer: the observation keeps the state, the answer `0` is the flag of exactly the
single-threaded count `1` (`RefCount.eq_singleThreaded_one_of_sharedFlag_eq_zero`), and the write
of `c` keeps the heap and the value of `x`. -/
theorem ExclusiveLive.of_isShared {source : State} {x c : FVarId} {value result : Value}
    (distinct : x.name ≠ c.name)
    (constructor :
      ∀ {address : Address} {object : HeapObject}, source.read x = some (.heap address) →
        source.heap address = some object →
          ∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes)
    (read : source.read x = some value) (shared : IsShared value source source result)
    {byte : UInt8} (answer : (source.write c result).read c = some (.scalar (.uint8 byte)))
    (zero : byte = 0) :
    ExclusiveLive x (source.write c result) := by
  intro address object found lookup
  cases shared with
  | heap hlookup =>
    rw [State.read_write_of_name_ne _ _ _ _ distinct, read] at found
    cases found
    have heap_eq : ∀ written : Value, (source.write c written).heap = source.heap := fun _ => rfl
    rw [heap_eq, hlookup] at lookup
    cases lookup
    have flag := answer
    simp [State.read_write] at flag
    rw [← flag] at zero
    exact ⟨RefCount.eq_singleThreaded_one_of_sharedFlag_eq_zero zero, constructor read hlookup⟩

/-- After `let c := isShared x` from a state where every object that `x` names is a constructor,
`DeleteLive x` holds wherever `c` reads `0`: the observation keeps the state, the answer `0` is
the flag of a single-threaded count of `1` (`RefCount.sharedFlag`), and the write of `c` keeps
the heap and the value of `x` (`ExclusiveLive.of_isShared`). -/
theorem DeleteLive.of_isShared {source : State} {x c : FVarId} {value result : Value}
    (distinct : x.name ≠ c.name)
    (constructor :
      ∀ {address : Address} {object : HeapObject}, source.read x = some (.heap address) →
        source.heap address = some object →
          ∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes)
    (read : source.read x = some value) (shared : IsShared value source source result)
    {byte : UInt8} (answer : (source.write c result).read c = some (.scalar (.uint8 byte)))
    (zero : byte = 0) :
    DeleteLive x (source.write c result) :=
  ExclusiveLive.deleteLive (ExclusiveLive.of_isShared distinct constructor read shared answer zero)

end CertiLean.Runtime

namespace CertiLean.Source.Ownership

open Lean Lean.Compiler.LCNF

/-- No code is both a fast arm that `releasedFields` reads and a slow arm that `maskedFields`
reads: the first starts with a projection or a jump, the second with an increment or a
decrement. -/
theorem releasedFields_maskedFields_disjoint {j x c : FVarId} :
    ∀ {fuel fuel' : Nat} {code : Code .impure} {released : List (FVarId × Nat)}
      {masked : List FVarId},
      releasedFields j x c fuel code = some released →
        maskedFields j x c fuel' code = some masked → False := by
  intro fuel fuel' code released masked hreleased hmasked
  cases fuel with
  | zero => simp [releasedFields] at hreleased
  | succ fuel =>
    cases fuel' with
    | zero => simp [maskedFields] at hmasked
    | succ fuel' =>
      cases code
      all_goals first
        | simp [maskedFields] at hmasked
        | simp [releasedFields] at hreleased

/-- In the switch that `resetSwitchOf?` reads, the fast arm parses with `releasedFields` and only
the tag `0` selects it: the tag `1` selects the slow arm, which `maskedFields` parses and which is
therefore another code (`releasedFields_maskedFields_disjoint`), and no other tag selects an
arm. -/
theorem resetSwitchOf?_fast_selection {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} (h : resetSwitchOf? fuel decl next = some sw) :
    ∃ (letDecl : LetDecl .impure) (cases : Cases .impure) (fast : Code .impure),
      next = .let letDecl (.cases cases) ∧
      releasedFields decl.fvarId sw.origin sw.check fuel fast = some sw.released ∧
      ∀ {tag : Nat}, selectAlt? tag cases.alts.toList = some fast → tag = 0 := by
  unfold resetSwitchOf? at h
  split at h
  · rename_i t f c _ _ x _ _ _ _ alts hparams
    split at h
    · rename_i fastInfo fast _ slowInfo slow _ halts
      split at h
      · rename_i hcond
        split at h
        · rename_i released masked hreleased hmasked
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
          obtain ⟨⟨⟨⟨⟨⟨⟨hdiscr, hne⟩, hfast⟩, hslow⟩, _⟩, _⟩, _⟩, _⟩ := hcond
          refine ⟨_, _, fast, rfl, hreleased, fun {tag} selection => ?_⟩
          change selectAlt? tag alts.toList = some fast at selection
          rw [halts] at selection
          rcases tag with _ | _ | tag
          · rfl
          · exfalso
            have same : slow = fast := by
              simpa [selectAlt?, findCtorBody?, hfast, hslow] using selection
            subst same
            exact releasedFields_maskedFields_disjoint hreleased hmasked
          · exfalso
            simp [selectAlt?, findCtorBody?, findDefaultBody?, hfast, hslow] at selection
        · cases h
      · cases h
    · cases h
  · cases h

/-- The block that `resetSwitchOf?` reads is `let c := isShared x` followed by a two-arm `cases c`,
`x` and `c` distinct, which the case emitter optimizes to a C `if`. -/
theorem resetSwitchOf?_shape {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : ResetSwitch} (h : resetSwitchOf? fuel decl next = some sw) :
    ∃ (declaration : LetDecl .impure) (typeName : Name) (resultType : Expr)
      (alternatives : List (Alt .impure)),
      next = .let declaration (.cases (.mk typeName resultType declaration.fvarId ⟨alternatives⟩)) ∧
      declaration.fvarId = sw.check ∧ declaration.value = .isShared sw.origin ∧
      sw.origin ≠ sw.check ∧
      EmitC.SemanticBridge.caseAlternativesUseSwitch alternatives = false := by
  unfold resetSwitchOf? at h
  split at h
  · rename_i t f c _ _ x _ _ _ _ alts hparams
    split at h
    · rename_i fastInfo fast _ slowInfo slow _ halts
      split at h
      · rename_i hcond
        split at h
        · rename_i released masked hreleased hmasked
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
          obtain ⟨⟨⟨⟨⟨⟨⟨hdiscr, hne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hcond
          subst hdiscr
          refine ⟨_, _, _, alts.toList, rfl, rfl, rfl, fun same => hne same.symm, ?_⟩
          rw [halts]
          rfl
        · cases h
      · cases h
    · cases h
  · cases h

/-- Induction along the fast arms that `releasedFields` parses: a property of codes that every
jump `jmp j x c` has and that each `let u := oproj[i] x; dec u` in front keeps holds for every
such arm. -/
theorem releasedFields_induction {j x c : FVarId} {motive : Code .impure → Prop}
    (pair : ∀ {declaration : LetDecl .impure} {index : Nat} {next : Code .impure},
      declaration.value = .oproj index x → motive next →
        motive (.let declaration (.dec declaration.fvarId 1 true false none next)))
    (jump : ∀ {args : Array (Arg .impure)}, args.toList = [.fvar x, .fvar c] →
      motive (.jmp j args)) :
    ∀ {fuel : Nat} {code : Code .impure} {released : List (FVarId × Nat)},
      releasedFields j x c fuel code = some released → motive code := by
  intro fuel
  induction fuel with
  | zero => intro code released h; simp [releasedFields] at h
  | succ fuel ih =>
    intro code released h
    unfold releasedFields at h
    split at h
    · simp at h
    · split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rename_i heq
        obtain rfl := Nat.succ.inj heq
        obtain ⟨rfl, rfl⟩ := hcond
        obtain ⟨rest, hrest, -⟩ := Option.map_eq_some_iff.mp h
        exact pair rfl (ih hrest)
      · simp at h
    · split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨rfl, hargs⟩ := hcond
        exact jump hargs
      · simp at h
    · simp at h

/-- Induction along the slow arms that `maskedFields` parses: a property of codes and of the lists
of variables that they increment, which every `dec x; jmp j ◾ c` has at `[]` and which each `inc z`
in front keeps at `z` added in front, holds for every such arm at the list that `maskedFields`
returns. -/
theorem maskedFields_induction {j x c : FVarId} {motive : Code .impure → List FVarId → Prop}
    (increment : ∀ {z : FVarId} {next : Code .impure} {masked : List FVarId},
      motive next masked → motive (.inc z 1 true false next) (z :: masked))
    (last : ∀ {args : Array (Arg .impure)}, args.toList = [.erased, .fvar c] →
      motive (.dec x 1 true false none (.jmp j args)) []) :
    ∀ {fuel : Nat} {code : Code .impure} {masked : List FVarId},
      maskedFields j x c fuel code = some masked → motive code masked := by
  intro fuel
  induction fuel with
  | zero => intro code masked h; simp [maskedFields] at h
  | succ fuel ih =>
    intro code masked h
    unfold maskedFields at h
    split at h
    · simp at h
    · rename_i heq
      obtain rfl := Nat.succ.inj heq
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      exact increment (ih hrest)
    · split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨rfl, rfl⟩, hargs⟩ := hcond
        cases h
        exact last hargs
      · simp at h
    · simp at h

/-- The arms of the switch that `resetSwitchOf?` reads: every alternative of its `cases` is the
fast arm, which `releasedFields` parses and only the tag `0` selects, or the slow arm, which
`maskedFields` parses and only the tag `1` selects. -/
theorem resetSwitchOf?_arms {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : ResetSwitch} (h : resetSwitchOf? fuel decl next = some sw)
    {declaration : LetDecl .impure} {cases : Cases .impure}
    (same : next = .let declaration (.cases cases)) :
    ∃ fast slow : Code .impure,
      (∀ alt ∈ cases.alts.toList, alt.getCode = fast ∨ alt.getCode = slow) ∧
      releasedFields decl.fvarId sw.origin sw.check fuel fast = some sw.released ∧
      maskedFields decl.fvarId sw.origin sw.check fuel slow = some sw.masked ∧
      (∀ {tag : Nat}, selectAlt? tag cases.alts.toList = some fast → tag = 0) ∧
      ∀ {tag : Nat}, selectAlt? tag cases.alts.toList = some slow → tag = 1 := by
  unfold resetSwitchOf? at h
  split at h
  · rename_i t f c _ _ x _ _ _ _ alts hparams
    split at h
    · rename_i fastInfo fast _ slowInfo slow _ halts
      split at h
      · rename_i hcond
        split at h
        · rename_i released masked hreleased hmasked
          cases h
          cases same
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
          obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hfast⟩, hslow⟩, _⟩, _⟩, _⟩, _⟩ := hcond
          refine ⟨fast, slow, fun alt member => ?_, hreleased, hmasked, fun {tag} selection => ?_,
            fun {tag} selection => ?_⟩
          · change alt ∈ alts.toList at member
            rw [halts] at member
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl
            · exact .inl rfl
            · exact .inr rfl
          · change selectAlt? tag alts.toList = some fast at selection
            rw [halts] at selection
            rcases tag with _ | _ | tag
            · rfl
            · exfalso
              have same : slow = fast := by
                simpa [selectAlt?, findCtorBody?, hfast, hslow] using selection
              subst same
              exact releasedFields_maskedFields_disjoint hreleased hmasked
            · exfalso
              simp [selectAlt?, findCtorBody?, findDefaultBody?, hfast, hslow] at selection
          · change selectAlt? tag alts.toList = some slow at selection
            rw [halts] at selection
            rcases tag with _ | _ | tag
            · exfalso
              have same : fast = slow := by
                simpa [selectAlt?, findCtorBody?, hfast, hslow] using selection
              subst same
              exact releasedFields_maskedFields_disjoint hreleased hmasked
            · rfl
            · exfalso
              simp [selectAlt?, findCtorBody?, findDefaultBody?, hfast, hslow] at selection
        · cases h
      · cases h
    · cases h
  · cases h

/-- `IsAlternative next code`: `next` is a `cases` behind one `let`, the shape that
`resetSwitchOf?` reads, and `code` is the code of one of its alternatives. -/
def IsAlternative (next code : Code .impure) : Prop :=
  ∃ (declaration : LetDecl .impure) (cases : Cases .impure),
    next = .let declaration (.cases cases) ∧ ∃ alt ∈ cases.alts.toList, alt.getCode = code

end CertiLean.Source.Ownership

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.Simulation
open Lean.Compiler.LCNF

/--
A local `objectId` that names the object at `address` is `DecrementReady objectId source cells`
in a state that covers `.heap address` in front of the roots `roots`, without the edges of the
reuse cells `cells` (`State.CoversExcept`), when the roots own the cells (`State.CellsOwnedBy`),
no cell is uncounted, the heap lies below its frontier, every object is uncounted or a
single-threaded constructor (`State.CascadeHeap`), and every object outside the cells has present
synchronous children. At a final count the object has the single-threaded count `1`, and its
worklist is `ReleaseReadyExcept cells`. No object that the release reaches is a cell: the roots
hold the count of a cell, while the object at `address` takes one reference beside the roots and
every other reached object one from a field of a reached object outside the cells. The count of a
reached object covers the worklist and the fields of the objects outside the cells
(`State.heapRefsExcept_le_heapOwnedCountExcept`). This is the state of the fast arm of a reset
switch at the `dec` of a field that it projects from the reuse cell, a field whose count `1` does
not cover both the projection and the field of the cell. The result holds for every state, list
of cells and list of roots.
-/
theorem DecrementReady.of_coversExcept {cells : List CertiLean.Runtime.Address}
    {roots : List CertiLean.Runtime.Value} {objectId : Lean.FVarId}
    {address : CertiLean.Runtime.Address} {source : CertiLean.Runtime.State}
    (read : source.read objectId = some (.heap address))
    (covers : source.CoversExcept cells (.heap address :: roots) [])
    (owners : source.CellsOwnedBy cells roots)
    (counted : ∀ cell ∈ cells, ∀ object, source.heap cell = some object →
      object.header.references ≠ .uncounted)
    (below : source.HeapBelowNext) (cascade : source.CascadeHeap)
    (present : ∀ holder object, holder ∉ cells → source.heap holder = some object →
      ∃ children, object.payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, Source.Ownership.Invariant.PresentValue source value) :
    DecrementReady objectId source (cells := cells) := by
  intro found object foundRead lookup final
  have same : address = found :=
    CertiLean.Runtime.Value.heap.inj (Option.some.inj (read.symm.trans foundRead))
  subst found
  rcases cascade _ object lookup with uncounted |
      ⟨references, objectFields, usizeFields, scalarBytes, single, payload⟩
  · rw [uncounted] at final
    cases final
  rw [single] at final
  cases final
  refine .inr ⟨single, ?_⟩
  have scope : ∀ reached, CertiLean.Runtime.Reaches source [.heap address] reached →
      reached ∉ cells ∧ (source.heap reached).isSome := by
    intro reached reaches
    induction reaches with
    | root member =>
        rw [List.mem_singleton] at member
        cases member
        refine ⟨fun cell => ?_, by simp [lookup]⟩
        obtain ⟨cellObject, cellLookup, bound⟩ := owners _ cell
        rw [lookup] at cellLookup
        cases cellLookup
        have own := bound 1 (by rw [single] <;> rfl)
        have cover := covers _ _ 1 lookup (by rw [single] <;> rfl)
        rw [CertiLean.Runtime.ownedAddressCount_cons,
          CertiLean.Runtime.Value.ownedAddressCount_heap_self] at cover
        omega
    | @field holder reached holderObject _ fields _ _ _ holderLookup _ holderPayload member ih =>
        obtain ⟨holderOutside, _⟩ := ih
        obtain ⟨children, synchronous, childrenPresent⟩ :=
          present _ _ holderOutside holderLookup
        rw [holderPayload] at synchronous
        simp only [CertiLean.Runtime.Payload.synchronousChildren?,
          Option.some.injEq] at synchronous
        subst synchronous
        refine ⟨fun cell => ?_, childrenPresent _ member⟩
        obtain ⟨cellObject, cellLookup, bound⟩ := owners _ cell
        rcases cascade _ cellObject cellLookup with uncountedCell |
            ⟨cellReferences, _, _, _, cellSingle, _⟩
        · exact counted _ cell _ cellLookup uncountedCell
        have own := bound cellReferences (by rw [cellSingle] <;> rfl)
        have cover := covers _ _ cellReferences cellLookup (by rw [cellSingle] <;> rfl)
        have refs := CertiLean.Runtime.State.refsTo_le_heapRefsExcept (address := reached)
          holderLookup (below _ _ holderLookup) holderOutside
        rw [holderPayload] at refs
        have named : 0 < fields.count (.heap reached) := List.count_pos_iff.mpr member
        have edges := source.heapRefsExcept_le_heapOwnedCountExcept cells reached
        simp only [CertiLean.Runtime.Payload.refsTo] at refs
        rw [CertiLean.Runtime.ownedAddressCount_cons] at cover
        omega
    | @closureField holder reached holderObject _ _ _ _ _ holderLookup holderSingle holderPayload
        _ _ =>
        exfalso
        rcases cascade _ holderObject holderLookup with uncounted |
            ⟨_, _, _, _, _, constructorPayload⟩
        · rw [uncounted] at holderSingle
          cases holderSingle
        · rw [holderPayload] at constructorPayload
          cases constructorPayload
  intro reached reaches
  obtain ⟨outside, allocated⟩ := scope reached reaches
  obtain ⟨reachedObject, reachedLookup⟩ := Option.isSome_iff_exists.mp allocated
  refine ⟨outside, reachedObject, reachedLookup, ?_⟩
  rcases cascade _ reachedObject reachedLookup with uncounted |
      ⟨references', objectFields', usizeFields', scalarBytes', single', payload'⟩
  · exact .inl uncounted
  refine .inr
    ⟨references', single', .inl ⟨objectFields', usizeFields', scalarBytes', payload'⟩, ?_⟩
  have cover := covers _ _ references' reachedLookup (by rw [single']; rfl)
  have edges := source.heapRefsExcept_le_heapOwnedCountExcept cells reached
  have rootCount :=
    CertiLean.Runtime.count_heap_le_ownedAddressCount reached [.heap address]
  rw [CertiLean.Runtime.ownedAddressCount_cons,
    CertiLean.Runtime.ownedAddressCount_nil] at rootCount
  rw [CertiLean.Runtime.ownedAddressCount_cons,
    CertiLean.Runtime.ownedAddressCount_nil] at cover
  omega

namespace LocatedEntryRelation

open Lean
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

open CertiLean.CompCert.V318.Concrete.Laws in
/--
`countedIsSharedLetRecursive` with one further entry premise `extra`: a `let c : UInt8 :=
isShared x` extends a simulation of its continuation `next` under `CountsReady headroom`,
`nextFact` and `extra` to one of the `let` under `CountsReady headroom`, `fact` and `extra`, at
every root frame, lexical root, Clight tail and result relation, when `extra` is kept by a `let`
run as a call whose result is assigned to a local block (`KeepsLetAssign`, `extraLetAssign`): the
observation leaves the source heap unchanged and the call of `lean_is_exclusive` preserves every
block. The other premises are those of `countedIsSharedLetRecursive`.
-/
theorem countedIsSharedLetRecursiveWith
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
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (checkedProgramInput : program.input = certified.program)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (valueShape : declaration.value = .isShared valueId)
    (declarationType : declaration.type = ImpureType.uint8)
    (transport :
      ∀ {source : Runtime.State} {object result : Runtime.Value},
        fact source → source.read valueId = some object →
          CertiLean.Runtime.IsShared object source source result →
            nextFact (source.write declaration.fvarId result))
    (extraLetAssign : KeepsLetAssign extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives ids.release.projection directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.let declaration next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  have premises :
      RootFrame.Premises (some ⟨reserved, rootMemory, default⟩) targetLocals rootAllocation :=
    ⟨reservedValid, rootAvoids, rootBelow, localsUnreserved⟩
  exact isSharedLetSimulation checkedProgramInput exclusive objectLayout namesNodup
    functionNames valueShape declarationType located counts sourceTyped sourceExecution
    fun outcome valueStep preservation childLocated childTyped nextExecution => by
      rw [valueShape] at valueStep
      obtain ⟨object, sourceRead, shared⟩ :=
        (EvalLet.isShared_iff _ _ _ _ _ _).mp valueStep
      exact
        nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
          (outcome.countsReady preservation counts rfl)
          (transport holds sourceRead shared)
          (extraLetAssign outcome.initialRelation.runtime outcome.finalRelation.runtime rfl
            outcome.allocationExtension preservation outcome.destinationLookup
            outcome.assignment extraHolds)
          childTyped
          (rootExtension.trans outcome.allocationExtension)
          ((RootFrame.Preserves.existing (frame := some ⟨reserved, rootMemory, default⟩)
              premises rootFrame preservation).assignLocation
            (assignedMemory := outcome.finalMemory) premises outcome.destinationLookup
            outcome.assignment)
          nextExecution

open CertiLean.CompCert.V318.Concrete.Laws in
/--
`countedIsSharedIfRecursive` with one further entry premise `extra`: `let c : UInt8 := isShared x`,
then an optimized `if` on `c`, has a simulation under `CountsReady headroom`, `fact` and `extra`,
before any Clight tail `clightTail`, when every arm has one under `CountsReady headroom`, the fact
of `countedIsSharedIfRecursive` and `extra`, and `extra` is kept by a `let` run as a call
(`KeepsLetAssign`, `extraLetAssign`): `countedIsSharedLetRecursiveWith`, then
`countedScalarIfTailRecursiveWith`. The other premises are those of `countedIsSharedIfRecursive`.
-/
theorem countedIsSharedIfRecursiveWith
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
    {declaration : LetDecl .impure}
    {valueId : FVarId}
    {typeName : Name}
    {resultType : Expr}
    {alternatives : List (Alt .impure)}
    {headroom : Nat}
    {fact keptFact : Runtime.State → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (checkedProgramInput : program.input = certified.program)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (valueShape : declaration.value = .isShared valueId)
    (declarationType : declaration.type = ImpureType.uint8)
    (distinct : valueId.name ≠ declaration.fvarId.name)
    (discriminantType :
      directContext.localType declaration.fvarId = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (constructor :
      ∀ {source : Runtime.State}, fact source →
        ∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
          source.read valueId = some (.heap address) → source.heap address = some object →
            ∃ objectFields usizeFields scalarBytes,
              object.payload = .constructor objectFields usizeFields scalarBytes)
    (kept :
      ∀ {source : Runtime.State} {object result : Runtime.Value},
        fact source → source.read valueId = some object →
          CertiLean.Runtime.IsShared object source source result →
            keptFact (source.write declaration.fvarId result))
    (extraLetAssign : KeepsLetAssign extra)
    (armsRecursive :
      ∀ alt ∈ alternatives,
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives ids.release.projection directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation sourceJoins sourceResult resultRelation alt.getCode [] root
          (entryPremises :=
            [CountsReady headroom,
              fun _ source _ =>
                keptFact source ∧
                  ((∀ {byte : UInt8}, selectAlt? byte.toNat alternatives = some alt.getCode →
                      byte = 0) →
                    CertiLean.Runtime.ExclusiveLive valueId source) ∧
                  ∃ byte : UInt8, source.read declaration.fvarId = some (.scalar (.uint8 byte)) ∧
                    selectAlt? byte.toNat alternatives = some alt.getCode,
              extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.let declaration (.cases (.mk typeName resultType declaration.fvarId ⟨alternatives⟩)))
      clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  countedIsSharedLetRecursiveWith checkedProgramInput exclusive objectLayout namesNodup
    functionNames valueShape declarationType
    (nextFact := fun source =>
      keptFact source ∧
        ∀ {byte : UInt8}, source.read declaration.fvarId = some (.scalar (.uint8 byte)) →
          byte = 0 → CertiLean.Runtime.ExclusiveLive valueId source)
    (fun {_ _ _} holds read shared =>
      ⟨kept holds read shared, fun {_} answer zero =>
        CertiLean.Runtime.ExclusiveLive.of_isShared distinct
          (fun found lookup => constructor holds found lookup) read shared answer zero⟩)
    extraLetAssign
    (countedScalarIfTailRecursiveWith
      (armFact := fun alt source =>
        keptFact source ∧
          ((∀ {byte : UInt8}, selectAlt? byte.toNat alternatives = some alt.getCode →
              byte = 0) →
            CertiLean.Runtime.ExclusiveLive valueId source) ∧
          ∃ byte : UInt8, source.read declaration.fvarId = some (.scalar (.uint8 byte)) ∧
            selectAlt? byte.toNat alternatives = some alt.getCode)
      compatibility discriminantType route armsJoins armsRecursive
      fun _ _ _ _ holds read selection =>
        ⟨holds.1, fun zero => holds.2 read (zero selection), _, read, selection⟩)

/--
`let c : UInt8 := isShared x`, then an optimized `if` on `c`, has a counted simulation at `fact`,
under lexical entries anchored at any root `root` and before any Clight tail `clightTail`, when
every object that `x` names at `fact` is a constructor (`constructor`) and every arm has one at the
fact `keptFact ∧ (S → ExclusiveLive x)` where `c` reads a byte that selects the arm, at the tail
`[]` under the continuation that runs `clightTail` next,
where `S` says that only the byte `0` selects the arm: the observation gives `ExclusiveLive x`
(every object of `x` is a constructor of count `1`) wherever `c` reads `0`
(`ExclusiveLive.of_isShared`), and the selection of the arm gives that byte
(`countedScalarIfTailRecursive`). `keptFact` is any fact that the observation reaches from `fact`
(`kept`).
-/
theorem countedIsSharedIfRecursive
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
    {declaration : LetDecl .impure}
    {valueId : FVarId}
    {typeName : Name}
    {resultType : Expr}
    {alternatives : List (Alt .impure)}
    {headroom : Nat}
    {fact keptFact : Runtime.State → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (checkedProgramInput : program.input = certified.program)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (valueShape : declaration.value = .isShared valueId)
    (declarationType : declaration.type = ImpureType.uint8)
    (distinct : valueId.name ≠ declaration.fvarId.name)
    (discriminantType :
      directContext.localType declaration.fvarId = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (constructor :
      ∀ {source : Runtime.State}, fact source →
        ∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
          source.read valueId = some (.heap address) → source.heap address = some object →
            ∃ objectFields usizeFields scalarBytes,
              object.payload = .constructor objectFields usizeFields scalarBytes)
    (kept :
      ∀ {source : Runtime.State} {object result : Runtime.Value},
        fact source → source.read valueId = some object →
          CertiLean.Runtime.IsShared object source source result →
            keptFact (source.write declaration.fvarId result))
    (armsRecursive :
      ∀ alt ∈ alternatives,
        CountedLocatedRecursiveWith program runtime primitives ids.release.projection
          directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
          headroom
          (fun source =>
            keptFact source ∧
              ((∀ {byte : UInt8}, selectAlt? byte.toNat alternatives = some alt.getCode →
                  byte = 0) →
                CertiLean.Runtime.ExclusiveLive valueId source) ∧
              ∃ byte : UInt8, source.read declaration.fvarId = some (.scalar (.uint8 byte)) ∧
                selectAlt? byte.toNat alternatives = some alt.getCode)
          alt.getCode root) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.let declaration (.cases (.mk typeName resultType declaration.fvarId ⟨alternatives⟩))) root
      clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (countedIsSharedIfRecursiveWith (extra := fun _ _ _ => True) checkedProgramInput exclusive
      objectLayout namesNodup functionNames compatibility valueShape declarationType distinct
      discriminantType route armsJoins constructor kept (fun _ _ _ _ _ _ _ held => held)
      fun alt member => LocatedRecursiveWith.withTrue_iff.mpr (armsRecursive alt member))

open CertiLean.CompCert.V318.Concrete.Laws in
/--
One field that the fast arm of the reset switch releases, `let u := oproj[i] x; dec u`, has a
counted simulation at `fact` when `next` has one at `nextFact`, both under lexical entries anchored
at `root`, the field `i` of every object that `x` names at `fact` is ready for the final `dec` once
`u` holds it, outside the reuse cells `cells` (`projected`, `DecrementReady` at `cells`; the cells
`[]` give `ReleaseReady`), and the decrement of that field reaches `nextFact` (`kept`): the
projection (`countedProjectionLetRecursive`) reaches the state that writes the field to `u`, from
which the counted `dec` of `u` (`countedDecCallRecursive`) decrements the value that `u` reads,
the field.
-/
theorem countedReleasedPairRecursive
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
    {declaration : LetDecl .impure} {index : Nat} {x : FVarId} {next : Code .impure}
    {root : Option LexicalRoot}
    {headroom : Nat} {fact nextFact : Runtime.State → Prop}
    {cells : List CertiLean.Runtime.Address}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (valueShape : declaration.value = .oproj index x)
    (objectType : Direct.isObjectType declaration.type = true)
    (projected :
      ∀ {source : Runtime.State} {object result : Runtime.Value}, fact source →
        source.read x = some object →
        CertiLean.Runtime.ObjectProjection index object source source result →
        DecrementReady declaration.fvarId (source.write declaration.fvarId result) (cells := cells))
    (kept :
      ∀ {source later : Runtime.State} {object result : Runtime.Value}, fact source →
        source.read x = some object →
        CertiLean.Runtime.ObjectProjection index object source source result →
        CertiLean.Runtime.ReferenceDecrement result 1 true false none
          (source.write declaration.fvarId result) later →
        nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom nextFact next root) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact
      (.let declaration (.dec declaration.fvarId 1 true false none next)) root :=
  countedProjectionLetRecursive certificate composites_eq functionNames compatibility valueShape
    objectType
    (nextFact := fun state => ∃ (source : Runtime.State) (object result : Runtime.Value),
      fact source ∧ source.read x = some object ∧
        CertiLean.Runtime.ObjectProjection index object source source result ∧
        state = source.write declaration.fvarId result)
    (fun holds read projection => ⟨_, _, _, holds, read, projection, rfl⟩)
    (countedDecCallRecursive (certified := certified) includes decrementRefinement
      checkedProgramInput header functionNames
      (fun ⟨_, _, _, holds, read, projection, same⟩ => same ▸ projected holds read projection)
      (fun ⟨_, _, _, holds, read, projection, same⟩ found decrement => by
        subst same
        rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl] at found
        cases found
        exact kept holds read projection decrement)
      nextRecursive)

open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The fast arm of the reset switch.** Every arm `(let u := oproj[i] x; dec u)*; jmp j x c` that
`releasedFields j x c` parses has a counted simulation at the fact `fact code` of its code `code`,
under lexical entries anchored at `root`, when every jump `jmp j x c` has one (`jump`) and every
field that the arm releases meets the premises of `countedReleasedPairRecursive` at the fact of its
code (`objectType`, `projected`, at one list of reuse cells `cells` for the whole arm) and reaches
the fact of the code after it (`kept`): induction along the arm (`releasedFields_induction`), each
field by `countedReleasedPairRecursive`, whose object type may come from the fact at the entry.
-/
theorem countedReleasedFieldsRecursive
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
    {headroom : Nat} {fact : Code .impure → Runtime.State → Prop}
    {cells : List CertiLean.Runtime.Address}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectType :
      ∀ {declaration : LetDecl .impure} {index : Nat} {next : Code .impure}
        {source : Runtime.State}, declaration.value = .oproj index x →
        fact (.let declaration (.dec declaration.fvarId 1 true false none next)) source →
        Direct.isObjectType declaration.type = true)
    (projected :
      ∀ {declaration : LetDecl .impure} {index : Nat} {next : Code .impure}
        {source : Runtime.State} {object result : Runtime.Value},
        declaration.value = .oproj index x →
        fact (.let declaration (.dec declaration.fvarId 1 true false none next)) source →
        source.read x = some object →
        CertiLean.Runtime.ObjectProjection index object source source result →
        DecrementReady declaration.fvarId (source.write declaration.fvarId result) (cells := cells))
    (kept :
      ∀ {declaration : LetDecl .impure} {index : Nat} {next : Code .impure}
        {source later : Runtime.State} {object result : Runtime.Value},
        declaration.value = .oproj index x →
        fact (.let declaration (.dec declaration.fvarId 1 true false none next)) source →
        source.read x = some object →
        CertiLean.Runtime.ObjectProjection index object source source result →
        CertiLean.Runtime.ReferenceDecrement result 1 true false none
          (source.write declaration.fvarId result) later →
        fact next later)
    (jump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar x, .fvar c] →
        CountedLocatedRecursiveWith program runtime primitives
          Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
          functionContinuation executionContinuation targetLocals rootAllocation reserved
          rootMemory sourceJoins sourceResult resultRelation headroom (fact (.jmp j args))
          (.jmp j args) root)
    {fuel : Nat} {code : Code .impure} {released : List (FVarId × Nat)}
    (parsed : Source.Ownership.releasedFields j x c fuel code = some released) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (fact code) code root :=
  Source.Ownership.releasedFields_induction
    (motive := fun code =>
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom (fact code) code root)
    (fun valueShape nextRecursive => by
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
      exact countedReleasedPairRecursive certificate composites_eq includes decrementRefinement
        checkedProgramInput header functionNames compatibility valueShape
        (objectType valueShape holds) (projected valueShape) (kept valueShape) nextRecursive
        valid avoids below unreserved located counts holds)
    jump parsed

/--
**The slow arm of the reset switch.** Every arm `(inc z)*; dec x; jmp j ◾ c` that
`maskedFields j x c` parses, with the list `masked` of the variables that it increments, has a
counted simulation from the headroom `headroom + masked.length` at the fact `fact code` of its code
`code`, under lexical entries anchored at `root`, when every jump `jmp j ◾ c` has one from
`headroom` (`jump`), every increment of a `z` by `1` with room for it reaches the fact of the code
after it (`increment`), and the final `dec x` is ready at its fact (`ready`) and reaches the fact
of the jump (`released`): induction along the arm (`maskedFields_induction`), each `inc z` by
`countedIncRecursive` at the count `1`, which uses one unit of the headroom, and the `dec x` by
`countedDecCallRecursive`.
-/
theorem countedMaskedFieldsRecursive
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
    {headroom : Nat} {fact : Code .impure → Runtime.State → Prop}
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
    (increment :
      ∀ {z : FVarId} {next : Code .impure} {source later : Runtime.State}
        {value : Runtime.Value},
        fact (.inc z 1 true false next) source → source.read z = some value →
          CertiLean.Runtime.Increment value 1 true false source later →
            CountsFit 1 source → fact next later)
    (ready :
      ∀ {args : Array (Arg .impure)} {source : Runtime.State},
        args.toList = [.erased, .fvar c] →
        fact (.dec x 1 true false none (.jmp j args)) source → DecrementReady x source)
    (released :
      ∀ {args : Array (Arg .impure)} {source later : Runtime.State} {value : Runtime.Value},
        args.toList = [.erased, .fvar c] →
        fact (.dec x 1 true false none (.jmp j args)) source → source.read x = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
            fact (.jmp j args) later)
    (jump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.erased, .fvar c] →
        CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
          lowered functionContinuation executionContinuation targetLocals rootAllocation
          reserved rootMemory sourceJoins sourceResult resultRelation headroom
          (fact (.jmp j args)) (.jmp j args) root)
    {fuel : Nat} {code : Code .impure} {masked : List FVarId}
    (parsed : Source.Ownership.maskedFields j x c fuel code = some masked) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + masked.length) (fact code) code root :=
  Source.Ownership.maskedFields_induction
    (motive := fun code masked =>
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation (headroom + masked.length)
        (fact code) code root)
    (fun nextRecursive => by
      simp only [List.length_cons, ← Nat.add_assoc]
      exact countedIncRecursive (certified := certified) includes checkedProgramInput
        incrementHeader directTarget functionNames (count := 1) (by decide) increment
        nextRecursive)
    (fun shape =>
      countedDecCallRecursive (certified := certified) includes decrementRefinement
        checkedProgramInput decrementHeader functionNames (ready shape) (released shape)
        (jump shape))
    parsed

open CertiLean.CompCert.V318.Concrete.Laws in
/--
`countedResetSwitchRecursive` with one further entry premise `extra`: every switch
`let c := isShared x; cases c` that `resetSwitchOf?` reads off the continuation `next` of the join
point `decl` has a simulation under `CountsReady headroom`, `fact` and `extra` when the fast arm
and the slow arm have one under `CountsReady headroom`, their facts of
`countedResetSwitchRecursive` and `extra` (`fastRecursive`, e.g.
`countedReleasedFieldsRecursiveWith`; `slowRecursive`, e.g. `countedMaskedFieldsRecursiveWith`),
and `extra` is kept by a `let` run as a call (`KeepsLetAssign`, `extraLetAssign`):
`countedIsSharedIfRecursiveWith` on the two arms of the switch. The other premises are those of
`countedResetSwitchRecursive`.
-/
theorem countedResetSwitchRecursiveWith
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
    {sw : Source.Ownership.ResetSwitch} {root : Option LexicalRoot}
    {clightTail : List Clight.Statement} {headroom : Nat}
    {fact keptFact : Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (checkedProgramInput : program.input = certified.program)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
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
    (extraLetAssign : KeepsLetAssign extra)
    (fastRecursive :
      ∀ {code : Code .impure}, Source.Ownership.IsAlternative next code →
        Source.Ownership.releasedFields decl.fvarId sw.origin sw.check fuel code =
          some sw.released →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives ids.release.projection directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation sourceJoins sourceResult resultRelation code [] root
          (entryPremises :=
            [CountsReady headroom,
              fun _ source _ => keptFact source ∧
                CertiLean.Runtime.ExclusiveLive sw.origin source ∧
                source.read sw.check = some (.scalar (.uint8 0)),
              extra]))
    (slowRecursive :
      ∀ {code : Code .impure},
        Source.Ownership.maskedFields decl.fvarId sw.origin sw.check fuel code = some sw.masked →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives ids.release.projection directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation sourceJoins sourceResult resultRelation code [] root
          (entryPremises :=
            [CountsReady headroom,
              fun _ source _ => keptFact source ∧ source.read sw.check = some (.scalar (.uint8 1)),
              extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  obtain ⟨declaration, typeName, resultType, alternatives, shape, check, value, distinct, route⟩ :=
    Source.Ownership.resetSwitchOf?_shape switch
  obtain ⟨fast, slow, arms, fastParsed, slowParsed, selection, slowSelection⟩ :=
    Source.Ownership.resetSwitchOf?_arms switch shape
  have type := declarationType shape
  subst shape
  refine countedIsSharedIfRecursiveWith (keptFact := keptFact) checkedProgramInput exclusive
    objectLayout namesNodup functionNames compatibility value type
    (fun same => distinct (Eq.trans (congrArg FVarId.mk same) check)) (check ▸ discriminantType)
    route (fun alt member => ?_) constructor
    (fun holds read shared => check ▸ kept holds read shared) extraLetAssign
    (fun alt member => ?_)
  · rcases arms alt member with code | code <;> rw [code]
    · exact Source.Ownership.releasedFields_induction
        (motive := fun code => Direct.emitJoinPoints directContext code = .ok [])
        (fun _ joins => by simp [Direct.emitJoinPoints, joins])
        (fun _ => by simp [Direct.emitJoinPoints, Pure.pure, Except.pure]) fastParsed
    · exact Source.Ownership.maskedFields_induction
        (motive := fun code _ => Direct.emitJoinPoints directContext code = .ok [])
        (fun joins => by simp [Direct.emitJoinPoints, joins])
        (fun _ => by simp [Direct.emitJoinPoints, Pure.pure, Except.pure]) slowParsed
  · rcases arms alt member with code | code <;> rw [code] <;>
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
    · exact fastRecursive
        ⟨declaration, .mk typeName resultType declaration.fvarId ⟨alternatives⟩, rfl, alt, member,
          code⟩ fastParsed valid
        avoids below unreserved located counts
        ⟨holds.1, holds.2.1 fun {_} picked => UInt8.toNat_inj.1 (selection picked), by
          obtain ⟨byte, read, picked⟩ := holds.2.2
          obtain rfl : byte = 0 := UInt8.toNat_inj.1 (selection picked)
          exact check ▸ read⟩
    · obtain ⟨byte, read, picked⟩ := holds.2.2
      obtain rfl : byte = 1 := UInt8.toNat_inj.1 (slowSelection picked)
      exact slowRecursive slowParsed valid avoids below unreserved located counts
        ⟨holds.1, check ▸ read⟩

/--
**The reset switch.** Every switch `let c := isShared x; cases c` that `resetSwitchOf?` reads off
the continuation `next` of the join point `decl` has a counted simulation at `fact`, under lexical
entries anchored at `root` and before the Clight tail `clightTail`, when every object that `x`
names at `fact` is a constructor (`constructor`), the observation reaches `keptFact` (`kept`),
every alternative of the switch that `releasedFields` parses (the fast arm) has one at
`keptFact ∧ ExclusiveLive x` where `c` reads `0` (`fastRecursive`, e.g.
`countedReleasedFieldsRecursive`) and every slow
arm that `maskedFields`
parses has one at `keptFact` where `c` reads `1` (`slowRecursive`, e.g.
`countedMaskedFieldsRecursive`), both at the
tail `[]` under the continuation that runs `clightTail` next: `countedIsSharedIfRecursive` on the
two arms of the switch (`Source.Ownership.resetSwitchOf?_arms`), where only the byte `0` selects
the fast arm, which therefore starts with `ExclusiveLive x` (every object of `x` is a constructor
of count `1`, so `DeleteLive x` by `ExclusiveLive.deleteLive`), only the byte `1` selects the
slow arm, and neither arm declares a join point.
The type of `c` (`declarationType`, `discriminantType`) is the premise of the optimized `if` that
the checker does not read.
-/
theorem countedResetSwitchRecursive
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
    {sw : Source.Ownership.ResetSwitch} {root : Option LexicalRoot}
    {clightTail : List Clight.Statement} {headroom : Nat}
    {fact keptFact : Runtime.State → Prop}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (checkedProgramInput : program.input = certified.program)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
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
    (fastRecursive :
      ∀ {code : Code .impure}, Source.Ownership.IsAlternative next code →
        Source.Ownership.releasedFields decl.fvarId sw.origin sw.check fuel code =
          some sw.released →
        CountedLocatedRecursiveWith program runtime primitives ids.release.projection
          directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
          headroom
          (fun source => keptFact source ∧ CertiLean.Runtime.ExclusiveLive sw.origin source ∧
            source.read sw.check = some (.scalar (.uint8 0)))
          code root)
    (slowRecursive :
      ∀ {code : Code .impure},
        Source.Ownership.maskedFields decl.fvarId sw.origin sw.check fuel code = some sw.masked →
        CountedLocatedRecursiveWith program runtime primitives ids.release.projection
          directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
          headroom
          (fun source => keptFact source ∧ source.read sw.check = some (.scalar (.uint8 1)))
          code root) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      next root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (countedResetSwitchRecursiveWith (extra := fun _ _ _ => True) switch checkedProgramInput
      exclusive objectLayout namesNodup functionNames compatibility declarationType
      discriminantType constructor kept (fun _ _ _ _ _ _ _ held => held)
      (fun alternative parsed =>
        LocatedRecursiveWith.withTrue_iff.mpr (fastRecursive alternative parsed))
      fun parsed => LocatedRecursiveWith.withTrue_iff.mpr (slowRecursive parsed))

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
