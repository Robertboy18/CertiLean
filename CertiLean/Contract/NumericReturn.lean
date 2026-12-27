/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Big.Fields
public import CertiLean.Contract.DropsOnceModule
public import CertiLean.Runtime.RefCount.Retain

/-!
# Numeric fields retained across a constructor release

`NumericReturn.closedCall` checks a straight-line member that allocates and
returns a constructor. The member may read warm statics. Every heap-valued
object field is below the frontier and has a numeric payload whenever live.

`RetainedPrefix.step` advances over a projection, local write and increment.
Once every field has been retained, `cascade` and `released` give the source
premises of the counted release rule. The count bounds at increments are
explicit. No distinctness of child addresses is required.
-/

@[expose] public section

namespace CertiLean.Runtime
open Lean Lean.Compiler.LCNF

/-- A freshly allocated constructor. Every heap field lies below the frontier and
any live object there is a big number. The constructor itself has reference count one. -/
def State.NumericConstructor (s : State) (arity : Nat) (v : Value) : Prop :=
  ∃ a info fields, v = .heap a ∧ fields.length = arity ∧
    s.heap a = some (HeapObject.initialConstructor info fields) ∧ s.BigFieldsAt a

/-- A constructor stores the evaluated fields unchanged. Allocating the parent
at the frontier preserves every earlier big number. -/
theorem numericConstructor_of_allocation {s t : State} {v : Value} {info : CtorInfo}
    {fields : List Value} (heap : info.isScalar = false)
    (big : s.BigValues fields) (allocation : ConstructorAllocation info fields s t v)
    (x : FVarId) : (t.write x v).NumericConstructor fields.length v := by
  simp only [ConstructorAllocation, heap, Bool.false_eq_true, ↓reduceIte] at allocation
  cases allocation
  refine ⟨s.next, info, fields, rfl, rfl, s.allocateConstructor_lookup info fields, Nat.lt_succ_self _, ?_⟩
  intro obj lookup field held
  have eq := Option.some.inj ((s.allocateConstructor_lookup info fields).symm.trans lookup)
  subst obj
  obtain ⟨xs, us, bs, payload, member⟩ := held
  cases payload
  exact (big _ member rfl).kept (s.allocate_mpzKeptBelow _)

namespace NumericReturn

/-- Check that the final binding allocates a non-scalar constructor with `arity`
object fields, all drawn from numeric locals or erased arguments. -/
def last (ids : List FVarId) (arity : Nat) (d : LetDecl .impure) (x : FVarId) : Bool :=
  match d.value with
  | .ctor info args =>
    decide (x.name = d.fvarId.name) && !info.isScalar && decide (args.toList.length = arity) &&
      args.toList.all fun a => match a with
        | .fvar y => ids.contains y
        | _ => true
  | _ => false

/-- A warm static can hold an arbitrary object. Never infer a numeric result
from a name for which the caller can supply stored data. -/
def numeric (P : List (Decl .impure)) (reads : List Name) (d : LetDecl .impure) : Bool :=
  bigLetValue P d.value && match d.value with
    | .fap name _ => !reads.contains name
    | _ => true

/-- Check each binding that can affect the constructor's fields. The caller can
supply the field locals directly from the terminal constructor's operands. -/
def check (P : List (Decl .impure)) (reads : List Name) (ids : List FVarId) (arity : Nat) :
    Code .impure → Bool
  | .let d rest => match rest with
    | .return x => last ids arity d x
    | _ => (ids.all (fun x => decide (x.name ≠ d.fvarId.name)) || numeric P reads d) &&
           check P reads ids arity rest
  | _ => false

/-- Invert the terminal allocation and read the result back from its destination. -/
theorem last_sound {p : Primitives} {ids : List FVarId} {n : Nat}
    {s t : (model p).State} {d : LetDecl .impure} {x : FVarId} {v : (model p).Value}
    (ok : last ids n d x = true) (big : State.DropsBig s ids)
    (step : EvalLet (model p) s d.type d.value t v) :
    x.name = d.fvarId.name ∧ State.NumericConstructor (State.write t d.fvarId v) n v := by
  unfold last at ok
  split at ok
  · rename_i info args ctor
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    refine ⟨ok.1.1.1, ?_⟩
    rw [ctor] at step
    cases step with
    | constructor evaluated allocated =>
      rw [← ok.1.2, ← evaluated.length_eq]
      exact numericConstructor_of_allocation ok.1.1.2
        (big.evalArgs (fun _ mem => List.contains_iff_mem.mp (List.all_eq_true.mp ok.2 _ mem))
          evaluated) allocated _
  · contradiction

/-- Every successful execution of the checked body allocates the returned
constructor, and each heap field satisfies the numeric projection invariant.
Only bindings that write the tracked locals require a numeric call result. -/
theorem sound {p : Primitives} {ids : List FVarId} {n : Nat} {P : List (Decl .impure)}
    {reads : List Name} (keeps : p.KeepsBig)
    (numbers : ∀ d : LetDecl .impure, numeric P reads d = true → BigLet p ids d)
    {j : JoinEnv} {s : (model p).State} {c : Code .impure} {result : ExecResult (model p)}
    (run : Exec (model p) j s c result) :
    check P reads ids n c = true → State.HeapBelowNext s ∧ State.DropsBig s ids →
    ∀ {v : Value} {t : State}, result = .returned v t → t.NumericConstructor n v := by
  induction run with
  | @letStep s t v j next result d eval rest ih =>
    intro ok held
    simp only [check] at ok
    split at ok
    · obtain ⟨same, ctor⟩ := last_sound ok held.2 eval
      cases rest with
      | «return» read =>
        change State.read (State.write t d.fvarId v) _ = some _ at read
        erw [State.read_write, ite_eq_left same] at read
        cases read
        intro _ _ eq
        cases eq
        exact ctor
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at ok
      have numeric : BigLet p ids d := by
        rcases ok.1 with fresh | big
        · exact BigLet.of_fresh fun id member => of_decide_eq_true (List.all_eq_true.mp fresh id member)
        · exact numbers d big
      intro _ _ eq
      exact ih ok.2 (State.DropsBig.letPreserves_bigLet keeps numeric _ _ _ held eval) eq
  | _ => simp [check]

/-- Infer the locals to protect from the final constructor. Their order and
multiplicity are immaterial to the numeric property. -/
def fieldIds : Code .impure → List FVarId
  | .let d next => match next with
    | .return _ => match d.value with
      | .ctor _ args => args.toList.filterMap fun a => match a with
        | .fvar x => some x
        | _ => none
      | _ => []
    | _ => fieldIds next
  | _ => []

/-- A successful check proves the returned object has numeric fields in every
closed execution of the module, including calls that read stored values. -/
theorem closedCall {P : List (Decl .impure)} {reads : List Name}
    {stored : Name → Option Value} (storedReads : ∀ name, (stored name).isSome = true → name ∈ reads)
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {d : Decl .impure} (mem : d ∈ P) (unique : (P.map (·.name)).Nodup)
    (notExtern : d.name ∉ Source.primNames) (unread : d.name ∉ reads)
    {body : Code .impure} (bodyEq : d.value = .code body) {n : Nat}
    (checked : check P reads (fieldIds body) n body = true)
    {s t : State} {args : List Value} {v : Value}
    (call : ((Source.Model.prims.withWarmCells stored).closeCalls P).call d.name args s t v)
    (bound : s.HeapBelowNext)
    (big : s.BigParams (fieldIds body) d.params.toList args) :
    t.NumericConstructor n v := by
  have outside : ∀ name, name ∉ reads → stored name = none := by
    intro name h
    cases heq : stored name with
    | none => rfl
    | some _ => exact absurd (storedReads name (by simp [heq])) h
  let p := (Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P)
  have keeps := (Source.Model.prims_keepsBig.withWarmCells stored).withPartialApply
    (GlobalInfo.ofDecls P)
  let R := Source.closedCall (rt := model p) P p.call Source.Model.enter Source.Model.leave
  change R d.name args s t v at call
  rcases Source.closedCall_cases call with
    extern | ⟨member, found, named, actual, val, entry, out, binding, run, rfl⟩
  · change (Source.Model.prims.withWarmCells stored).call d.name args s t v at extern
    rw [Primitives.withWarmCells_call_other (outside _ unread)] at extern
    exact absurd (Source.Model.Prim.mem_primNames extern) notExtern
  obtain rfl := Source.eq_of_mem_of_name_eq unique found mem named
  cases val.symm.trans bodyEq
  have closed : ∀ f vs a b x, R f vs a b x →
      Source.closedCall (rt := model p) P p.call Source.Model.enter Source.Model.leave f vs a b x :=
    fun _ _ _ _ _ step => step
  apply sound (keeps.closedCall (fun step => keeps.call step) free closed) _ run checked
    (State.DropsBig.of_enter_bindParams binding bound big) rfl
  intro decl ok
  have numericStep := Bool.and_eq_true_iff.mp ok
  apply BigLet.of_bigCalls rfl closed numericStep.1
  intro name inputs eq values state later result step below address heap
  have other : name ∉ reads := by
    have := numericStep.2
    simpa [eq] using this
  change (Source.Model.prims.withWarmCells stored).call name values state later result at step
  rw [Primitives.withWarmCells_call_other (outside _ other)] at step
  exact Source.Model.Prim.bigAt step below heap

end NumericReturn

/-- The first `i` fields of a fresh numeric constructor have been retained.
A repeated child counts once per occurrence in the prefix. -/
structure RetainedPrefix (s : State) (parent : Address) (info : CtorInfo)
    (fields : List Value) (i : Nat) : Prop where
  lookup : s.heap parent = some (HeapObject.initialConstructor info fields)
  numeric : s.BigFieldsAt parent
  kept : KeptFields s (fields.take i)

/-- A returned constructor starts with no retained fields. Binding the result to
a local leaves the heap unchanged. -/
theorem State.NumericConstructor.start {s : State} {n : Nat} {v : Value}
    (result : s.NumericConstructor n v) (x : FVarId) :
    ∃ a info fields, v = .heap a ∧ fields.length = n ∧
      RetainedPrefix (s.write x v) a info fields 0 := by
  obtain ⟨a, info, fields, rfl, size, lookup, numeric⟩ := result
  exact ⟨a, info, fields, rfl, size, lookup, numeric, by simp [KeptFields]⟩

namespace RetainedPrefix

variable {s t u : State} {parent : Address} {info : CtorInfo} {fields : List Value} {i : Nat}

/-- Project and retain the next field. A numeric heap object cannot be its
own constructor parent. Its increment therefore keeps the parent header, and
`KeptFields.retain` handles aliases with previously retained children. -/
theorem step (pre : RetainedPrefix s parent info fields i)
    {v : Value} {check : Bool} {x : FVarId}
    (projection : ObjectProjection i (.heap parent) s t v)
    (inc : Increment v 1 check false (t.write x v) u)
    (live : ∀ a obj, v = .heap a → t.heap a = some obj →
      obj.header.references = .uncounted ∨ obj.header.references = .stuck ∨
        ∃ n, obj.header.references = .singleThreaded n ∧ 0 < n) :
    RetainedPrefix u parent info fields (i+1) := by
  cases projection with
  | constructor lookup payload read =>
    cases Option.some.inj (pre.lookup.symm.trans lookup)
    cases payload
    have kept := (pre.kept.of_heap_eq (t := s.write x v) rfl).retain inc live
    have next : fields.take (i+1) = fields.take i ++ [v] := by rw [List.take_add_one, read]; rfl
    rw [← next] at kept
    refine ⟨?_, ?_, kept⟩
    · cases inc with
      | taggedChecked => exact pre.lookup
      | @heap obj child _ _ _ found =>
        have distinct : parent ≠ child := by
          rintro rfl
          obtain ⟨_, impossible⟩ := (pre.numeric.field pre.lookup rfl read).2 pre.lookup
          cases impossible
        simpa [State.replaceObject, Heap.insert, distinct] using pre.lookup
    · have mpz : MpzKeptBelow (s.write x v) u := by
        cases inc with
        | taggedChecked => exact MpzKeptBelow.refl _
        | @heap obj _ _ _ _ found =>
          exact (MpzKept.replaceObject
            (replacement := obj.withReferences (obj.header.references.increment 1))
            found (fun _ same => same)).below (Nat.le_refl _)
      exact State.BigFieldsAt.kept (state := s.write x v) pre.numeric mpz inc.fieldsKeptBelow

/-- The final prefix discharges the cascade premise of the counted
`lean_dec_ref` rule. The parent is exclusive and none of its children is freed. -/
theorem cascade (pre : RetainedPrefix s parent info fields fields.length) :
    ∃ object xs words bytes, s.heap parent = some object ∧
      object.header.references = .singleThreaded 1 ∧
      object.payload = .constructor xs words bytes ∧ KeptFields s xs :=
  ⟨_, _, _, _, pre.lookup, rfl, rfl, by simpa using pre.kept⟩

/-- Numeric temporaries may be dropped after the call and before projections.
Their release has no children. In particular it never frees the constructor,
even when a temporary aliases one of its fields. -/
theorem dropNumeric (pre : RetainedPrefix s parent info fields 0)
    {v : Value} {check : Bool}
    (numeric : ∀ a, v = .heap a → s.BigAt a)
    (dec : ReferenceDecrement v 1 check false none s t) :
    RetainedPrefix t parent info fields 0 := by
  have big := pre.numeric.kept
    (dec.mpzKept.below (Nat.le_of_eq dec.preserves_next.symm)) dec.fieldsKeptBelow
  refine ⟨?_, big, by simp [KeptFields]⟩
  cases dec with
  | taggedChecked => exact pre.lookup
  | genericHeap _ release =>
    have distinct : ∀ a, s.BigAt a → parent ≠ a := by
      rintro _ mpz rfl
      obtain ⟨_, empty⟩ := mpz.2 pre.lookup
      cases empty
    have atAddr := numeric _ rfl
    have ne := distinct _ atAddr
    cases release with
    | tail first rest =>
      cases first with
      | uncounted =>
        cases rest with
        | refl => exact pre.lookup
        | tail step => cases step
      | nonfinal =>
        cases rest with
        | refl => simpa [State.replaceObject, Heap.insert, ne] using pre.lookup
        | tail step => cases step
      | final found _ children =>
        obtain ⟨_, payload⟩ := atAddr.2 found
        rw [payload] at children
        cases children
        cases rest with
        | refl => simpa [State.eraseObject, Heap.erase, ne] using pre.lookup
        | tail step => cases step

/-- The closing release keeps the projected numeric facts. This discharges
the postcondition of a counted release at the retained field values. -/
theorem released (pre : RetainedPrefix s parent info fields fields.length)
    (release : SynchronousRelease [.heap parent] s [] t) :
    t.BigValues fields := by
  intro v mem a eq
  subst v
  have big := pre.numeric.2 pre.lookup (field := a) ⟨fields, _, _, rfl, mem⟩
  exact big.kept ((MpzKept.of_payloads release.payloads).below
    (Nat.le_of_eq release.preserves_next.symm))

/-- The ordinary retained-field premise of the counted call rule follows from
the same prefix. The local name is read in the actual state before release. -/
theorem decrementKept (pre : RetainedPrefix s parent info fields fields.length)
    {x : FVarId} (read : s.read x = some (.heap parent)) :
    CertiLean.CompCert.V318.Concrete.Runtime.DecrementKept x s := by
  intro address object root lookup _
  cases root.symm.trans read
  cases Option.some.inj (lookup.symm.trans pre.lookup)
  exact ⟨_, _, _, rfl, by simpa using pre.kept⟩

end RetainedPrefix
end CertiLean.Runtime
