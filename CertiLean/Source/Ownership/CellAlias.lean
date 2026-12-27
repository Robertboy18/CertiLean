/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Backed
public import CertiLean.Source.Ownership.ReuseArms

/-!
# The readers of an exclusive cell

When a variable `x` holds a token of a cell whose count is `1`, the code may reuse the cell once
the token of `x` is gone. This module proves, for every program, that every other variable that
the checker considers alive and that reads the cell is a borrow without a token backed through
`x`, so it is no longer alive once `x` is not:

* `BackedThrough state x y`: `y` is a borrow without a token whose backers reach `x` through
  borrows without a token;
* `aliveWithFuel_succ` and `aliveWithFuel_mono`: more fuel keeps a variable alive;
* `BackedThrough.not_alive`: once `x` is not alive, no variable backed through it is alive;
* `Descends.heapOwnedCount_pos`: a strict descent from a present root into a cell is an incoming
  heap edge of the cell; `Backs.not_cell`: a cell with the count `1`, no frame count and no
  incoming edge is backed by no frame root;
* `Tracks.cellAlias`: with `Tracks`, `Backed` and `ChildrenPresent` and no reuse cells, when `x`
  holds a token of a cell with the count `1`, every other alive variable that reads the cell is
  backed through `x`.

When the code drops fields of such a cell, an object that only the cell pointed to may be freed
while the cell still lists it, so `ChildrenPresent` fails. The module also proves what remains:

* `ChildrenPresentExcept counted cell`: the condition of `ChildrenPresent` for every object but
  the one at `cell`; `ChildrenPresent.except`: `ChildrenPresent` gives it at every cell;
* `Descends.present_or_child`, `Backs.present_or_child` and `Backed.alivePresent_or_child`: a
  descendant of a present root, a backed value and the value of every alive variable is a
  present object, not an object, or a descendant of a synchronous child of the object at `cell`;
* `Descends.heapOwnedCountExcept_pos`: a strict descent into `target` is an incoming heap edge
  of `target` from outside `cell`, or `target` is a child of the object at `cell`, or the source
  of the last edge descends from such a child.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `BackedThrough state x y`: `y` is a borrow without a token, and `x` is one of its backers,
directly or through backers that are borrows without a token. -/
inductive BackedThrough (state : Ownership.State) (x : FVarId) : FVarId → Prop
  | direct {y : FVarId} {var : Var} {backers : List FVarId} :
      state.get? y = some var → var.kind = .borrowed backers 0 → x ∈ backers →
      BackedThrough state x y
  | trans {y z : FVarId} {var : Var} {backers : List FVarId} :
      BackedThrough state x z → state.get? y = some var →
      var.kind = .borrowed backers 0 → z ∈ backers → BackedThrough state x y

/-- More fuel keeps a variable alive. -/
theorem aliveWithFuel_succ {state : Ownership.State} :
    ∀ {fuel : Nat} {x : FVarId}, aliveWithFuel state fuel x = true →
      aliveWithFuel state (fuel + 1) x = true
  | 0, _, h => by simp [aliveWithFuel] at h
  | fuel + 1, x, h => by
      simp only [aliveWithFuel] at h ⊢
      cases hget : State.get? state x with
      | none => simp [hget] at h
      | some var =>
          simp only [hget] at h ⊢
          cases hkind : var.kind with
          | borrowed backers n =>
              simp only [hkind, Bool.or_eq_true, List.all_eq_true] at h ⊢
              rcases h with h | h
              · exact .inl h
              · exact .inr fun z hz => aliveWithFuel_succ (h z hz)
          | _ => first | rfl | (rw [hkind] at h; exact h)

/-- A borrow without a token with a backer that is not alive is not alive. -/
theorem alive_eq_false_of_backer {state : Ownership.State} {y z : FVarId} {var : Var}
    {backers : List FVarId} (hget : state.get? y = some var)
    (hkind : var.kind = .borrowed backers 0) (hz : z ∈ backers)
    (hdead : state.alive z = false) : state.alive y = false := by
  unfold State.alive at hdead ⊢
  simp only [aliveWithFuel, hget, hkind, Nat.lt_irrefl, decide_false, Bool.false_or]
  cases hall : backers.all (aliveWithFuel state state.length) with
  | false => rfl
  | true =>
      rw [List.all_eq_true] at hall
      rw [aliveWithFuel_succ (hall z hz)] at hdead
      cases hdead

/-- No variable backed through a variable that is not alive is alive. -/
theorem BackedThrough.not_alive {state : Ownership.State} {x y : FVarId}
    (hx : state.alive x = false) (h : BackedThrough state x y) : state.alive y = false := by
  induction h with
  | direct hget hkind hmem => exact alive_eq_false_of_backer hget hkind hmem hx
  | trans _ hget hkind hmem ih => exact alive_eq_false_of_backer hget hkind hmem ih

/-- Fuel only adds alive variables. -/
theorem aliveWithFuel_mono {state : Ownership.State} {fuel fuel' : Nat} {x : FVarId}
    (hle : fuel ≤ fuel') (h : aliveWithFuel state fuel x = true) :
    aliveWithFuel state fuel' x = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact aliveWithFuel_succ ih

/-- A strict descent from a present root to the cell is an incoming heap edge of the cell. -/
theorem Descends.heapOwnedCount_pos {counted : Runtime.State} {root : Runtime.Value}
    {cell : Address} (h : Descends counted root (.heap cell)) (hne : root ≠ .heap cell)
    (hchildren : ChildrenPresent counted) (hbelow : counted.HeapBelowNext)
    (hroot : ∀ address, root = .heap address → (counted.heap address).isSome) :
    0 < counted.heapOwnedCountExcept [] cell := by
  cases h with
  | refl => exact absurd rfl hne
  | child hsource _ hchild =>
      obtain ⟨object, hlookup⟩ :=
        Option.isSome_iff_exists.mp (hsource.present hchildren hroot _ rfl)
      obtain ⟨children, hsync, hmem⟩ := hchild object hlookup
      exact heapOwnedCountExcept_pos_of_mem hbelow List.not_mem_nil hlookup hsync hmem

/-- A cell with the count `1`, no frame count and no incoming edge is backed by no frame root
and by no persistent value. -/
theorem Backs.not_cell {counted : Runtime.State} {frame : List Runtime.Value} {cell : Address}
    {object : HeapObject} (hchildren : ChildrenPresent counted) (hbelow : counted.HeapBelowNext)
    (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hframe : ownedAddressCount cell frame = 0)
    (hedges : counted.heapOwnedCountExcept [] cell = 0)
    (hlive : ∀ address, Runtime.Value.heap address ∈ frame → (counted.heap address).isSome)
    (h : Backs counted frame (.heap cell)) : False := by
  obtain ⟨root, hroot, hdescends⟩ := h
  rcases Classical.em (root = .heap cell) with hne | hne
  · subst hne
    rcases hroot with hmem | hpersistent
    · have := ownedAddressCount_pos_of_mem hmem
      omega
    · obtain ⟨object', hlookup', hreferences⟩ := hpersistent cell rfl
      rw [hlookup] at hlookup'
      cases hlookup'
      rw [hexclusive] at hreferences
      cases hreferences
  · have hpos := hdescends.heapOwnedCount_pos hne hchildren hbelow fun address haddress => by
      subst haddress
      rcases hroot with hmem | hpersistent
      · exact hlive address hmem
      · obtain ⟨object', hlookup', -⟩ := hpersistent address rfl
        rw [hlookup']
        rfl
    omega

/-- **The readers of an exclusive cell are backed through its token.** When `x` holds a token
of `.heap cell` and the counted object at `cell` has the count `1`, every other alive variable
of the checker state that reads `.heap cell` is a borrow without a token backed through `x`.
This holds for every checker state, frame and pair of states with `Tracks`, `Backed` and
present children: a second token, a frame root at the cell, a persistent root or an edge into
the cell would raise its count to `2`. -/
theorem Tracks.cellAlias {byteOrder : ByteOrder} {state : Ownership.State}
    {frame : List Runtime.Value} {logical counted : Runtime.State} {x : FVarId} {xvar : Var}
    {cell : Address} {object : HeapObject}
    (htracks : Tracks byteOrder state frame [] logical counted)
    (hbacked : Backed state frame logical counted) (hchildren : ChildrenPresent counted)
    (hx : state.get? x = some xvar) (hxtokens : 0 < xvar.kind.tokens)
    (hxread : logical.read x = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1) :
    ∀ y, (state.get? y).isSome → y ≠ x → state.alive y = true →
      logical.read y = some (.heap cell) → BackedThrough state x y := by
  have hcount := htracks.covers cell object 1 hlookup (by rw [hexclusive]; rfl)
  rw [ownedAddressCount_append] at hcount
  have hcountOf : ∀ (y : FVarId) (var : Var), logical.read y = some (.heap cell) →
      ownedAddressCount cell (varTokens logical y var) = var.kind.tokens := by
    intro y var hread
    simp only [varTokens, hread]
    rw [ownedAddressCount_replicate_heap]
    simp
  have hxle := ownedAddressCount_varTokens_le logical cell hx
  rw [hcountOf x xvar hxread] at hxle
  have hframe : ownedAddressCount cell frame = 0 := by omega
  have hedges : counted.heapOwnedCountExcept [] cell = 0 := by omega
  have hother : ∀ y var, y ≠ x → state.get? y = some var → logical.read y = some (.heap cell) →
      var.kind.tokens = 0 := by
    intro y var hne hy hread
    have hle := ownedAddressCount_varTokens_add_le logical cell (fun h => hne h.symm) hx hy
    rw [hcountOf x xvar hxread, hcountOf y var hread] at hle
    omega
  have huncounted : ¬ counted.Persistent (.heap cell) := fun hpersistent => by
    obtain ⟨object', hlookup', hreferences⟩ := hpersistent cell rfl
    rw [hlookup] at hlookup'
    cases hlookup'
    rw [hexclusive] at hreferences
    cases hreferences
  have hlive : ∀ address, Runtime.Value.heap address ∈ frame → (counted.heap address).isSome :=
    fun address hmem => htracks.live address (List.mem_append_right _ hmem)
  have hpresent := hbacked.alivePresent htracks hchildren
  have hnot : Backs counted frame (.heap cell) → False :=
    Backs.not_cell hchildren htracks.below hlookup hexclusive hframe hedges hlive
  suffices hfuel : ∀ fuel, fuel ≤ state.length + 1 → ∀ y var, state.get? y = some var →
      y ≠ x → aliveWithFuel state fuel y = true → logical.read y = some (.heap cell) →
      BackedThrough state x y by
    intro y hsome hne halive hread
    obtain ⟨var, hy⟩ := Option.isSome_iff_exists.mp hsome
    exact hfuel _ (Nat.le_refl _) y var hy hne halive hread
  intro fuel
  induction fuel with
  | zero => intro _ y var _ _ h; simp [aliveWithFuel] at h
  | succ fuel ih =>
    intro hfuel y var hy hne halive hread
    have htok := hother y var hne hy hread
    have hkb := hbacked (y, var) (mem_of_get? hy) _ hread
    simp only [aliveWithFuel, hy] at halive
    cases hkind : var.kind with
    | owned n =>
        rw [hkind] at htok halive
        simp only [Kind.tokens] at htok
        subst htok
        simp at halive
    | scalar =>
        exact absurd ((htracks.values _ (mem_of_get? hy) _ hread).noCounted (.inl hkind))
          huncounted
    | persistent =>
        exact absurd ((htracks.values _ (mem_of_get? hy) _ hread).noCounted (.inr hkind))
          huncounted
    | token flag origin size =>
        rw [hkind] at hkb
        exact (hnot hkb).elim
    | flag =>
        rw [hkind] at hkb
        exact (hnot hkb).elim
    | borrowed backers n =>
        rw [hkind] at htok halive hkb
        simp only [Kind.tokens] at htok
        subst htok
        simp only [Nat.lt_irrefl, decide_false, Bool.false_or, List.all_eq_true] at halive
        rcases hkb with hbacks | ⟨z, hz, hzkey, zvalue, hzread, hdescends⟩
        · exact (hnot hbacks).elim
        · rcases Classical.em (zvalue = .heap cell) with hzv | hzv
          · subst hzv
            rcases Classical.em (z = x) with hzx | hzx
            · subst hzx
              exact .direct hy hkind hz
            · obtain ⟨⟨z', varz⟩, hzmem, rfl⟩ := List.mem_map.mp hzkey
              exact .trans (ih (by omega) z' varz (get?_of_mem htracks.nodup hzmem) hzx
                (halive _ hz) hzread) hy hkind hz
          · have hzalive : state.alive z = true :=
              aliveWithFuel_mono (by omega) (halive z hz)
            have hpos := hdescends.heapOwnedCount_pos hzv hchildren htracks.below
              fun address haddress => by
                subst haddress
                exact hpresent z hzalive address ((htracks.rel.read z).trans hzread)
            omega


/-- Every object of `counted` other than the one at `cell` has synchronous children, and they are
tagged values or present objects. -/
def ChildrenPresentExcept (counted : Runtime.State) (cell : Address) : Prop :=
  ∀ address object, address ≠ cell → counted.heap address = some object →
    ∃ children, object.payload.synchronousChildren? = some children ∧
      ∀ value ∈ children, PresentValue counted value

/-- With the children of every object but `cell` present, a heap descendant of a root that is not
an absent object is present, or it descends from a synchronous child of the object at `cell`. -/
theorem Descends.present_or_child {counted : Runtime.State} {root value : Runtime.Value}
    {cell : Address} (h : Descends counted root value)
    (hchildren : ChildrenPresentExcept counted cell)
    (hroot : ∀ address, root = .heap address → (counted.heap address).isSome) :
    (∀ address, value = .heap address → (counted.heap address).isSome) ∨
      ∃ object children, counted.heap cell = some object ∧
        object.payload.synchronousChildren? = some children ∧
        ∃ child ∈ children, Descends counted child value := by
  induction h with
  | refl => exact .inl hroot
  | @child address value _ hbelow hchild ih =>
      rcases ih with ih | ⟨object, children, hlookup, hsync, child, hmem, hdescends⟩
      · obtain ⟨object, hlookup⟩ := Option.isSome_iff_exists.mp (ih address rfl)
        obtain ⟨children, hsync, hvalue⟩ := hchild object hlookup
        rcases Classical.em (address = cell) with rfl | hne
        · exact .inr ⟨object, children, hlookup, hsync, value, hvalue, .refl⟩
        · obtain ⟨children', hsync', hpresent⟩ := hchildren address object hne hlookup
          rw [hsync] at hsync'
          cases hsync'
          refine .inl fun address' heq => ?_
          have hvalue' := hpresent value hvalue
          subst heq
          exact hvalue'
      · exact .inr ⟨object, children, hlookup, hsync, child, hmem, .child hdescends hbelow hchild⟩

/-- `ChildrenPresent` gives `ChildrenPresentExcept` at every cell. -/
theorem ChildrenPresent.except {counted : Runtime.State} (h : ChildrenPresent counted)
    (cell : Address) : ChildrenPresentExcept counted cell :=
  fun address object _ hlookup => h address object hlookup

/-- `Backs` with the children of every object but `cell` present and present roots: the value is
a present object, not an object, or it descends from a synchronous child of the object at
`cell`. -/
theorem Backs.present_or_child {counted : Runtime.State} {roots : List Runtime.Value}
    {value : Runtime.Value} {cell : Address} (h : Backs counted roots value)
    (hchildren : ChildrenPresentExcept counted cell)
    (hroots : ∀ address, Runtime.Value.heap address ∈ roots → (counted.heap address).isSome) :
    (∀ address, value = .heap address → (counted.heap address).isSome) ∨
      ∃ object children, counted.heap cell = some object ∧
        object.payload.synchronousChildren? = some children ∧
        ∃ child ∈ children, Descends counted child value := by
  obtain ⟨root, hroot, hdescends⟩ := h
  refine hdescends.present_or_child hchildren fun address heq => ?_
  rcases hroot with hmem | hpersistent
  · exact hroots address (heq ▸ hmem)
  · obtain ⟨object, hlookup, _⟩ := hpersistent address heq
    simp [hlookup]

/-- `Backed.alivePresent` with the children of every object but `cell` present: every variable
that the checker considers alive and that points to an object points to a present one, or to a
descendant of a synchronous child of the object at `cell`. -/
theorem Backed.alivePresent_or_child {byteOrder : ByteOrder} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    {cell : Address} (htracks : Tracks byteOrder state frame cells logical counted)
    (h : Backed state frame logical counted) (hchildren : ChildrenPresentExcept counted cell) :
    ∀ x, state.alive x = true → ∀ address, counted.read x = some (.heap address) →
      (counted.heap address).isSome ∨ ∃ object children, counted.heap cell = some object ∧
        object.payload.synchronousChildren? = some children ∧
        ∃ child ∈ children, Descends counted child (.heap address) :=
  fun x halive address hread =>
    ((h.backs htracks.values _ x halive _ ((htracks.rel.read x).symm.trans hread)).present_or_child
      hchildren htracks.live).imp (fun hpresent => hpresent address rfl) id

/-- A strict descent from a root that is not an absent object to `.heap target`, with the
children of every object but `cell` present: `target` has an incoming heap edge from outside
`cell`, or it is a synchronous child of the object at `cell`, or the source of the last edge
descends from such a child. -/
theorem Descends.heapOwnedCountExcept_pos {counted : Runtime.State} {root : Runtime.Value}
    {cell target : Address} (h : Descends counted root (.heap target))
    (hne : root ≠ .heap target) (hchildren : ChildrenPresentExcept counted cell)
    (hbelow : counted.HeapBelowNext)
    (hroot : ∀ address, root = .heap address → (counted.heap address).isSome) :
    0 < counted.heapOwnedCountExcept [cell] target ∨
      (∃ object children, counted.heap cell = some object ∧
        object.payload.synchronousChildren? = some children ∧ .heap target ∈ children) ∨
      ∃ source, Descends counted root (.heap source) ∧ ∃ object children,
        counted.heap cell = some object ∧ object.payload.synchronousChildren? = some children ∧
        ∃ child ∈ children, Descends counted child (.heap source) := by
  cases h with
  | refl => exact absurd rfl hne
  | @child source _ hsource _ hchild =>
      rcases hsource.present_or_child hchildren hroot with hpresent | hdescends
      · obtain ⟨object, hlookup⟩ := Option.isSome_iff_exists.mp (hpresent source rfl)
        obtain ⟨children, hsync, hmem⟩ := hchild object hlookup
        rcases Classical.em (source = cell) with rfl | hcell
        · exact .inr (.inl ⟨object, children, hlookup, hsync, hmem⟩)
        · exact .inl (heapOwnedCountExcept_pos_of_mem hbelow (by simpa using hcell) hlookup hsync
            hmem)
      · exact .inr (.inr ⟨source, hsource, hdescends⟩)

end CertiLean.Source.Ownership.Invariant
