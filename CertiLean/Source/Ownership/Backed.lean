/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Values

/-!
# The objects that the usable variables of the checker reach

A call that consumes an owned argument may free its object, and a variable of the caller that
points into that object then points to a freed one; the checker no longer considers it alive
(`State.alive`). This module proves, for every program, that the variables the checker considers
alive point to present objects, from an invariant that changes of counts, allocations and calls
keep:

* `Descends counted root value`: `value` is `root`, or a synchronous child
  (`Payload.synchronousChildren?`) of an object below `next` that descends from `root` and has
  that child whenever it is present (`Descends.trans`);
* `Descends.present`: when the children of every object are present (`ChildrenPresent`), every
  heap descendant of a root that is not an absent object is present;
* `Keeps counted counted'`: `next` does not decrease, every object of `counted'` below the old
  `next` is an object of `counted` with the same synchronous children, and persistent values stay
  persistent (`Keeps.refl`, `Keeps.trans`, from `State.Retains`, from equal objects below
  `next`); `Descends.keep` and `Backs.keep` transfer along it;
* `Backs counted roots value`: `value` descends from one of `roots` or from a persistent value;
* `Backed state frame logical counted`: the value of every borrowed variable of `state` is
  backed by the frame or descends from the value of one of its backers, and the value of every
  token or flag is backed by the frame (`KindBacked`); a new variable (`Backed.cons`), a new
  record of a variable with the same backers (`Backed.set`) and `Keeps` (`Backed.keep`) keep it;
* `Backed.backs`: then the value of every alive variable is backed by the tokens of the checker
  state and the frame (induction on the fuel of `aliveWithFuel`);
* `Backed.alivePresent`: with `Tracks` and `ChildrenPresent`, every alive variable that points to
  an object points to a present one (`AlivePresent`).
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `AlivePresent state counted`: every local that the checker state `state` still lets the code
use (`State.alive`) and that points to an object of `counted` points to a present object. -/
def AlivePresent (state : Ownership.State) (counted : Runtime.State) : Prop :=
  ∀ x, state.alive x = true → ∀ address, counted.read x = some (.heap address) →
    (counted.heap address).isSome

/-- `Descends counted root value`: `value` is `root`, or a synchronous child of an object below
`next` that descends from `root`, whenever that object is present. -/
inductive Descends (counted : Runtime.State) (root : Runtime.Value) : Runtime.Value → Prop
  | refl : Descends counted root root
  | child {address : Address} {value : Runtime.Value} :
      Descends counted root (.heap address) → address < counted.next →
      (∀ object, counted.heap address = some object → ∃ children,
        object.payload.synchronousChildren? = some children ∧ value ∈ children) →
      Descends counted root value

/-- `Descends` is transitive. -/
theorem Descends.trans {counted : Runtime.State} {root middle value : Runtime.Value}
    (hfirst : Descends counted root middle) (hsecond : Descends counted middle value) :
    Descends counted root value := by
  induction hsecond with
  | refl => exact hfirst
  | child _ hbelow hchild ih => exact .child ih hbelow hchild

/-- With `ChildrenPresent`, every heap descendant of a root that is not an absent object is
present. -/
theorem Descends.present {counted : Runtime.State} {root value : Runtime.Value}
    (h : Descends counted root value) (hchildren : ChildrenPresent counted)
    (hroot : ∀ address, root = .heap address → (counted.heap address).isSome) :
    ∀ address, value = .heap address → (counted.heap address).isSome := by
  induction h with
  | refl => exact hroot
  | @child address value _ _ hchild ih =>
      intro address' hvalue
      obtain ⟨object, hlookup⟩ := Option.isSome_iff_exists.mp (ih address rfl)
      obtain ⟨children, hsync, hmem⟩ := hchild object hlookup
      obtain ⟨children', hsync', hpresent⟩ := hchildren address object hlookup
      rw [hsync] at hsync'
      cases hsync'
      have hvalue' := hpresent value hmem
      subst hvalue
      exact hvalue'

/-- `Keeps counted counted'`: `next` does not decrease, every object of `counted'` below the old
`next` is the object of `counted` at the same address with the same synchronous children, and
every persistent value stays persistent. -/
structure Keeps (counted counted' : Runtime.State) : Prop where
  next : counted.next ≤ counted'.next
  children : ∀ address object', address < counted.next → counted'.heap address = some object' →
    ∃ object, counted.heap address = some object ∧
      object'.payload.synchronousChildren? = object.payload.synchronousChildren?
  persistent : ∀ value, counted.Persistent value → counted'.Persistent value

/-- A state with the same objects and the same `next` keeps them. -/
theorem Keeps.of_heap {counted counted' : Runtime.State} (hheap : counted'.heap = counted.heap)
    (hnext : counted'.next = counted.next) : Keeps counted counted' :=
  ⟨Nat.le_of_eq hnext.symm, fun _ object' _ hlookup => ⟨object', hheap ▸ hlookup, rfl⟩,
    fun _ hvalue address heq => by
      obtain ⟨object, hlookup, huncounted⟩ := hvalue address heq
      exact ⟨object, hheap ▸ hlookup, huncounted⟩⟩

/-- Every state keeps its objects. -/
theorem Keeps.refl (counted : Runtime.State) : Keeps counted counted :=
  .of_heap rfl rfl

/-- `Keeps` is transitive. -/
theorem Keeps.trans {first second third : Runtime.State} (h : Keeps first second)
    (h' : Keeps second third) : Keeps first third :=
  ⟨Nat.le_trans h.next h'.next, fun address object'' hbelow hlookup => by
    obtain ⟨object', hlookup', heq'⟩ :=
      h'.children address object'' (Nat.lt_of_lt_of_le hbelow h.next) hlookup
    obtain ⟨object, hlookup, heq⟩ := h.children address object' hbelow hlookup'
    exact ⟨object, hlookup, heq'.trans heq⟩,
    fun value hvalue => h'.persistent value (h.persistent value hvalue)⟩

/-- A state that retains the objects of another (`State.Retains`) keeps them. -/
theorem Keeps.retains {counted counted' : Runtime.State} (h : counted.Retains counted') :
    Keeps counted counted' :=
  ⟨Nat.le_of_eq h.next.symm, fun address object' _ hlookup => by
    obtain ⟨object, references, hlookup', rfl⟩ := h.objects address object' hlookup
    exact ⟨object, hlookup', rfl⟩,
    fun _ hvalue address heq => by
      obtain ⟨object, hlookup, huncounted⟩ := hvalue address heq
      exact ⟨object, h.uncounted address object hlookup huncounted, huncounted⟩⟩

/-- A state with the objects of `counted` below its `next` and a `next` that does not decrease
keeps the objects of `counted` when they lie below `next`. -/
theorem Keeps.of_below {counted counted' : Runtime.State} (hbelow : counted.HeapBelowNext)
    (hnext : counted.next ≤ counted'.next)
    (hheap : ∀ address, address < counted.next → counted'.heap address = counted.heap address) :
    Keeps counted counted' :=
  ⟨hnext, fun address object' hlt hlookup => ⟨object', (hheap address hlt) ▸ hlookup, rfl⟩,
    fun _ hvalue address heq => by
      obtain ⟨object, hlookup, huncounted⟩ := hvalue address heq
      exact ⟨object, (hheap address (hbelow address object hlookup)).trans hlookup, huncounted⟩⟩

/-- Allocating an object in a state whose objects lie below `next` keeps its objects. -/
theorem Keeps.allocate {counted : Runtime.State} (hbelow : counted.HeapBelowNext)
    (object : HeapObject) : Keeps counted (counted.allocate object).1 :=
  .of_below hbelow (Nat.le_succ _) fun address hlt =>
    counted.allocate_preserves_lookup object address (Nat.ne_of_lt hlt)

/-- `Descends` passes along `Keeps`. -/
theorem Descends.keep {counted counted' : Runtime.State} {root value : Runtime.Value}
    (h : Descends counted root value) (hkeep : Keeps counted counted') :
    Descends counted' root value := by
  induction h with
  | refl => exact .refl
  | child _ hbelow hchild ih =>
      refine .child ih (Nat.lt_of_lt_of_le hbelow hkeep.next) fun object' hlookup => ?_
      obtain ⟨object, hlookup', heq⟩ := hkeep.children _ object' hbelow hlookup
      rw [heq]
      exact hchild object hlookup'

/-- `Backs counted roots value`: `value` descends from one of `roots` or from a persistent
value. -/
def Backs (counted : Runtime.State) (roots : List Runtime.Value) (value : Runtime.Value) : Prop :=
  ∃ root, (root ∈ roots ∨ counted.Persistent root) ∧ Descends counted root value

/-- A persistent value is backed by any roots. -/
theorem Backs.persistent {counted : Runtime.State} {roots : List Runtime.Value}
    {value : Runtime.Value} (h : counted.Persistent value) : Backs counted roots value :=
  ⟨value, .inr h, .refl⟩

/-- `Backs` passes to more roots. -/
theorem Backs.mono {counted : Runtime.State} {roots roots' : List Runtime.Value}
    {value : Runtime.Value} (h : Backs counted roots value)
    (hroots : ∀ root ∈ roots, root ∈ roots') : Backs counted roots' value := by
  obtain ⟨root, hroot, hdescends⟩ := h
  exact ⟨root, hroot.imp (hroots root) id, hdescends⟩

/-- A descendant of a backed value is backed. -/
theorem Backs.descends {counted : Runtime.State} {roots : List Runtime.Value}
    {middle value : Runtime.Value} (h : Backs counted roots middle)
    (hdescends : Descends counted middle value) : Backs counted roots value := by
  obtain ⟨root, hroot, hfirst⟩ := h
  exact ⟨root, hroot, hfirst.trans hdescends⟩

/-- `Backs` passes along `Keeps`. -/
theorem Backs.keep {counted counted' : Runtime.State} {roots : List Runtime.Value}
    {value : Runtime.Value} (h : Backs counted roots value) (hkeep : Keeps counted counted') :
    Backs counted' roots value := by
  obtain ⟨root, hroot, hdescends⟩ := h
  exact ⟨root, hroot.imp id (hkeep.persistent root), hdescends.keep hkeep⟩

/-- With `ChildrenPresent`, a value backed by roots whose objects are present is not an absent
object. -/
theorem Backs.present {counted : Runtime.State} {roots : List Runtime.Value}
    {value : Runtime.Value} (h : Backs counted roots value) (hchildren : ChildrenPresent counted)
    (hroots : ∀ address, Runtime.Value.heap address ∈ roots → (counted.heap address).isSome) :
    ∀ address, value = .heap address → (counted.heap address).isSome := by
  obtain ⟨root, hroot, hdescends⟩ := h
  refine hdescends.present hchildren fun address heq => ?_
  rcases hroot with hmem | hpersistent
  · exact hroots address (heq ▸ hmem)
  · obtain ⟨object, hlookup, _⟩ := hpersistent address heq
    simp [hlookup]

/-- What `Backed` asks of a variable of kind `kind` with value `value`, where `keys` are the
variables of the checker state: a borrow is backed by the frame or descends from the value of one
of its backers; a token or flag is backed by the frame; nothing for the other kinds. -/
def KindBacked (keys : List FVarId) (frame : List Runtime.Value) (logical counted : Runtime.State) :
    Kind → Runtime.Value → Prop
  | .borrowed backers _, value => Backs counted frame value ∨ ∃ backer ∈ backers, backer ∈ keys ∧
      ∃ backerValue, logical.read backer = some backerValue ∧ Descends counted backerValue value
  | .token .., value | .flag, value => Backs counted frame value
  | _, _ => True

/-- `KindBacked` passes to more variables with the same values, a larger frame and along
`Keeps`. -/
theorem KindBacked.transfer {keys keys' : List FVarId} {frame frame' : List Runtime.Value}
    {logical logical' counted counted' : Runtime.State} {kind : Kind} {value : Runtime.Value}
    (h : KindBacked keys frame logical counted kind value) (hkeys : ∀ x ∈ keys, x ∈ keys')
    (hreads : ∀ x ∈ keys, logical'.read x = logical.read x)
    (hframe : ∀ value ∈ frame, value ∈ frame') (hkeep : Keeps counted counted') :
    KindBacked keys' frame' logical' counted' kind value := by
  cases kind with
  | borrowed backers n =>
      rcases h with hbacks | ⟨backer, hbacker, hkey, backerValue, hread, hdescends⟩
      · exact .inl ((hbacks.mono hframe).keep hkeep)
      · exact .inr ⟨backer, hbacker, hkeys backer hkey, backerValue,
          (hreads backer hkey).trans hread, hdescends.keep hkeep⟩
  | token flag origin size => exact (Backs.mono h hframe).keep hkeep
  | flag => exact (Backs.mono h hframe).keep hkeep
  | scalar | owned _ | persistent => trivial

/-- The kind of a new variable (`freshVar`), one token or a scalar, asks nothing of `KindBacked`. -/
theorem KindBacked.fresh {keys : List FVarId} {frame : List Runtime.Value}
    {logical counted : Runtime.State} {type : Expr} {value : Runtime.Value} :
    KindBacked keys frame logical counted (freshVar type).kind value := by
  unfold freshVar
  split <;> trivial

/-- `Backed state frame logical counted`: every variable of `state` with a value in `logical`
meets `KindBacked`. -/
def Backed (state : Ownership.State) (frame : List Runtime.Value) (logical counted : Runtime.State) :
    Prop :=
  ∀ entry ∈ state, ∀ value, logical.read entry.1 = some value →
    KindBacked (state.map (·.1)) frame logical counted entry.2.kind value

/-- `Backed` passes along `Keeps`. -/
theorem Backed.keep {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted counted' : Runtime.State} (h : Backed state frame logical counted)
    (hkeep : Keeps counted counted') : Backed state frame logical counted' :=
  fun entry hmem value hread =>
    (h entry hmem value hread).transfer (fun _ hx => hx) (fun _ _ => rfl) (fun _ hv => hv) hkeep

/-- `Backed` passes to a frame with more values. -/
theorem Backed.mono {state : Ownership.State} {frame frame' : List Runtime.Value}
    {logical counted : Runtime.State} (h : Backed state frame logical counted)
    (hframe : ∀ value ∈ frame, value ∈ frame') : Backed state frame' logical counted :=
  fun entry hmem value hread =>
    (h entry hmem value hread).transfer (fun _ hx => hx) (fun _ _ => rfl) hframe (.refl _)

/-- A new variable `x`, whose name no variable of `state` has, written in the logical state and
meeting `KindBacked`, keeps `Backed` along `Keeps`. -/
theorem Backed.cons {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted counted' : Runtime.State} {x : FVarId} {var : Var} {value : Runtime.Value}
    (h : Backed state frame logical counted) (hfresh : ∀ entry ∈ state, entry.1.name ≠ x.name)
    (hkeep : Keeps counted counted')
    (hvar : KindBacked (x :: state.map (·.1)) frame (logical.write x value) counted' var.kind
      value) :
    Backed ((x, var) :: state) frame (logical.write x value) counted' := by
  have hreads : ∀ y ∈ state.map (·.1), (logical.write x value).read y = logical.read y := by
    intro y hy
    obtain ⟨entry, hmem, rfl⟩ := List.mem_map.mp hy
    exact State.read_write_of_name_ne _ _ _ _ (hfresh entry hmem)
  intro entry hmem value' hread
  rcases List.mem_cons.mp hmem with rfl | hmem
  · simp only [State.read_write, ↓reduceIte, Option.some.injEq] at hread
    exact hread ▸ hvar
  · rw [hreads _ (List.mem_map_of_mem hmem)] at hread
    exact (h entry hmem value' hread).transfer (fun _ hy => List.mem_cons_of_mem _ hy) hreads
      (fun _ hv => hv) hkeep

/-- Setting a variable `x` that occurs once to a record whose kind meets `KindBacked` wherever
the old one does keeps `Backed`. -/
theorem Backed.set {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} {x : FVarId} {var var' : Var}
    (h : Backed state frame logical counted) (hnodup : (state.map (·.1)).Nodup)
    (hget : state.get? x = some var)
    (hkind : ∀ value, KindBacked (state.map (·.1)) frame logical counted var.kind value →
      KindBacked (state.map (·.1)) frame logical counted var'.kind value) :
    Backed (state.set x var') frame logical counted := by
  intro entry hmem value hread
  rw [keys_set]
  obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hmem
  by_cases hb : (entry'.1 == x) = true
  · have hx := (fvarId_beq_iff _ _).mp hb
    simp only [hb, ↓reduceIte] at hread ⊢
    have hentry : entry' = (x, entry'.2) := by rw [← hx]
    have hvar : entry'.2 = var := by
      have := get?_of_mem hnodup (hentry ▸ hmem')
      rw [hget] at this
      exact (Option.some.inj this).symm
    apply hkind
    rw [← hvar]
    exact h entry' hmem' value (hx ▸ hread)
  · simp only [hb] at hread ⊢
    exact h entry' hmem' value hread

/-- A variable `x` of `state` with a value in `logical` and a kind that holds tokens holds its
value among the tokens of `state`. -/
theorem mem_tokensOf {logical : Runtime.State} {x : FVarId} {var : Var} {value : Runtime.Value}
    (hread : logical.read x = some value) (hpos : 0 < var.kind.tokens) :
    ∀ {state : Ownership.State}, (x, var) ∈ state → value ∈ tokensOf logical state
  | (y, w) :: rest, hmem => by
      rw [tokensOf_cons]
      rcases List.mem_cons.mp hmem with heq | hmem
      · cases heq
        refine List.mem_append_left _ ?_
        simp only [varTokens, hread]
        exact List.mem_replicate.mpr ⟨Nat.pos_iff_ne_zero.mp hpos, rfl⟩
      · exact List.mem_append_right _ (mem_tokensOf hread hpos hmem)

/-- With `Backed` and `Values`, the value of every variable that is alive with `fuel` is backed
by the tokens of `state` and the frame. -/
theorem Backed.backs {byteOrder : ByteOrder} {state : Ownership.State}
    {frame : List Runtime.Value} {logical counted : Runtime.State}
    (h : Backed state frame logical counted) (hvalues : Values byteOrder state logical counted) :
    ∀ fuel x, aliveWithFuel state fuel x = true → ∀ value, logical.read x = some value →
      Backs counted (tokensOf logical state ++ frame) value
  | 0, _, halive, _, _ => by simp [aliveWithFuel] at halive
  | fuel + 1, x, halive, value, hread => by
      have hframe : ∀ v ∈ frame, v ∈ tokensOf logical state ++ frame :=
        fun _ hv => List.mem_append_right _ hv
      cases hget : state.get? x with
      | none => simp [aliveWithFuel, hget] at halive
      | some var =>
        have hmem := mem_of_get? hget
        have hbacked := h _ hmem value hread
        have htokens : 0 < var.kind.tokens →
            Backs counted (tokensOf logical state ++ frame) value := fun hpos =>
          ⟨value, .inl (List.mem_append_left _ (mem_tokensOf hread hpos hmem)), .refl⟩
        simp only [aliveWithFuel, hget] at halive
        cases hk : var.kind with
        | owned n =>
            simp only [hk, decide_eq_true_eq] at halive
            exact htokens (by simpa [Kind.tokens, hk] using halive)
        | borrowed backers n =>
            simp only [hk, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at halive
            simp only [hk, KindBacked] at hbacked
            rcases halive with hpos | hall
            · exact htokens (by simpa [Kind.tokens, hk] using hpos)
            rcases hbacked with hbacks | ⟨backer, hbacker, _, backerValue, hbackerRead, hdescends⟩
            · exact hbacks.mono hframe
            · exact (Backed.backs h hvalues fuel backer (hall backer hbacker) backerValue
                hbackerRead).descends hdescends
        | scalar => exact .persistent ((hvalues _ hmem value hread).noCounted (.inl hk))
        | persistent => exact .persistent ((hvalues _ hmem value hread).noCounted (.inr hk))
        | token flag origin size =>
            simp only [hk, KindBacked] at hbacked
            exact hbacked.mono hframe
        | flag =>
            simp only [hk, KindBacked] at hbacked
            exact hbacked.mono hframe

/-- With `Tracks`, `Backed` and `ChildrenPresent`, every variable that the checker considers
alive and that points to an object points to a present one. -/
theorem Backed.alivePresent {byteOrder : ByteOrder} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (htracks : Tracks byteOrder state frame cells logical counted)
    (h : Backed state frame logical counted) (hchildren : ChildrenPresent counted) :
    AlivePresent state counted := fun x halive address hread =>
  (h.backs htracks.values _ x halive _ ((htracks.rel.read x).symm.trans hread)).present
    hchildren htracks.live address rfl

/-- `Backed` reads only the locals of the logical state. -/
theorem Backed.locals {state : Ownership.State} {frame : List Runtime.Value}
    {logical logical' counted : Runtime.State} (h : Backed state frame logical counted)
    (hlocals : logical'.locals = logical.locals) : Backed state frame logical' counted :=
  fun entry hmem value hread =>
    (h entry hmem value (by simpa only [State.read, hlocals] using hread)).transfer
      (fun _ hx => hx) (fun _ _ => by simp only [State.read, hlocals]) (fun _ hv => hv)
      (.refl _)

/-- `consume` keeps the variables. -/
theorem keys_consume {state state' : Ownership.State} {x : FVarId}
    (h : Ownership.consume state x = .ok state') : state'.map (·.1) = state.map (·.1) := by
  obtain ⟨var, -, ⟨-, -, rfl⟩ | ⟨var', -, -, -, rfl⟩⟩ := consume_eq_ok h
  · rfl
  · exact keys_set x var' state

/-- `consume` keeps `Backed`: it changes only the count of a kind. -/
theorem Backed.consume {state state' : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} {x : FVarId} (h : Backed state frame logical counted)
    (hnodup : (state.map (·.1)).Nodup) (hconsume : Ownership.consume state x = .ok state') :
    Backed state' frame logical counted := by
  simp only [Ownership.consume, bind, Except.bind] at hconsume
  split at hconsume
  · cases hconsume
  · rename_i var hlookup
    have hget := get?_of_lookup hlookup
    split at hconsume <;> cases hconsume
    all_goals first
      | exact h
      | exact h.set hnodup hget fun _ _ => trivial
      | exact h.set hnodup hget fun _ hk => by rw [‹var.kind = _›] at hk; exact hk

/-- `consumeArgs` keeps `Backed`. -/
theorem Backed.consumeArgs {frame : List Runtime.Value} {logical counted : Runtime.State} :
    ∀ {args : List (Arg .impure)} {state state' : Ownership.State},
      Backed state frame logical counted → (state.map (·.1)).Nodup →
        Ownership.consumeArgs state args = .ok state' → Backed state' frame logical counted
  | [], _, _, h, _, hconsume => by cases hconsume; exact h
  | .fvar x :: args, state, state', h, hnodup, hconsume => by
      simp only [Ownership.consumeArgs, bind, Except.bind] at hconsume
      split at hconsume
      · cases hconsume
      · rename_i middle hmiddle
        exact Backed.consumeArgs (h.consume hnodup hmiddle) (keys_consume hmiddle ▸ hnodup)
          hconsume
  | .erased :: args, _, _, h, hnodup, hconsume =>
      Backed.consumeArgs (args := args) h hnodup hconsume
  | .type _ _ :: args, _, _, h, hnodup, hconsume =>
      Backed.consumeArgs (args := args) h hnodup hconsume

/-- The checker's call keeps `Backed`. -/
theorem Backed.call {state state' : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} {flags : List Bool} {args : List (Arg .impure)}
    (h : Backed state frame logical counted) (hnodup : (state.map (·.1)).Nodup)
    (hcall : Ownership.call state flags args = .ok state') :
    Backed state' frame logical counted :=
  h.consumeArgs hnodup (consumeArgs_of_call hcall)

/-- `refineAlt` keeps `Backed`: it keeps every kind or makes the scrutinee a scalar. -/
theorem Backed.refineAlt {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} (h : Backed state frame logical counted)
    (hnodup : (state.map (·.1)).Nodup) (discr : FVarId) (alt : Alt .impure) :
    Backed (Ownership.refineAlt state discr alt) frame logical counted := by
  unfold Ownership.refineAlt
  split
  · split
    · rename_i var hget
      split
      · exact h.set hnodup hget fun _ hk => hk
      · split
        · exact h.set hnodup hget fun _ hk => hk
        · exact h.set hnodup hget fun _ _ => trivial
    · exact h
  · exact h
  · contradiction

/-- `State.forgetSlots` keeps `Backed`. -/
theorem Backed.forgetSlots {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} (h : Backed state frame logical counted) :
    Backed state.forgetSlots frame logical counted := by
  intro entry hmem value hread
  obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hmem
  have hkeys : state.forgetSlots.map (·.1) = state.map (·.1) := by
    simp [State.forgetSlots, Function.comp_def]
  rw [hkeys]
  exact h entry' hmem' value hread

/-- `requireAlive` accepts only alive variables. -/
theorem alive_of_requireAlive {state : Ownership.State} {x : FVarId} {var : Var}
    (h : requireAlive state x = .ok var) : state.alive x = true := by
  simp only [requireAlive, require, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i heq; split at heq <;> first | assumption | cases heq)

/-- `discard (requireAlive state x)` accepts only an alive `x`. -/
theorem alive_of_discard_requireAlive {state : Ownership.State} {x : FVarId} {u : Unit}
    (h : discard (requireAlive state x) = .ok u) : state.alive x = true := by
  cases hr : requireAlive state x with
  | error rule =>
      rw [hr] at h
      cases h
  | ok var => exact alive_of_requireAlive hr

/-- `requireAliveArgs` accepts only alive variable arguments. -/
theorem alive_of_requireAliveArgs {state : Ownership.State} {args : List (Arg .impure)} {u : Unit}
    (h : requireAliveArgs state args = .ok u) : ∀ y, Arg.fvar y ∈ args → state.alive y = true := by
  intro y hy
  simp only [requireAliveArgs, require] at h
  split at h
  · rename_i hall
    simpa using List.all_eq_true.mp hall _ hy
  · cases h

/-- The checker's call accepts only alive variable arguments. -/
theorem alive_of_call {state state' : Ownership.State} {flags : List Bool}
    {args : List (Arg .impure)} (h : Ownership.call state flags args = .ok state') :
    ∀ y, Arg.fvar y ∈ args → state.alive y = true := by
  unfold Ownership.call at h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, halive, -⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  exact alive_of_requireAliveArgs halive

/-- The checker's `let x := v` accepts only an alive object `y` of a projection `y.i`,
`uproj[i] y` or `sproj[i, offset] y`, of a `box` or an `unbox`. -/
theorem alive_of_letValue_object {ctx : Ctx} {state state' : Ownership.State}
    {decl : LetDecl .impure} {y : FVarId} (h : letValue ctx state decl = .ok state')
    (hdecl : (∃ i, decl.value = .oproj i y) ∨ (∃ i, decl.value = .uproj i y) ∨
      (∃ i offset, decl.value = .sproj i offset y) ∨ (∃ type, decl.value = .box type y) ∨
      decl.value = .unbox y) :
    state.alive y = true := by
  rcases hdecl with ⟨_, hdecl⟩ | ⟨_, hdecl⟩ | ⟨_, _, hdecl⟩ | ⟨_, hdecl⟩ | hdecl
  all_goals
    simp only [letValue, hdecl, bind, Except.bind] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact alive_of_requireAlive ‹_›
      | exact alive_of_discard_requireAlive ‹_›

/-- The checker's `let x := v` of a constructor, of a partial application or of a call accepts
only alive variable arguments. -/
theorem alive_of_letValue_args {ctx : Ctx} {state state' : Ownership.State}
    {decl : LetDecl .impure} {args : Array (Arg .impure)} (h : letValue ctx state decl = .ok state')
    (hdecl : (∃ info, decl.value = .ctor info args) ∨ (∃ function, decl.value = .pap function args) ∨
      ∃ function, decl.value = .fap function args) :
    ∀ y, Arg.fvar y ∈ args.toList → state.alive y = true := by
  intro y hy
  rcases hdecl with ⟨_, hdecl⟩ | ⟨_, hdecl⟩ | ⟨_, hdecl⟩
  all_goals
    simp only [letValue, hdecl, bind, Except.bind] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact alive_of_requireAliveArgs ‹_› y hy
      | exact alive_of_call ‹_› y hy
      | (have hnil : args = #[] := by simpa using ‹args.isEmpty = true›
         simp [hnil] at hy)

/-- Replacing a present object by one with the same header and the same synchronous children
keeps the objects. -/
theorem Keeps.replaceObject {counted : Runtime.State} {address : Address}
    {object replacement : HeapObject} (hlookup : counted.heap address = some object)
    (hheader : replacement.header = object.header)
    (hsame : replacement.payload.synchronousChildren? = object.payload.synchronousChildren?) :
    Keeps counted (counted.replaceObject address replacement) := by
  refine ⟨Nat.le_refl _, fun target object' _ hlookup' => ?_, fun value hvalue target heq => ?_⟩
  · by_cases h : target = address
    · subst h
      simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at hlookup'
      subst hlookup'
      exact ⟨object, hlookup, hsame⟩
    · exact ⟨object', by simpa [State.replaceObject, Heap.insert_other _ _ _ _ h] using hlookup',
        rfl⟩
  · obtain ⟨object'', hlookup'', huncounted⟩ := hvalue target heq
    by_cases h : target = address
    · subst h
      rw [hlookup] at hlookup''
      cases hlookup''
      exact ⟨replacement, by simp [State.replaceObject, Heap.insert_self], by
        rw [hheader]; exact huncounted⟩
    · exact ⟨object'', by simp [State.replaceObject, Heap.insert_other _ _ _ _ h, hlookup''],
        huncounted⟩

/-- A field of a cell (`FieldAt`) descends from the cell. -/
theorem Descends.field {counted : Runtime.State} {address : Address} {index : Nat}
    {value : Runtime.Value} (h : FieldAt counted address index value) :
    Descends counted (.heap address) value :=
  .child .refl h.1 fun object hlookup => by
    obtain ⟨objectFields, usizeFields, scalarBytes, hpayload, hindex⟩ := h.2 object hlookup
    exact ⟨objectFields, by simp [Payload.synchronousChildren?, hpayload],
      List.mem_of_getElem? hindex⟩

/-- The value that `ObjectProjection` reads from a cell below `next` descends from the cell. -/
theorem Descends.objectProjection {counted : Runtime.State} {address : Address} {index : Nat}
    {value : Runtime.Value} (hbelow : counted.HeapBelowNext)
    (h : ObjectProjection index (.heap address) counted counted value) :
    Descends counted (.heap address) value := by
  cases h with
  | constructor hlookup hpayload hfield =>
      exact .field ⟨hbelow _ _ hlookup, fun object' hlookup' => by
        obtain rfl : _ = object' := Option.some.inj (hlookup.symm.trans hlookup')
        exact ⟨_, _, _, hpayload, hfield⟩⟩

/-- The checker's `cases` accepts only an alive scrutinee. -/
theorem alive_of_check_cases {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {cases : Cases .impure} {out : Out}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.cases cases) = .ok out) :
    state.alive cases.discr = true := by
  simp only [checkCodeWithFuel, bind, Except.bind] at h
  split at h
  · cases h
  · exact alive_of_requireAlive ‹_›

/-- The checker's `uset x[i] := y` and `sset x[i, offset] : type := y` accept only alive `x` and
`y`. -/
theorem alive_of_check_set {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {code next : Code .impure} {x y : FVarId} {out : Out}
    (h : checkCodeWithFuel (fuel + 1) ctx state code = .ok out)
    (hcode : (∃ index, code = .uset x index y next) ∨
      ∃ index offset type, code = .sset x index offset y type next) :
    state.alive x = true ∧ state.alive y = true := by
  rcases hcode with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  all_goals
    simp only [checkCodeWithFuel, bind, Except.bind] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact ⟨alive_of_discard_requireAlive ‹discard (requireAlive state x) = _›,
          alive_of_discard_requireAlive ‹discard (requireAlive state y) = _›⟩

/-- The checker's `inc x n` of a variable whose kind holds references accepts only an alive
`x`. -/
theorem alive_of_check_increment {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {x : FVarId}
    {count : Nat} {check persistent : Bool} {next : Code .impure} {out : Out}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.inc x count check persistent next) = .ok out)
    (htakes : takesTokenAt state x = true) : state.alive x = true := by
  unfold takesTokenAt at htakes
  split at htakes
  · rename_i var hget
    have hbox : var.isBox = false := by
      unfold Var.isBox
      cases hk : var.kind <;> simp only [hk, takesToken, Bool.false_eq_true] at htakes <;> rfl
    simp only [checkCodeWithFuel, bind, Except.bind, requireCounted, hget, hbox,
      Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i hreference
      simp only [requireReference, bind, Except.bind] at hreference
      split at hreference
      · cases hreference
      · exact alive_of_requireAlive ‹_›
  · cases htakes

end CertiLean.Source.Ownership.Invariant
