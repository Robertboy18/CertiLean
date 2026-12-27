/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellControl
public import CertiLean.EndToEnd.Closing.Route.CellConversion
public import CertiLean.EndToEnd.Closing.Route.CellCopy

/-! # What the source steps of an initializer change

Each step that a replay evaluates is local (`Local`): it keeps the locals and changes no object except those
at the addresses among its arguments and the ones that it allocates.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean CertiLean.Runtime CertiLean.Source

/-- The heap addresses among some values. -/
def addresses : List Value → List Address
  | [] => []
  | .heap a :: vs => a :: addresses vs
  | .tagged _ :: vs | .scalar _ :: vs => addresses vs

/-- An address among the values is one of theirs. -/
theorem mem_addresses {a : Address} {vs : List Value} (mem : .heap a ∈ vs) : a ∈ addresses vs := by
  induction vs with
  | nil => contradiction
  | cons v vs ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact List.mem_cons_self
    · cases v with
      | heap => exact List.mem_cons_of_mem _ (ih rest)
      | tagged | scalar => exact ih rest

namespace Local

variable {changed : List Address} {s t : State} {v r : Value} {vs : List Value}

/-- A literal is a word, a tagged number or a new object. -/
theorem literal {limits : RuntimeLimits} {l : Lean.Compiler.LCNF.LitValue}
    (h : LiteralEvaluation limits l s t v) : Local changed s t := by
  cases h with
  | natMPZ | string => exact (refl ..).allocate _
  | _ => exact refl ..

/-- An increment changes the count of its argument only. -/
theorem increment {n : Nat} {check keep : Bool} (h : Increment v n check keep s t) :
    Local (addresses [v]) s t := by
  cases h with
  | heap => exact (refl ..).replaceObject (.inl List.mem_cons_self) _
  | _ => exact refl ..

/-- A decrement that frees nothing changes the count of its argument only. -/
theorem decrementNonfinal {check keep : Bool} {known : Option Nat}
    (h : DecrementNonfinal v check keep known s t) : Local (addresses [v]) s t := by
  cases h with
  | heap => exact (refl ..).replaceObject (.inl List.mem_cons_self) _
  | _ => exact refl ..

/-- The write of an object field changes the object only. -/
theorem objectSet {i : Nat} (h : ObjectSet v i r s t) : Local (addresses [v]) s t := by
  cases h with
  | constructor => exact (refl ..).replaceObject (.inl List.mem_cons_self) _

/-- The write of a scalar field changes the object only. -/
theorem scalarSet {order : ByteOrder} {i offset : Nat} {ty : Expr}
    (h : ScalarSet order v i offset r ty s t) : Local (addresses [v]) s t := by
  cases h with
  | constructor => exact (refl ..).replaceObject (.inl List.mem_cons_self) _

/-- A box is a tagged number or a new object. -/
theorem box {order : ByteOrder} {ty : Expr} (h : BoxEvaluation order ty v s t r) :
    Local changed s t := by
  cases h <;> first | exact refl .. | exact (refl ..).allocate _

/-- A constructor is a tagged number or a new object. -/
theorem constructor {info : Lean.Compiler.LCNF.CtorInfo} :
    Local changed s (s.constructorAllocation info vs).1 := by
  unfold State.constructorAllocation
  split
  · exact refl ..
  · exact (refl ..).allocate _

/-- The changed object of a step on one of the values is among theirs. -/
private theorem ofMem {a : Address} (h : Local (addresses [.heap a]) s t) (mem : .heap a ∈ vs) :
    Local (addresses vs) s t :=
  h.mono fun b one => by
    obtain rfl : b = a := by simpa [addresses] using one
    exact mem_addresses mem

/-- An integer result is a tagged number or a new object. -/
private theorem intResult {i : Int} (h : Model.IntResult s i t r) : Local changed s t := by
  rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact refl ..
  · exact (refl ..).allocate _

/-- The modeled runtime calls change the count of an argument or allocate their result. -/
theorem prim {f : Name} (h : Model.Prim f vs s t r) : Local (addresses vs) s t := by
  induction h with
  | natAdd _ _ evaluated | natSub _ _ evaluated | natMul _ _ evaluated | natDiv _ _ evaluated
    | natLand _ _ evaluated | natLor _ _ evaluated | natXor _ _ evaluated
    | natShiftRight _ _ _ evaluated => exact literal evaluated
  | intOfNat _ evaluated =>
    rcases evaluated with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · exact refl ..
    · exact (refl ..).allocate _
  | intArith _ _ evaluated =>
    unfold Model.IntOp.Result at evaluated
    split at evaluated
    · rename_i kept
      obtain ⟨_, rfl⟩ := Model.IntOp.retained?_some kept
      exact ofMem (increment evaluated.2) List.mem_cons_self
    · exact intResult evaluated
  | @natMod _ _ _ _ va vb _ _ _ evaluated =>
    unfold Model.NatModResult at evaluated
    split at evaluated
    · rename_i kept
      unfold Model.natModRetained? at kept
      split at kept <;> cases kept
      exact ofMem (increment evaluated.2) List.mem_cons_self
    · exact literal evaluated
  | intNatAbs _ kept evaluated =>
    refine trans ?_ (literal evaluated)
    unfold Model.NatAbsKept at kept
    split at kept
    · split at kept
      · obtain ⟨_, up, down⟩ := kept
        exact (increment up).trans (decrementNonfinal down)
      · subst kept
        exact refl ..
    · subst kept
      exact refl ..
  | cAlias _ _ _ inner => exact inner
  | _ => exact refl ..

end Local

/-- A natural result is a tagged number or a new object. -/
private theorem natResult_local {changed : List Address} {s t : State} {n : Nat} {v : Value}
    (h : some (Model.natResult? s n) = some (t, v)) : Local changed s t :=
  .literal (Model.natResult?_iff.mp (Option.some.inj h))

/-- A measure of a string keeps the state. -/
private theorem length_local {changed : List Address} {f : Name} {a : Address} {s t : State} {v : Value}
    (h : length f a s = some (t, v)) : Local changed s t := by
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  split at step
  · split at step <;> cases step
    exact .refl ..
  obtain ⟨_, _, answer⟩ := Option.bind_eq_some_iff.mp step
  split at answer <;> cases answer
  exact .refl ..

/-- A read of an element keeps the state. -/
private theorem borrowSlot_local {changed : List Address} {a : Address} {i : Nat} {s t : State} {v : Value}
    (h : borrowSlot s a i = some (t, v)) : Local changed s t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := borrowSlot_sound h
  exact .refl ..

/-- A push in place changes the array only. -/
private theorem push_local {a : Address} {s t : State} {v r : Value} (h : push s a v = some (t, r)) :
    Local [a] s t := by
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  split at step <;> try contradiction
  split at step <;> cases step
  exact (Local.refl ..).replaceObject (.inl List.mem_cons_self) _

/-- The table calls change the array that they push to and allocate the rest. -/
theorem table_local {f : Name} {vs : List Value} {s t : State} {v : Value}
    (h : table f vs s = some (t, v)) : Local (addresses vs) s t := by
  unfold table at h
  split at h
  · exact length_local h
  · obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp h
    split at step <;> try contradiction
    split at step <;> try contradiction
    split at step
    · cases step
      exact .refl ..
    · split at step <;> cases step
      exact .refl ..
  · obtain ⟨⟨_, _⟩, _, step⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at step
    split at step <;> try contradiction
    have result := Model.intResult?_iff.mp (Option.some.inj step)
    rcases result with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact .refl ..
    · exact (Local.refl ..).allocate _
  · split at h
    · exact natResult_local h
    split at h
    · exact natResult_local h
    split at h
    · cases h
      exact (Local.refl ..).allocate _
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp h
    cases same
    exact .refl ..
  · split at h <;> try contradiction
    exact (push_local h).mono fun _ one => by
      obtain rfl := List.mem_singleton.mp one
      exact mem_addresses (List.mem_cons_of_mem _ List.mem_cons_self)
  · split at h <;> try contradiction
    exact borrowSlot_local h
  · split at h <;> try contradiction
    exact borrowSlot_local h
  · split at h
    · split at h <;> cases h
      exact (Local.refl ..).allocate _
    split at h
    · cases h
      exact (Local.refl ..).allocate _
    split at h
    · cases h
      exact .refl ..
    split at h <;> try contradiction
    split at h
    · cases h
      exact .refl ..
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp h
    cases same
    exact .refl ..
  · split at h <;> cases h
    exact (Local.refl ..).allocate _
  · contradiction

/-- The release of one reference by one step changes the object only. -/
private theorem release_local {a : Address} {s t : State} (h : release 1 [.heap a] s = some t) :
    Local [a] s t := by
  rw [release] at h
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp h
  split at step
  · cases step
    exact .refl ..
  · obtain ⟨children, _, rest⟩ := Option.bind_eq_some_iff.mp step
    cases children with
    | nil =>
      cases rest
      exact (Local.refl ..).eraseObject List.mem_cons_self
    | cons v _ => cases v <;> contradiction
  · obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp step
    cases rest
    exact (Local.refl ..).replaceObject (.inl List.mem_cons_self) _

/-- A unary conversion allocates its result and drops at most its argument. -/
theorem unaryCall_local {f : Name} {arg v : Value} {s t : State} (h : unaryCall f arg s = some (t, v)) :
    Local (addresses [arg]) s t := by
  unfold unaryCall at h
  split at h
  · obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp h
    split at step <;> try contradiction
    exact natResult_local step
  split at h
  · obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp h
    split at step <;> try contradiction
    exact natResult_local step
  split at h
  · rename_i c
    simp only [scalarCall] at h
    split at h
    · cases c <;> try contradiction
      simp only [decimalCall] at h
      split at h <;> cases h
      exact (Local.refl ..).allocate _
    · obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, answer⟩ := Option.bind_eq_some_iff.mp step
      cases answer
      exact .refl ..
  · split at h
    · obtain ⟨⟨_, _, _⟩, _, step⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at step
      split at step <;> try contradiction
      obtain ⟨_, drop, result⟩ := Option.bind_eq_some_iff.mp step
      cases result
      exact ((Local.refl ..).allocate _).trans (release_local drop)
    split at h
    · obtain ⟨⟨_, _, _⟩, _, result⟩ := Option.bind_eq_some_iff.mp h
      cases result
      exact .refl ..
    split at h <;> try contradiction
    obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp h
    split at step <;> try contradiction
    split at step <;> cases step
    exact .refl ..
  · contradiction

/-- A string write changes its argument, or allocates the copy after dropping the argument. -/
private theorem writeText_local {s t : State} {a : Address} {o : HeapObject} {text out : Text} {cap : Nat}
    {op : CertiLean.CompCert.V318.Concrete.Runtime.Contract.StringCopyRule} {v : Value}
    (h : writeText s a o text cap op out = some (t, v)) : Local [a] s t := by
  unfold writeText at h
  dsimp only at h
  split at h
  · split at h <;> cases h
    exact (Local.refl ..).replaceObject (.inl List.mem_cons_self) _
  · obtain ⟨⟨_, _⟩, give, step⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at step
    split at step <;> cases step
    refine Local.allocate ?_ _
    unfold releaseText at give
    split at give
    · cases give
      exact (Local.refl ..).replaceObject (.inl List.mem_cons_self) _
    · split at give <;> cases give <;> exact (Local.refl ..).eraseObject List.mem_cons_self

/-- An append changes its first argument only. -/
theorem appendText_local {s t : State} {a b : Address} {v : Value}
    (h : appendText s a b = some (t, v)) : Local (addresses [.heap a, .heap b]) s t := by
  obtain ⟨⟨_, _, _⟩, _, step⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _, _⟩, _, result⟩ := Option.bind_eq_some_iff.mp step
  dsimp only at result
  split at result <;> try contradiction
  exact (writeText_local result).mono fun _ one => by
    obtain rfl := List.mem_singleton.mp one
    exact List.mem_cons_self

/-- A push of a character changes the string only. -/
theorem pushText_local {s t : State} {a : Address} {w : UInt32} {v : Value}
    (h : pushText s a w = some (t, v)) : Local [a] s t := by
  unfold pushText at h
  dsimp only at h
  split at h <;> try contradiction
  obtain ⟨⟨_, _, _⟩, _, wrote⟩ := Option.bind_eq_some_iff.mp h
  exact writeText_local wrote

/-- A push to a published array changes only the copy that it allocates. -/
theorem copyPush_local {changed : List Address} {s t : State} {a : Address} {v r : Value}
    (h : copyPush s a v = some (t, r)) : Local changed s t := by
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  split at step <;> try contradiction
  dsimp only at step
  split at step <;> cases step
  exact ((Local.refl ..).allocate _).replaceObject (.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩) _

/-- A push of a byte to a published buffer allocates the copy. -/
theorem copyByte_local {changed : List Address} {s t : State} {a : Address} {b : UInt8} {v : Value}
    (h : copyByte s a b = some (t, v)) : Local changed s t := by
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  split at step <;> try contradiction
  dsimp only at step
  split at step <;> cases step
  exact (Local.refl ..).allocate _

end CertiLean.EndToEnd.CellReplay
