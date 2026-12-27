/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Exact.Scalar
public import CertiLean.Contract.Scalar.Push
public import CertiLean.Simulation.Concrete.Layers.RefCountFunctional

/-!
# Determinacy of scalar-array append

For one source state the header, the old length and the argument fix
every step, including the choice between reuse and a fresh buffer.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Model (ScalarKind)

variable {k : ScalarKind} {m out out' : Memory.State}
  {b dst dst' : Block} {n c : Nat} {r : Int32} {v v' : Value}

namespace ScalarArray

/-- The byte copy reads the precise range prescribed by the old length. -/
theorem Copy.functional (left : Copy k m b n c out) (right : Copy k m b n c out') : out = out' := by
  obtain ⟨_, _, build, read, store⟩ := left.run
  obtain ⟨_, _, build', read', store'⟩ := right.run
  cases build.functional build'
  cases Option.some.inj (read.symm.trans read')
  exact Option.some.inj (store.symm.trans store')

/-- The capacity and count determine the destination and the entire memory
immediately before the element and size stores. -/
theorem Prepare.functional (left : Prepare k m b n c r out dst)
    (right : Prepare k m b n c r out' dst') : out = out' ∧ dst = dst' := by
  have apart (one : r = 1) (room : n < c) (need : r ≠ 1 ∨ c ≤ n) : False :=
    need.elim (· one) (Nat.not_le_of_gt room)
  cases left <;> cases right
  · exact ⟨rfl, rfl⟩
  · exact (apart (by assumption) (by assumption) (by assumption)).elim
  · exact (apart (by assumption) (by assumption) (by assumption)).elim
  · rename_i built drop _ _ built' drop'
    cases built.functional built'
    exact ⟨drop.release.functional drop'.release, rfl⟩

/-- A scalar call fixes its returned pointer and its final C memory. -/
theorem Call.functional {args : List Value} (left : Call k args m v out)
    (right : Call k args m v' out') : v = v' ∧ out = out' := by
  obtain ⟨b, c, r, xs, x, rfl, _, _, buf, old, _, _, p, w, rfl⟩ := left
  obtain ⟨_, c', _, _, y, same, _, _, buf', old', _, _, p', w', rfl⟩ := right
  obtain ⟨ptr, val, -⟩ := (List.cons.inj same).imp id List.cons.inj
  cases (Value.pointer.inj ptr).1
  cases value_injective (k := k) val
  cases k.rep.functional _ _ _ _ old old'
  cases DecRef.CountAt.unique buf.count buf'.count
  cases buf.capacity_eq buf'
  obtain ⟨rfl, rfl⟩ := p.functional p'
  exact ⟨rfl, Option.some.inj (w.symm.trans w')⟩

end ScalarArray

/-- The registered external call has the same output and final memory in
every return from a given argument list and input memory. -/
instance : floatArrayPushEntry.Exact :=
  .of_one fun first second => ScalarArray.Call.functional (k := .float) first second

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
