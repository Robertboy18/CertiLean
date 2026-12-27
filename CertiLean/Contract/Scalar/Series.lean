/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Scalar.Unique

/-!
# Sequences of scalar appends

Each call consumes the array returned by its predecessor. The initial
array may have other owners or be a persistent constant. Correctness has
no bound on list length. For existence, `Fits` records exactly the
allocation checks required during growth.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Model (ScalarKind)
open CertiLean.Source.Model.ScalarPush (capacity room)
open CertiLean.Source.Claim (arrayDataOffset)

variable {k : ScalarKind} {m out : Memory.State} {b dst : Block} {n c : Nat}
  {r : Int32} {xs ys : List k.Element} {x : k.Element} {v p : Value}

/-- A pointer to a live, represented scalar array of known capacity. -/
structure ArrayAt (k : ScalarKind) (m : Memory.State) (v : Value) (xs : List k.Element)
    (cap : Nat) : Prop where
  within : xs.length ≤ cap
  data : k.rep.holds m xs v
  storage : ∃ b r, v = .pointer b Offset.zero ∧ m.validBlock b ∧ Space k m b cap r

/-- New storage has a live block. Releasing a copied input never rolls
back the allocation frontier. -/
theorem Prepare.live (before : Prepare k m b n c r out dst) (live : m.validBlock b) :
    out.validBlock dst := by
  cases before with
  | reuse => exact live
  | move _ copied drop =>
    obtain ⟨_, _, built, _, stored⟩ := copied.run
    unfold Memory.State.validBlock
    rw [drop.frontier, Memory.State.nextBlock_storeBytes stored, built.frame.1,
      FrontendHelpers.positiveSucc_toNat]
    omega

/-- A returning call establishes precisely the input condition for the
next call. Neither the block nor its count needs to stay fixed. -/
theorem ArrayAt.next (held : ArrayAt k m p xs c)
    (call : Call k [p, k.value x] m v out) :
    ArrayAt k out v (xs ++ [x]) (capacity (xs.length + 1) c) := by
  obtain ⟨b, _, rfl, _, buf⟩ := held.storage
  obtain ⟨_, _, _, _, y, same, live, _, store, data, _, _, before, step, rfl⟩ := call
  obtain ⟨ptr, val, -⟩ := (List.cons.inj same).imp id List.cons.inj
  cases (Value.pointer.inj ptr).1
  cases value_injective (k := k) val
  cases k.rep.functional _ _ _ _ held.data data
  cases buf.capacity_eq store
  obtain ⟨ready, content⟩ := before.result store held.data
  obtain ⟨final, output⟩ := ready.result (room _ _) content step
  refine ⟨by simpa using room (xs.length + 1) c, output, _, 1, rfl, ?_, final⟩
  unfold Memory.State.validBlock
  rw [(append_frame step).1]
  exact before.live live

/-- The mathematical capacity after any number of appended elements. -/
def finalCapacity (n c : Nat) : Nat → Nat
  | 0 => c
  | count + 1 => finalCapacity (n + 1) (capacity (n + 1) c) count

/-- Each requested allocation must fit before the next call. On a reuse
the inequality follows from the input array itself. -/
def Fits (k : ScalarKind) (n c : Nat) : Nat → Prop
  | 0 => True
  | count + 1 =>
    arrayDataOffset + k.offset (capacity (n + 1) c) < UInt64.size ∧
    Fits k (n + 1) (capacity (n + 1) c) count

/-- The runtime calls alone, with no assertion about their contents. -/
inductive Appends (k : ScalarKind) : List k.Element → Memory.State → Value →
    Memory.State → Value → Prop where
  | nil {m : Memory.State} {p : Value} : Appends k [] m p m p
  | cons {x : k.Element} {ys : List k.Element} {m temp out : Memory.State} {p mid v : Value}
      (head : Call k [p, k.value x] m mid temp)
      (tail : Appends k ys temp mid out v) : Appends k (x :: ys) m p out v

/-- A sequence of calls computes list append for every input, including
a shared initial array, and has exactly the expected capacity. -/
theorem Appends.result (held : ArrayAt k m p xs c) (calls : Appends k ys m p out v) :
    ArrayAt k out v (xs ++ ys) (finalCapacity xs.length c ys.length) := by
  induction calls generalizing xs c with
  | nil => simpa [finalCapacity] using held
  | cons head _ ih => simpa [finalCapacity] using ih (held.next head)

/-- A real execution supplies every required size check. -/
theorem Appends.fits (held : ArrayAt k m p xs c) (calls : Appends k ys m p out v) :
    Fits k xs.length c ys.length := by
  induction calls generalizing xs c with
  | nil => exact True.intro
  | cons head _ ih =>
    have next := held.next head
    obtain ⟨_, _, _, _, buf⟩ := next.storage
    exact ⟨buf.fits, by simpa using ih next⟩

/-- The size conditions suffice for a run. There is no test of the
elements or of the old ownership mode in this criterion. -/
theorem ArrayAt.appends (held : ArrayAt k m p xs c) (fits : Fits k xs.length c ys.length) :
    ∃ out v, Appends k ys m p out v := by
  induction ys generalizing xs c m p with
  | nil => exact ⟨_, _, .nil⟩
  | cons y ys ih =>
    obtain ⟨_, _, rfl, live, buf⟩ := held.storage
    obtain ⟨bound, later⟩ := fits
    obtain ⟨_, _, call, _⟩ := push_model live buf held.data held.within bound y
    obtain ⟨_, _, tail⟩ := ih (held.next call) (by simpa using later)
    exact ⟨_, _, .cons call tail⟩

/-- No two executions disagree about the pointer or the resulting memory. -/
theorem Appends.functional {out' : Memory.State} {v' : Value}
    (one : Appends k ys m p out v) (two : Appends k ys m p out' v') : v = v' ∧ out = out' := by
  induction one generalizing out' v' with
  | nil => cases two; exact ⟨rfl, rfl⟩
  | cons head _ ih =>
    cases two with
    | cons first rest =>
      obtain ⟨rfl, rfl⟩ := head.functional first
      exact ih rest

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray
