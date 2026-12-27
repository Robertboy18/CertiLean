/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Locals
public import CertiLean.Contract.ReplayHeap
public import CertiLean.Simulation.Concrete.Body.GroundFrame

/-! # Reusing caller memory after checked returns

While replaying a call, remember its input memory only while each step preserves
the older blocks. Lookups of these blocks can skip the callee history
during the call and again after its return. A write to an older block or an unknown effect drops the cache.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Replay.Stack

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

variable {p : CheckedProgram} {r : Runtime.Interface}

local notation "M" => clightModel p r
local notation "Q" => ClightSemantics.State M

private def replace (m : Memory.State) : Q → Q
  | .calling f vs k _ => .calling f vs k m
  | .returning v k _ => .returning v k m
  | .executing f s k l env _ => .executing f s k l env m

/-- Replacing the memory with itself preserves every machine state. -/
private theorem replace_self (q : Q) : replace q.memory q = q := by cases q <;> rfl

/-- Lookups in a caller go straight to the saved memory. -/
private def compact (m m' : Memory.State) : Memory.State :=
  match m, m' with
  | ⟨a, c, _, floor⟩, ⟨b, d, max, next⟩ =>
    ⟨fun q => Bool.casesOn (motive := fun _ => Int → Memory.MemValue)
      (Nat.ble floor.toNat q.toNat) (a q) (b q),
     fun q => Bool.casesOn (motive := fun _ => Int → Option Memory.Permission)
      (Nat.ble floor.toNat q.toNat) (c q) (d q), max, next⟩

/-- The saved rows are selected only where the two states agree. -/
private theorem compact_eq {m m' : Memory.State} (h : m.PreservesExistingBlocks m') :
    compact m m' = m' := by
  have earlier (b : Block) (lt : b.toNat < m.nextBlock.toNat) :
      Nat.ble m.nextBlock.toNat b.toNat = false :=
    Bool.eq_false_iff.mpr fun e => Nat.not_le.mpr lt (Nat.le_of_ble_eq_true e)
  cases m
  cases m'
  dsimp only [compact] at *
  congr 1
  · funext b
    rename_i floor _ _ _ _
    by_cases lt : b.toNat < floor.toNat
    · simpa [earlier b lt] using (h.agrees b lt).contents
    · simp [Nat.ble_eq_true_of_le (Nat.le_of_not_lt lt)]
  · funext b
    rename_i floor _ _ _ _
    by_cases lt : b.toNat < floor.toNat
    · simpa [earlier b lt] using (h.agrees b lt).currentPermission
    · simp [Nat.ble_eq_true_of_le (Nat.le_of_not_lt lt)]

/-- Each saved memory agrees with the active memory below its allocation frontier. -/
inductive Frames : Memory.State → Type
  | empty {m} : Frames m
  | push {m m'} (before : Frames m) (h : m.PreservesExistingBlocks m') : Frames m'

/-- Extend the most recent preservation proof through the callee return. -/
private def advance {m m' : Memory.State} (s : Frames m) (h : m.PreservesExistingBlocks m') :
    Frames m' :=
  match s with
  | .empty => .empty
  | .push parent prior => .push parent (prior.trans h)

private abbrev Ranges := List (Block × Int × Int)

private inductive Action
  | keep
  | enter
  | store (dst : Option Block)
  | leave (ranges : Ranges)
  | external (ef : Clight.ExternalFunction) (vs : List Value)
  | clear

private def action : Q → Action
  | .calling (.internal _) _ _ _ => .enter
  | .calling (.external ef ..) vs _ _ => .external ef vs
  | .executing _ (.assign (.variable x _) _) _ l _ _ => .store ((l x).map Prod.fst)
  | .executing _ (.assign ..) .. | .executing _ (.builtin ..) .. => .clear
  | .executing _ (.return _) _ l _ _ => .leave ((clightModel p r).blocksOfLocals l)
  | .executing _ .skip .stop .. | .executing _ .skip (.call ..) .. => .clear
  | _ => .keep

/-- Evidence required for the particular action that advanced this state. -/
private def Follows (r : Runtime.Interface) (m m' : Memory.State) : Action → Prop
  | .keep => m = m'
  | .enter => m.PreservesExistingBlocks m'
  | .store (some b) => ∀ a : Memory.State, a.PreservesExistingBlocks m → ¬a.validBlock b →
      a.PreservesExistingBlocks m'
  | .leave xs => m.freeList xs = some m'
  | .external ef vs => ∃ t v, r.externalCall ef vs m t v m'
  | _ => True

/-- Classify the effects of an actual Clight step on caller blocks. -/
private theorem follows {q t : Q} (h : Next q t) :
    Follows r q.memory t.memory (action q) := by
  obtain ⟨_, step⟩ := h.step
  cases step with
  | internalFunction entry => exact Memory.functionEntry_preservesExistingBlocks _ _ entry
  | externalFunction call => exact ⟨_, _, call⟩
  | skipCall hc hf =>
    rename_i _ _ _ _ k _
    cases k <;> first | trivial | exact False.elim hc
  | returnSome _ _ free | returnNone free => exact free
  | assign lhs _ _ write =>
    cases lhs with
    | «local» lookup =>
      simp only [action, lookup, Follows, ClightSemantics.State.memory]
      exact fun _ h fresh => h.assignLocation fresh write
    | «global» absent _ => simp only [action, absent]; trivial
    | _ => trivial
  | _ => first | rfl | trivial

/-- Change only the proof index, leaving the previous frames intact. -/
def retarget {m m' : Memory.State} (h : m = m') : Frames m → Frames m'
  | .empty => .empty
  | .push parent prior => .push parent (h ▸ prior)

/-- The checked successor, represented with shorter row lookups. -/
structure Cursor (t : Q) where
  state : Q
  exactState : state = t
  frames : Frames state.memory

private def normal (t : Q) (s : Frames t.memory) : Cursor t := ⟨t, rfl, s⟩

/-- Newly allocated and assigned local blocks cannot change an older
row. Reuse the saved rows during the call as well as after the return. -/
private def entered (t : Q) (saved : Memory.State) (parent : Frames saved)
    (h : saved.PreservesExistingBlocks t.memory) : Cursor t :=
  let q := replace (compact saved t.memory) t
  have eq : q = t := by unfold q; rw [compact_eq h, replace_self]
  ⟨q, eq, .push parent (eq.symm ▸ h)⟩

/-- Pop the frame after reusing the rows known to agree with its caller. -/
private def resume (t : Q) (saved : Memory.State) (parent : Frames saved)
    (h : saved.PreservesExistingBlocks t.memory) : Cursor t :=
  let q := replace (compact saved t.memory) t
  have eq : q = t := by unfold q; rw [compact_eq h, replace_self]
  ⟨q, eq, retarget (congrArg ClightSemantics.State.memory eq.symm) (advance parent h)⟩

open CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

/-- The LP64 external function `lean_dec`, of C type `void (lean_object *)`. -/
abbrev decExternal := unaryExternal LP64ClightContext.context "lean_dec"

/-- Tagged calls that leave the concrete memory unchanged. -/
structure ScalarTest (r : Runtime.Interface) : Prop where
  read : ∀ {w : UInt64} {m m' : Memory.State} {t : r.Trace} {v : Value}, w % 2 = 1 →
    r.externalCall AdaptedHeader.isScalar [.long w] m t v m' → m = m'

  drop : ∀ {w : UInt64} {m m' : Memory.State} {t : r.Trace} {v : Value}, w % 2 = 1 →
    r.externalCall decExternal [.long w] m t v m' → m = m'

/-- `m.validBlock b` is decided by comparing `b.toNat` with `m.nextBlock.toNat`; `update` uses
it to test whether a block is newer than a saved memory. -/
local instance (m : Memory.State) (b : Block) : Decidable (m.validBlock b) :=
  inferInstanceAs (Decidable (b.toNat < m.nextBlock.toNat))

/-- Call entry saves a snapshot. A return may reuse it after checking
that every released range belongs to a new block. -/
private def update (pureCall : ScalarTest r) (m : Memory.State) (s : Frames m)
    (t : Q) : (a : Action) → Follows r m t.memory a → Cursor t
  | .keep, h => normal t (retarget h s)
  | .enter, h => entered t m s h
  | .store (some b), h =>
    match s with
    | .empty => normal t .empty
    | @Frames.push saved _ parent prior =>
      if fresh : ¬saved.validBlock b then entered t saved parent (h saved prior fresh)
      else normal t .empty
  | .leave xs, h =>
    match s with
    | .empty => normal t .empty
    | @Frames.push saved _ parent prior =>
      if fresh : ∀ x ∈ xs, ¬saved.validBlock x.1 then
        resume t saved parent (prior.freeList fresh h)
      else normal t .empty
  | .external ef [.long w], h =>
    if ok : ef = AdaptedHeader.isScalar ∧ w % 2 = 1 then
      normal t (retarget (by
        obtain ⟨tr, v, call⟩ := h
        rw [ok.1] at call
        exact pureCall.read ok.2 call) s)
    else if ok : ef = decExternal ∧ w % 2 = 1 then
      normal t (retarget (by
        obtain ⟨tr, v, call⟩ := h
        rw [ok.1] at call
        exact pureCall.drop ok.2 call) s)
    else normal t .empty
  | _, _ => normal t .empty

/-- Exposing a statement preserves the active memory. -/
private theorem exposed (q : Q) : q.memory = (expose q).memory := by
  unfold expose
  split <;> rfl

/-- Reuse a saved memory only after validating the actual successor. -/
@[no_expose] def reuseAt (ops : ScalarTest r) (q : Q) (frames : Frames q.memory) (t : Q)
    (h : Next q t) : Cursor t :=
  update ops q.memory frames t (action q) (follows h)

/-- A statement exposed by the ordinary round and the corresponding next
transition suffice to update the stack while preserving the exact successor. -/
@[no_expose] def reuse (ops : ScalarTest r) (q : Q) (frames : Frames q.memory) (t : Q)
    (h : Next (expose q) t) : Cursor t :=
  reuseAt ops (expose q) (retarget (exposed q) frames) t h

end CertiLean.EndToEnd.Replay.Stack
