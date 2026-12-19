/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.ReplayApply
import CertiLean.CompCert.V318.Concrete.Memory.Locals

/-! # Reusing caller memory after checked returns

While replaying a call, remember its input memory only while each step preserves
the older blocks. On return a lookup of any such block can skip the complete
callee history. A write to an older block or an unknown effect drops the cache.
-/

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

private def mem : Q → Memory.State
  | .calling _ _ _ m | .returning _ _ m | .executing _ _ _ _ _ m => m

private def replace (m : Memory.State) : Q → Q
  | .calling f vs k _ => .calling f vs k m
  | .returning v k _ => .returning v k m
  | .executing f s k l env _ => .executing f s k l env m

/-- Replacing the memory with itself preserves every machine state. -/
private theorem replace_self (q : Q) : replace (mem q) q = q := by cases q <;> rfl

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
private inductive Frames : Memory.State → Type
  | empty {m} : Frames m
  | push {m m'} (before : Frames m) (h : m.PreservesExistingBlocks m') : Frames m'

/-- Extend the most recent frame after an operation that preserves the older blocks. -/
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

/-- The preservation evidence required for the particular action performed. -/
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
    Follows r (mem q) (mem t) (action q) := by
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
      simp only [action, lookup, Follows, mem]
      exact fun _ h fresh => h.assignLocation fresh write
    | «global» absent _ => simp only [action, absent]; trivial
    | _ => trivial
  | _ => first | rfl | trivial

/-- Change only the proof index, leaving the previous frames intact. -/
private def retarget {m m' : Memory.State} (h : m = m') : Frames m → Frames m'
  | .empty => .empty
  | .push parent prior => .push parent (h ▸ prior)

private structure Cursor (t : Q) where
  state : Q
  exactState : state = t
  frames : Frames (mem state)

private def normal (t : Q) (s : Frames (mem t)) : Cursor t := ⟨t, rfl, s⟩

/-- Pop a frame and reuse its older rows. The saved memory and the active one
agree on the rows selected by compact. -/
private def resume (t : Q) (saved : Memory.State) (parent : Frames saved)
    (h : saved.PreservesExistingBlocks (mem t)) : Cursor t :=
  let q := replace (compact saved (mem t)) t
  have eq : q = t := by unfold q; rw [compact_eq h, replace_self]
  ⟨q, eq, retarget (congrArg mem eq.symm) (advance parent h)⟩

open CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

private abbrev decExternal := unaryExternal LP64ClightContext.context "lean_dec"

/-- Evidence that each supported operation on a tagged word leaves memory intact. -/
private structure ScalarTest (r : Runtime.Interface) : Prop where
  read : ∀ {w : UInt64} {m m' : Memory.State} {t : r.Trace} {v : Value}, w % 2 = 1 →
    r.externalCall AdaptedHeader.isScalar [.long w] m t v m' → m = m'

  drop : ∀ {w : UInt64} {m m' : Memory.State} {t : r.Trace} {v : Value}, w % 2 = 1 →
    r.externalCall decExternal [.long w] m t v m' → m = m'

/-- A tagged scalar test and the decrement of a tagged word both preserve memory. -/
private theorem pureScalar (p : CheckedProgram) : ScalarTest (applicationRuntime p) := by
  constructor
  · intro w m m' t v odd h
    have claim : (dispatcher p).externalCall AdaptedHeader.isScalar [.long w] m () (.int 1) m :=
      externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inl (.tagged odd)))))
    have other : (dispatcher p).externalCall AdaptedHeader.isScalar [.long w] m () v m' := h
    exact (externalsFunctional_dispatcher_payloadRelease p p
      (.inl (.inr (.inr (.inr (.inl rfl))))) claim other).2.2

  · intro w m m' t v odd h
    have claim : (dispatcher p).externalCall decExternal [.long w] m () .undefined m :=
      externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr (.taggedDec odd))))))
    have other : (dispatcher p).externalCall decExternal [.long w] m () v m' := h
    exact (externalsFunctional_dispatcher_payloadRelease p p
      (.inr (.inl rfl)) claim other).2.2

local instance (m : Memory.State) (b : Block) : Decidable (m.validBlock b) :=
  inferInstanceAs (Decidable (b.toNat < m.nextBlock.toNat))

/-- Call entry saves a snapshot. A return may reuse it after checking
that every released range belongs to a new block. -/
private def update (pureCall : ScalarTest r) (m : Memory.State) (s : Frames m)
    (t : Q) : (a : Action) → Follows r m (mem t) a → Cursor t
  | .keep, h => normal t (retarget h s)
  | .enter, h => normal t (.push s h)
  | .store (some b), h =>
    match s with
    | .empty => normal t .empty
    | @Frames.push saved _ parent prior =>
      if fresh : ¬saved.validBlock b then normal t (.push parent (h saved prior fresh))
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

/-- Count the transitions elided by expose. -/
private def boundary : Q → Q × Nat
  | .returning v (.call x f l env (.sequence (.sequence a b) k)) m =>
    (.executing f a (.sequence b k) l (setOptionalTemp x v env) m, 3)
  | .returning v (.call x f l env (.sequence a k)) m =>
    (.executing f a k l (setOptionalTemp x v env) m, 2)
  | .executing f .skip (.sequence (.sequence a b) k) l env m =>
    (.executing f a (.sequence b k) l env m, 2)
  | .executing f .skip (.sequence a k) l env m =>
    (.executing f a k l env m, 1)
  | .executing f (.sequence a b) k l env m =>
    (.executing f a (.sequence b k) l env m, 1)
  | q => (q, 0)

/-- Exposing a statement only changes control state. -/
private theorem expose_mem (q : Q) : mem q = mem (boundary q).1 := by
  unfold boundary
  split <;> rfl

/-- Each boundary consumes precisely the charged steps. -/
private theorem expose_run (handler : Handler r) (q : Q) (n : Nat) :
    run handler (n + (boundary q).2) q = run handler n (boundary q).1 := by
  unfold boundary
  split <;> rfl

/-- Execute statements in batches, charging each elided control step to
the original single-step budget. -/
private def loop (pureCall : ScalarTest r) (handler : Handler r) :
    Nat → Nat → (q : Q) → Frames (mem q) → Option Value
  | 0, left, q, _ => run handler left q
  | n+1, left, q, frames =>
    if (boundary q).2 < left then
      let s := (boundary q).1
      match run handler 0 s with
      | some v => some v
      | none => (next handler s).bind fun t =>
        let cursor := update pureCall (mem s) (retarget (expose_mem q) frames)
          t.val (action s) (follows t.property)
        loop pureCall handler n (left - ((boundary q).2 + 1)) cursor.state cursor.frames
    else run handler left q

/-- Each cached transition produces exactly the same successor as next.
The counter accounts for all bookkeeping before each such transition. -/
private theorem loop_eq (pureCall : ScalarTest r) (handler : Handler r)
    (n left : Nat) (q : Q) (frames : Frames (mem q)) :
    loop pureCall handler n left q frames = run handler left q := by
  induction n generalizing q left with
  | zero => rfl
  | succ n ih =>
    by_cases h : (boundary q).2 < left
    · have same := expose_run handler q (left - ((boundary q).2 + 1) + 1)
      rw [show left - ((boundary q).2 + 1) + 1 + (boundary q).2 = left by omega] at same
      rw [same, loop.eq_def]
      simp only [ite_eq_left h, ih, Cursor.exactState]
      rfl
    · rw [loop.eq_def]; simp only [ite_eq_right h]

/-- Replay with the same bounded application runtime and the same step limit
as the single-step certificate. -/
def check (start : Option Memory.State) (p : CheckedProgram) (id : Clight.Ident)
    (args : List Value) (fuel : Nat) : Option (Clight.Function × Value) := do
  let f ← entry? p id
  let m ← start
  let n := stepBound fuel
  let v ← loop (p := p) (pureScalar p) (applications p fuel) n n (.calling (.internal f) args .stop m) .empty
  return (f, v)

/-- A successful cached execution supplies the original checker equation. -/
theorem checked (start : Option Memory.State) (p : CheckedProgram) (id : Clight.Ident)
    (args : List Value) (fuel : Nat) (out : Clight.Function × Value)
    (h : check start p id args fuel = some out) :
    checkFrom start p (applications p fuel) id args (stepBound fuel) = some out := by
  simpa only [check, loop_eq, checkFrom] using h
end CertiLean.EndToEnd.Replay.Stack
