/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.Supplier

/-! # From the supplying file's initial memory to the reader

The source answer table is arbitrary. A particular successful reply in
the domain of the checked arithmetic yields an execution with the exact
computed fields. An admitted IO error yields an execution that returns
the error before publication.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication.Supplier

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model

variable {f : Supplier} {key : Name × String}

/-- Every execution uses an answer at exactly the eight-byte request.
The surrounding tables cannot supply a local function or cached value
instead of that operation. -/
def Consumes (file : Supplier) : Prop :=
  ∀ gives value s result,
    Exec (CertiLean.Runtime.model (file.primitives gives value))
      .empty s file.input.code result →
    ∃ x, gives.has file.op.1 [.scalar (.usize 8)] x ∧
      file.op.1.result.Has file.op.1.strings x ∧
      file.op.1.Narrow [.scalar (.usize 8)] x ∧ x.Fits

/-- In particular, an empty answer relation allows no such execution. -/
theorem Checked.consumes (ok : f.Checked key) : f.Consumes := by
  intro gives value s result ran
  let calls := f.members.map Closing.Input.declaration
  have outside : ∀ d ∈ calls, d.name ≠ f.op.1.name := by
    intro d mem same
    have inside := List.contains_iff_mem.mpr
      (List.mem_map.mpr ⟨d, mem, same⟩ : f.op.1.name ∈ calls.map (·.name))
    simp only [calls, List.map_map, Function.comp_def, ok.outside] at inside
    contradiction
  obtain ⟨_, _, _, step⟩ := ok.request.step (op := f.op) (g := GlobalInfo.ofDecls calls)
    (stored := Closing.tablesStored f.pointers f.cells value) (small := f.smallTags)
    (gives := gives) outside (ok.uncached _) ran
  exact answer ok.row.params step

/-- Read the final source state and table out of the checked execution
of the dependencies. Positivity rules out the replay-failure sentinel. -/
theorem Checked.tables (ok : f.Checked key) (gives : ForeignAnswers) :
    let statics := f.plan.statics f.input.programCertificate.surfaceUnit.items f.names
    ∃ value s, (∀ p ∈ statics.pointers, value p.1 = .heap (statics.address p.1)) ∧
      InitializersRun value (f.units gives) f.plan.state s ∧ s.next = f.start := by
  intro statics
  have endAt := ok.reached gives
  unfold frontier at endAt
  rw [StaticPlan.replayState_eq] at endAt
  split at endAt
  · exact False.elim (Nat.ne_of_lt ok.positive endAt)
  · rename_i value last ran
    obtain ⟨kept, initialized⟩ := CellReplay.run_sound ran
    refine ⟨value, last.view, ?_, initialized, endAt⟩
    intro p mem
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp mem
    exact kept entry.1 (List.mem_map_of_mem member)

/-- Start with the checked initializers and end at the actual supplier
return, including its source execution and its Clight traces. -/
def Delivered (file : Supplier) (key : Name × String) (gives : ForeignAnswers)
    (base : MpzGhost → Runtime.Interface) (codes : Name → Value)
    (result : SourceAddress → (Block → Prop) → BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∃ value s final r,
    Exec (CertiLean.Runtime.model (file.primitives gives value)) .empty (file.initial s)
      file.input.code (.returned (.heap r) final) ∧
    Started file.input key base file.plan file.names (file.units gives) (file.order gives)
      file.inits value s (Source.Model.leave s final) (.heap r) (fun reserve w t m =>
        BuiltMemory file.need codes file.input.program (file.warm value) reserve w t m ∧
        result r reserve w t m)

/-- Return the error payload in the original result wrapper. -/
def Rejected (r : SourceAddress) (_ : Block → Prop) (w : BlockAllocation)
    (t : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  Failed t r ∧ ∃ error, GeneratedMain.Representation.Result dispatcherIds
    (.pointer (w.embedding r) Offset.zero) m (.error error)

/-- Publication of the exact fields in the supplier's slot and their
realization by the reader in its independently linked memory. -/
def Published (file : Supplier) (key : Name × String) (codes : Name → Value)
    (accept : Nat → List Nat → Prop) (seed : Nat) (r : SourceAddress)
    (reserve : Block → Prop) (w : BlockAllocation) (t : CertiLean.Runtime.State)
    (m : Memory.State) : Prop :=
  ∃ a b, Returned t r a b 0 (file.fields seed) ∧
    Installed file.input.program key.2 file.need codes r a b 0 (file.fields seed) reserve w t m ∧
    accept 0 (file.fields seed)

/-- Only the successful execution supplies a reader. The two runtime
instances are independent. The word bound is the domain of the current
source conversion, not a property of a random byte source. -/
def Supplies (file : Supplier) (key : Name × String) (accept : Nat → List Nat → Prop) : Prop :=
  Registered file.input key.1 key.2 ∧ ByteRow file.op ∧ file.Consumes ∧
  ∀ gives base, RouteRuntime file.input.program base (.tables gives) file.asked →
  ∀ codes,
    (∀ (a b c d e g h i : UInt8) (capacity : Nat),
      8 ≤ capacity → 24 + capacity < UInt64.size →
      gives.has file.op.1 [.scalar (.usize 8)] (bytes capacity [a,b,c,d,e,g,h,i]) →
      (decoded a b c d e g h i).toNat < 2^63 →
      file.Delivered key gives base codes
        (file.Published key codes accept (decoded a b c d e g h i).toNat)) ∧
    (∀ e, Shape.ioError.Has [] e → (Answer.node 1 [e] []).Fits →
      gives.has file.op.1 [.scalar (.usize 8)] (.node 1 [e] []) →
      file.Delivered key gives base codes Rejected)

/-- A reader needs only the exact fields that the supplier installed. -/
def Accepts (file : Supplier) (key : Name × String) (accept : Nat → List Nat → Prop) : Prop :=
  ∀ codes r a b tag xs reserve w t m,
    Installed file.input.program key.2 file.need codes r a b tag xs reserve w t m →
    Returned t r a b tag xs → accept tag xs

/-- Compose the symbolic execution and the two recorded refinements.
Every arithmetic bound except the first conversion follows from the
two positive small moduli. -/
theorem Checked.supplies (ok : f.Checked key) {accept : Nat → List Nat → Prop}
    (ready : f.Accepts key accept) : f.Supplies key accept := by
  refine ⟨ok.known, ok.row, ok.consumes, ?_⟩
  intro gives base runtime codes
  obtain ⟨value, s, same, initialized, next⟩ := ok.tables gives
  have boot := ok.ready gives base runtime
  have run := ok.built gives base runtime value
  have initial : {s with next := f.start} = s := by rw [← next]
  constructor
  · intro a b c d e g h i capacity length size given small
    let n := (decoded a b c d e g h i).toNat
    obtain ⟨lo, hi, lo', hi'⟩ := ok.small
    have one := Nat.mod_lt n lo
    have two := Nat.mod_lt (n / f.first) lo'
    have check := ok.success gives value s a b c d e g h i capacity small
      (Nat.lt_of_le_of_lt (Nat.div_le_self n _) small)
      (Nat.lt_trans one hi) (Nat.lt_trans two hi')
      (Nat.lt_of_le_of_lt one hi) (Nat.lt_of_le_of_lt two hi')
    rw [initial] at check
    obtain ⟨⟨final,v⟩, found, seen⟩ := Option.map_eq_some_iff.mp check
    simp only [observe, Prod.mk.injEq] at seen
    obtain ⟨rfl, last, wrapper, root, child⟩ := seen
    have exec := replay_sound (u := f.unit gives)
      (stored := Closing.tablesStored f.pointers f.cells value)
      (ok.row.success (data := [a,b,c,d,e,g,h,i]) length size given) rfl found
    have shape : Returned (Source.Model.leave s final) (f.start + 1)
        (f.start + 3) (f.start + 2) 0 (f.fields n) :=
      ⟨wrapper, root, child, Nat.lt_succ_self _, rfl, last.symm⟩
    have fresh : s.next ≤ f.start + 2 := by rw [next]; exact Nat.le_add_right ..
    refine ⟨value, s, final, _, exec, boot.call (codes := codes) ok.le ok.empty same
      initialized ?_⟩
    intro typed
    have call := ok.known.call ok.drops (run typed codes) ok.typed
      (ok.boundAt gives value s) ok.omitted exec shape fresh
    exact call.2.mono (fun pre => pre) (fun post =>
      ⟨post.1, _, _, shape, post.2, ready _ _ _ _ _ _ _ _ _ _ post.2 shape⟩)
  · intro e typed fits given
    obtain ⟨form, reply⟩ := ok.row.error typed fits given
    have check := ok.error gives value s e form
    rw [initial] at check
    obtain ⟨⟨final,v⟩, found, seen⟩ := Option.map_eq_some_iff.mp check
    obtain ⟨r, rfl, failed⟩ := failure_sound (s := s) seen
    have exec := replay_sound (u := f.unit gives)
      (stored := Closing.tablesStored f.pointers f.cells value) reply rfl found
    refine ⟨value, s, final, r, exec, boot.call (codes := codes) ok.le ok.empty same
      initialized ?_⟩
    intro valid
    have call := run valid codes _ _ _ _ _ ok.typed (ok.boundAt gives value s) exec
    rw [ok.omitted] at call
    exact call.mono (fun pre => pre.1)
      (fun post => ⟨post, failed, failed.read (post.1.relation dispatcherIds)⟩)

end CertiLean.EndToEnd.IOPublication.Supplier
