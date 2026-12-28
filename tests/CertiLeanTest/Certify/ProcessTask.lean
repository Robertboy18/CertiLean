/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Process.Graphs
import CertiLean.Tactic.Certify.Process.Reached
import CertiLean.Tactic.Certify.Process.Publish
import CertiLean.EndToEnd.Closing.Closure.ProgramStates
import CertiLean.Tactic.Axioms

/-! The entry task of a collector without an input writer. -/

namespace CertiLeanTest.Certify.ProcessTask

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ForeignAnswers Interleaving WaitOp)
open CertiLean.Source.Model.FixedTask FixedTask

/-- Even after arbitrary admitted scheduler changes at the call, a fixed
task cannot yield another value or one from an unregistered slot. -/
theorem exactResult {slots : Slots} {gives : ForeignAnswers}
    {s t : CertiLean.Runtime.State} {o : CertiLean.Runtime.HeapObject}
    {a : SourceAddress} {ty v result : SourceValue} (below : s.HeapBelowNext)
    (found : s.heap a = some o) (rc : o.header.references = .uncounted)
    (task : o.payload = .task (.finished v))
    (step : scheduled slots gives [ty, .heap a] s t result) :
    slots a = some v ∧ result = v := by
  obtain ⟨x, _, ⟨before, own, _⟩, args, start, _, finish⟩ := step
  rw [args, finish] at own
  rw [start] at before
  have kept := before.frame.2.keepsFixed below found ⟨rc, by rw [task]; rfl⟩
  rcases own with ⟨_, _, _, same, taken, _⟩ | ⟨_, _, same, chosen, held, _⟩
  · cases same
    cases Option.some.inj (kept.symm.trans taken.found)
    obtain ⟨_, counted⟩ := taken.counted
    rw [rc] at counted
    cases counted
  · cases same
    obtain ⟨_, atTask, _, _, actual⟩ := held.task
    cases Option.some.inj (kept.symm.trans atTask)
    cases task.symm.trans actual
    exact ⟨chosen, rfl⟩

/-- The one-field Except.ok () object of binOutput._closed_2. -/
def okInfo : Lean.Compiler.LCNF.CtorInfo := ⟨``Except.ok, 1, 1, 0, 0⟩

/-- Realize the static child at the next address of any starting graph. -/
def ready (s : CertiLean.Runtime.State) : CertiLean.Runtime.State :=
  let obj := constructorWith okInfo [.tagged 0] [] []
  (s.allocate obj).1.replaceObject s.next (obj.withReferences .uncounted)

/-- The result of Task.pure and the completed publication support both a
source get and the ordinary Get relation, on the actual created blocks. -/
theorem writer {codes : Name → Value} {reserved : Block → Prop} {w : BlockAllocation}
    {s : CertiLean.Runtime.State} {m : Memory.State} (held : HeapHeld .all codes True reserved w s m)
    (gives : ForeignAnswers) (alone : ∀ x : Interleaving, x.Alone → gives.others WaitOp.get.symbol x)
    (ty : SourceValue) :
    let t := ready s
    let v : SourceValue := .heap s.next
    let slots := one t.next v
    let u := publish t v
    ∃ memory, HeapHeld .all codes True reserved w.extend.extend u memory ∧
      Physical slots w.extend.extend u memory ∧
      Source.Model.RefOp.Step (.make .finished) [ty, v] t
        (t.allocate (pureTask v)).1 (.heap t.next) ∧
      CertiLean.Runtime.MarkCell (.heap t.next) (t.allocate (pureTask v)).1 u ∧
      scheduled slots gives [ty, .heap t.next] u u v ∧
      Contract.WaitCall.Get [.pointer (w.extend.extend.embedding t.next) Offset.zero]
        memory (.pointer (w.extend.extend.embedding s.next) Offset.zero) memory := by
  intro t v slots u
  have small : GraphValue s (.tagged 0) := .small (by decide)
  obtain ⟨obj, target, related⟩ := small.word held
  obtain ⟨_, _, fresh⟩ := held.exists_constructor (info := okInfo) (words := []) (bytes := [])
    (fields := [.tagged 0]) (targets := [target])
    (by unfold CtorReady okInfo RuntimeLimits.lean64; decide) rfl (.cons related .nil)
    (by simp [CertiLean.Runtime.allObjectValues, obj]) rfl rfl
  obtain ⟨_, _, _, initial, _⟩ := fresh.makePersistent (s.allocate_lookup _) rfl
  have stored : t.heap s.next =
      some ((constructorWith okInfo [.tagged 0] [] []).withReferences .uncounted) :=
    CertiLean.Runtime.Heap.insert_self _ _ _
  have fixed : FixedValue t v := .heap stored rfl
  obtain ⟨make, marked⟩ := published_cell initial fixed ty
  obtain ⟨memory, _, final, physical, _⟩ := construct initial (.pointer stored) fixed
  have chosen : slots t.next = some v := ite_eq_left rfl
  obtain ⟨done, block⟩ := physical _ _ chosen
  obtain ⟨word, value, get⟩ := read (final.tieHeld dispatcherIds).counts done block
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp value
  exact ⟨memory, final, physical, make, marked,
    Source.Model.Beside.of_own alone (.inr ⟨ty, _, rfl, chosen, done, rfl⟩), get⟩

#assert_axioms exactResult writer
#assert_axioms prefix CertiLean.Source.Model.FixedTask
#assert_axioms prefix CertiLean.CompCert.V318.Concrete.Runtime.FixedTask
#assert_axioms prefix CertiLean.EndToEnd.PreservesPersistent
#assert_axioms HeapGraph.realizeKeeping HeapGraph.Extended.realizeKeeping

end CertiLeanTest.Certify.ProcessTask
