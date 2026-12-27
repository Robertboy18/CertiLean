/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Contract.Rows.Inline.TaskBody
public import CertiLean.Contract.Rows.Inline.TaskBody
public import CertiLean.Tactic.Certify.Built.Inline

/-!
# An owning read from a finished task

The source step of `Task.get` returns the task's value and transfers a reference
to the caller. The inline body does so for a task with any representable
reference count. A caller graph supplies the counts and the words of its tasks.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Task

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.Source.Model (WaitOp)

/-- The caller supplies the counts and task layout used by the waiting thread. -/
def Tasks : Tie := fun _ _ => WithCounts 0 TasksHeld

/-- Every graph built by the caller satisfies these two memory conditions. -/
instance onGraphs : OnGraphs Tasks Untied where
  ghost := fun _ => exists_untied
  tied := fun _ held _ _ =>
    ⟨(held.tieHeld dispatcherIds).counts, (held.tieHeld dispatcherIds).tied.tasks rfl⟩

/-- The domain is inhabited. A shared task holding a scalar gives a source
step, a memory representing its state, and arguments castable in every runtime. -/
theorem covered : Covers (WaitOp.table.Step .get) Tasks get := by
  obtain ⟨program, within⟩ := Code.exists_in (code := get) (by decide +kernel) (by decide +kernel)
  let obj := opaqueObject (.multiThreaded 2) .task (.task (.finished (.tagged 0)))
  let s := (CertiLean.Runtime.State.empty.allocate obj).1
  have graph : HeapGraph.Extended (fun _ => .undefined) .empty s :=
    .finished .empty (.small (by decide)) ⟨Nat.two_pos, (show 2 + 0 < 0x60000000 by decide)⟩
  obtain ⟨w, m, held, -⟩ := graph.fromEmpty Memory.empty
  have found : s.heap 0 = some obj := rfl
  obtain ⟨t, step⟩ : ∃ t, WaitOp.Step .get [.tagged 0, .heap 0] s t (.tagged 0) :=
    ⟨_, _, _, _, rfl, ⟨found, ⟨2, rfl⟩, rfl⟩, trivial, _, .taggedChecked _ _ _,
      .inl (.tail (.nonfinal found rfl) (.refl _ _))⟩
  have ready := held.tieHeld dispatcherIds
  exact ⟨program, dispatcherIds, _, w, _, w, m, [.tagged 0, .heap 0], s, t, .tagged 0,
    [.pointer (w.embedding 0) Offset.zero], within, MpzGhost.withWord_route w s.heap, step,
    ready.relation, ⟨ready.counts, ready.tied.tasks rfl⟩, held.reservedValid,
    .cons (held.pointer found) .nil, fun _ => .cons rfl .nil⟩

/-- `lean_task_get_own` implements the source step of `Task.get` once a task
has its value. The proof handles both a task retained by other owners and the
last reference, including the release of its result. -/
@[inline_row _root_.Task.get]
theorem get_refines : Refines (WaitOp.table.Step .get) Tasks get :=
  refines_of_updates (good := WithCounts 0 TasksHeld)
    (fun relation extension kept tied =>
      ⟨CountsReady.keepsPreserveTarget 0 relation extension kept tied.1,
        (TasksHeld.routeKeeps dispatcherIds (fun _ => .undefined)).preserveTarget
          relation extension kept tied.2⟩)
    (by
      rintro program runtime ids ghost within data contracts args s t value step
        reserved w m vs relation tied related _
      obtain ⟨_, a, _, rfl, held, leaves⟩ := step
      change w.ArgumentsRelation [.heap a] vs at related
      obtain ⟨_, rfl, rest⟩ := heap_argument related
      cases rest
      obtain ⟨word, raised, out, result, finished, inc, dec, steps⟩ :=
        Contract.WaitCall.takeValue (scalars := false)
          (TasksHeld.routeKeeps ids (fun _ => .undefined)).step
          (fun h => h) relation tied held leaves
      exact ⟨out, word, updates within data.refCount contracts (relation.heapBlockValid held.found)
        finished inc dec, steps.frame.agrees, steps.relation, steps.tied, result⟩)
    (by decide +kernel) covered

end CertiLean.Tactic.Header.Inline.Task
