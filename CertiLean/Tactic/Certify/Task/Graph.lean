/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Task.Wrapper
public import CertiLean.Tactic.Certify.Built.Inline
public import CertiLean.Tactic.Certify.Fresh.ForeignRuns

/-!
# Task starts on caller graphs

A caller graph builds every part of the counted heap needed to transfer
work. For nonvacuity, give the scheduler a closure with a single-threaded
count, and for a continuation also give it a pending task. The marking
loop changes the closure's count and skips the task's shared count.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.EmitC CertiLean.Runtime.Header.Inline

namespace Task.Start

open CertiLean.EndToEnd
open CertiLean.Source.Model (Answer ForeignCall ForeignParam)

/-- Every caller graph supplies the counted layout used by a task start. -/
theorem of_graph {codes : Lean.Name → Value} {w : BlockAllocation}
    {s : CertiLean.Runtime.State} {m : Memory.State} {ghost : MpzGhost} {entry : BlockAllocation}
    (held : HeapHeld .all codes True (fun _ => False) w s m) : tied ghost entry w s m := by
  have ready := held.tieHeld dispatcherIds
  refine ⟨ready.counts, codes, MpzGhost.withMalloc w s.heap, w, MpzGhost.withMalloc_framed _ _,
    MpzGhost.mallocHeaded_route _ _, ?_⟩
  exact {
    mpz := ready.tied.mpz
    released := fun _ => ready.tied.released rfl
    scalarHeaders := fun _ => ready.tied.scalarHeaders rfl
    closureHeap := fun _ => ready.tied.closureHeap rfl
    others := nofun
    scalarHeap := nofun
    reads := nofun
    byteSpace := nofun
    byteOwner := nofun
    byteArrays := nofun
    stringCaps := fun _ => nofun
    stringAreas := fun _ => nofun
    floatArrays := nofun
    arrayWrites := nofun
    externals := nofun
    cellWrites := fun _ => ready.tied.cellWrites rfl
    tasks := fun _ => ready.tied.tasks rfl }

/-- The graph version of the claim has no remaining caller premise. -/
instance onGraphs : OnGraphs tied Untied where
  ghost := fun _ => exists_untied
  tied := fun _ held _ _ => of_graph held

namespace Example

/-- A unary closure with no captured arguments. -/
private def closure := CertiLean.Runtime.HeapObject.initialClosure ``id 1 []

/-- The predecessor is already running on another thread. -/
private def task := opaqueObject (.multiThreaded 1) .task (.task .running)

/-- The closure is at address 0 and the predecessor at address 1. -/
private def state := ((CertiLean.Runtime.State.empty.allocate closure).1.allocate task).1

/-- The heap is a caller graph with a code pointer for the closure. -/
private theorem graph : HeapGraph.Extended
    (fun _ => .pointer Memory.empty.nextBlock Offset.zero) .empty state :=
  .pending .running (.ordinary .empty
    (.closure .empty (by decide) (by decide) rfl (fun _ => nofun)))
    trivial (fun _ => nofun) (fun _ => nofun) (fun _ _ => nofun) nofun
    ⟨Nat.one_pos, (show 1 + 0 < 0x60000000 by decide)⟩

/-- The arguments handed to the worker. -/
private def submit {α : Type} (c t : α) : (k : Start) → Work α k
  | .spawn => .spawn c
  | .link .bind => .link t c false
  | .link .map => .link c t false

/-- The work taken from the two addresses of the source heap. -/
private def work := submit (CertiLean.Runtime.Value.heap 0) (.heap 1)

/-- Arguments of the Lean declaration, including the erased types. -/
private def values (k : Start) : List SourceValue :=
  let args := (work k).arguments Work.flag (.tagged 0)
  match k with
  | .spawn => .tagged 0 :: args
  | .link _ => .tagged 0 :: .tagged 0 :: args

/-- The table reads its sample at priority zero, taking over the actual
objects on the heap. -/
private theorem reads (k : Start) : ForeignCall.Reads state k.op.1.params (values k)
    ((work k).arguments Work.flag (.tagged 0)) k.op.1.inputs := by
  have given (a : Nat) : ForeignParam.Reads state .given (.heap a) (.tagged 0) :=
    ⟨trivial, .inl rfl⟩
  have nat : ForeignParam.Reads state (.owned .natural) (.tagged 0) (.natural 0) :=
    ⟨⟨0, rfl⟩, rfl⟩
  have flag : ForeignParam.Reads state (.scalar .uint8 2) (Work.flag false) (.scalar (.uint8 0)) :=
    ⟨0, by decide, rfl, rfl⟩
  cases k with
  | spawn =>
    exact ⟨_, _, rfl, _, _, rfl, _, _, _, rfl, rfl, given 0, _, _, rfl, _, _, _, rfl, rfl,
      nat, rfl, rfl, rfl⟩
  | link kind =>
    cases kind <;>
      exact ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, _, rfl, rfl, given _, _, _, rfl, _, _, _,
        rfl, rfl, given _, _, _, rfl, _, _, _, rfl, rfl, nat, _, _, rfl, _, _, _, rfl, rfl,
        flag, rfl, rfl, rfl⟩

/-- The closure acquires a shared count in each traversal order. -/
private theorem mark (k : Start) :
    CertiLean.Runtime.ShareRun state (work k).objects (state.replaceObject 0 closure.share) := by
  have first : state.heap 0 = some closure := rfl
  have second : state.heap 1 = some task := rfl
  have kept : (state.replaceObject 0 closure.share).heap 1 = some task := rfl
  rcases k with _ | (_ | _)
  · exact .mark first rfl (children := []) rfl .done
  · exact .skip second (.inr ⟨1, rfl⟩) (.mark first rfl (children := []) rfl .done)
  · exact .mark first rfl (children := []) rfl (.skip kept (.inr ⟨1, rfl⟩) .done)

/-- The registered row has a source call on this graph. -/
private theorem taken (k : Start) : ∃ t r, k.step (values k) state t r := by
  let args := (work k).arguments Work.flag (.tagged 0)
  let shared := state.replaceObject 0 closure.share
  let resultPair := (Answer.task false).run [] shared
  refine ⟨resultPair.1, resultPair.2, of_registered (gives := ForeignCall.sampleAnswers) ?_
    ⟨args, k.op.1.inputs, k.op.1.result.sample, state, state, shared, reads k, ?_,
      ⟨⟨rfl, rfl⟩, ForeignCall.narrow_sample k.op⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rcases k with _ | (_ | _)
    · trivial
    · exact .inl rfl
    · exact .inl rfl
  · rw [result]; rfl
  · rw [result]; trivial
  · rw [result]; constructor
  · have drops : k.op.1.released k.op.1.inputs args = [.tagged 0] := by
      rcases k with _ | (_ | _) <;> rfl
    rw [drops]
    exact ⟨_, .tail (.tagged _ _ _) (.refl _ _), rfl⟩
  · have given : k.op.1.given k.op.1.inputs args = (work k).objects := by
      rcases k with _ | (_ | _) <;> rfl
    rw [given]
    exact mark k
  · rw [result]; rfl

/-- A represented closure and a represented task witness all premises of
the inline claim in the same memory. -/
theorem covered (k : Start) : Covers k.step tied k.code := by
  obtain ⟨program, within⟩ := Code.exists_in (code := k.code)
    (by rcases k with _ | (_ | _) <;> decide +kernel)
    (by rcases k with _ | (_ | _) <;> decide +kernel)
  obtain ⟨w, m, held, -⟩ := graph.fromEmpty Memory.empty
  obtain ⟨t, r, step⟩ := taken k
  have first := held.pointer (show state.heap 0 = some closure from rfl)
  have second := held.pointer (show state.heap 1 = some task from rfl)
  have priority : w.ValueRelation (.tagged 0) (.long (taggedWord 0)) :=
    ⟨.tagged 0 (by decide), trivial⟩
  have flag : w.ValueRelation (Work.flag false) (Work.bit false) :=
    ⟨valueRelation_scalarValue _ (.uint8 0), trivial⟩
  let submitted := submit (Value.pointer (w.embedding 0) Offset.zero)
    (.pointer (w.embedding 1) Offset.zero) k
  refine ⟨program, dispatcherIds, _, w, _, w, m, values k, state, t, r,
    submitted.arguments Work.bit (.long (taggedWord 0)), within,
    MpzGhost.withWord_route w state.heap, step, (held.relation dispatcherIds), of_graph held,
    held.reservedValid, ?_, ?_⟩
  · rcases k with _ | (_ | _)
    · exact .cons first (.cons priority .nil)
    · exact .cons second (.cons first (.cons priority (.cons flag .nil)))
    · exact .cons first (.cons second (.cons priority (.cons flag .nil)))
  · rcases k with _ | (_ | _)
    · exact fun _ => .cons rfl (.cons rfl .nil)
    · exact fun _ => .cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))
    · exact fun _ => .cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))

end Example
end Task.Start
end CertiLean.Tactic.Header.Inline
