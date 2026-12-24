/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Built.Graph
import CertiLean.Contract.Rows.Inline.Objects

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd

namespace CertiLean.EndToEnd

/-- Build the objects of a graph in fresh blocks over any starting memory. -/
theorem HeapGraph.fromEmpty {codes : Name → Value} {s : CertiLean.Runtime.State}
    (graph : HeapGraph codes .empty s) (initial : Memory.State) :
    ∃ allocation memory, HeapHeld .all codes True (fun _ => False) allocation s memory := by
  let start : BlockAllocation := ⟨0, initial.nextBlock, fun _ => initial.nextBlock,
    fun h => False.elim (Nat.not_lt_zero _ h), fun h => False.elim (Nat.not_lt_zero _ h)⟩
  have held : HeapHeld .all codes True (fun _ => False) start .empty initial :=
    ⟨rfl, rfl, ⟨fun _ _ => nofun, fun _ _ => nofun⟩,
      fun _ _ => nofun, fun _ => nofun, fun _ _ => nofun⟩
  obtain ⟨allocation, memory, _, _, after, _⟩ := graph.realize held
  exact ⟨allocation, memory, after⟩

open CertiLean.Runtime (Heap HeapObject)

/-- Every object of a graph over the empty state has a count. In particular
there are no read-only static arrays or compacted string objects. -/
theorem HeapGraph.counted {codes : Name → Value} {s : CertiLean.Runtime.State}
    (graph : HeapGraph codes .empty s) :
    ∀ a obj, s.heap a = some obj → obj.header.references ≠ .uncounted := by
  have insert {heap : Heap} {addr} {o : HeapObject}
      (prior : ∀ a obj, heap a = some obj → obj.header.references ≠ .uncounted)
      (counted : o.header.references ≠ .uncounted) :
      ∀ a obj, heap.insert addr o a = some obj → obj.header.references ≠ .uncounted := by
    intro a obj found
    unfold Heap.insert at found
    split at found
    · cases found
      exact counted
    · exact prior a obj found
  induction graph with
  | empty => exact fun _ _ => nofun
  | cell _ _ _ single _ _ ih => exact insert ih (by rw [single]; nofun)
  | _ => exact insert (by assumption) (by nofun)

end CertiLean.EndToEnd

namespace CertiLean.Tactic.Header.Inline
open CertiLean.Tactic.Certify

/-- The inline call on a graph of caller objects. The construction supplies the
target heap before the choice of step and the runtime with its contracts. -/
def GraphRefines (step : Step) (code : Code) : Prop :=
  ∀ codes state, HeapGraph codes .empty state →
      ∃ allocation memory, HeapHeld .all codes True (fun _ => False) allocation state memory ∧
      ∀ program, code.In program →
        ∀ ids runtime ghost entry, MpzGhost.Route ghost entry →
        DataRuntimeIncludes runtime program ids →
        ContractLayer.IncludesOf code.contracts runtime ghost →
        ∀ arguments final result, step arguments state final result →
        ∀ targets, allocation.ArgumentsRelation (presentBy code.dropped arguments) targets →
          ArgumentsCasted program runtime memory (code.function.parameters.map Prod.snd) targets →
          ∀ caller locals temps continuation temporary,
            ClightCallReturns program runtime ids (fun _ => False) (fun _ => False)
              code.function targets caller locals temps continuation temporary memory allocation
              (fun _ => True) final result

/-- A held graph has all array, string and thunk representations. Its count
stores supply the actual reference counts for the object headers. -/
theorem Refines.graph {step : Step} {code : Code} (row : Refines step Objects code) :
    GraphRefines step code := by
  intro codes state graph
  obtain ⟨allocation, memory, h⟩ := graph.fromEmpty Memory.empty
  refine ⟨allocation, memory, h, ?_⟩
  intro program within ids runtime ghost entry route data contracts args final result taken
    targets related casts caller locals temps k tmp
  have ready := h.tieHeld ids
  have tied : Objects ghost entry allocation state memory := by
    refine ⟨?_, fun _ => ready.counts⟩
    rw [ArrayCall.GatedRouteTie.self_eq]
    refine ArrayCall.ReadTie.route ?_ ready.counts
    have reads := ready.tied.reads rfl
    refine ⟨?_, fun _ => ⟨?_, (reads.2 trivial).2⟩⟩
    · intro a obj size cap xs found payload
      obtain ⟨vs, ⟨fields, length, slots, _, count⟩, words⟩ :=
        reads.1 a obj size cap xs found payload
      have writes := (h.objects a obj found).writes rfl (graph.counted a obj found)
      exact ⟨vs, ⟨fields, length, slots, fun _ => writes size cap xs payload, count⟩, words⟩
    · intro a obj size cap len bytes found payload
      obtain ⟨text, same, b, eq, fits, _, rest⟩ :=
        (reads.2 trivial).1 a obj size cap len bytes found payload
      cases eq
      have area := (h.objects a obj found).stringAreas rfl rfl (graph.counted a obj found)
        size cap len bytes payload
      exact ⟨text, same, _, rfl, fits, area.header, rest⟩
  obtain ⟨v, m, w, traces, steps, ext, frame, after, _, value, typed⟩ :=
    row.run within route data contracts taken _ _ _ _ caller locals temps k tmp ready.relation
      tied h.reservedValid related casts
  exact ⟨v, m, w, traces, steps, ext, frame, after, value, typed⟩

end CertiLean.Tactic.Header.Inline
