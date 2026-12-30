/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.StringPush.Code

public import CertiLean.Tactic.Certify.String.Push.Call
public import CertiLean.Tactic.Certify.Route.Ready
public import CertiLean.Tactic.Certify.Built.Inline
public import CertiLean.Tactic.Certify.Held.Reader

/-!
# The inline certificate for `String.push`
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.StringPush

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model (StringWriteOp stringObject)

/-- A constructed caller graph supplies the writable blocks, capacities and
closure map for the writer. Only the contract's choice of MPZ ghost remains. -/
instance onGraphs : OnGraphs tied MpzTied where
  ghost := Counted.onGraphs.ghost
  tied := fun {codes _ _ _ _ _} _ held _ numbers => by
    have ready := held.tieHeld EndToEnd.dispatcherIds
    have small := ready.tied.restrictTo (need := need) (RouteNeeds.all_extends _) nofun
    exact ⟨ready.counts, codes, { small with mpz := numbers }⟩

/-- The premises hold together. Allocate the string through malloc with its
true capacity so the witness satisfies the deallocation invariant as well. -/
theorem covered : Covers (StringWriteOp.Step .push) tied code := by
  obtain ⟨p, within⟩ := Code.exists_in (code := code) (by decide +kernel) (by decide +kernel)
  let w := BlockAllocation.entry Memory.empty.nextBlock .witness
  let g := MpzGhost.withWord w CertiLean.Runtime.Heap.empty
  have route : g.Route w := MpzGhost.withWord_route _ _
  have ready := RouteTie.ready_empty Memory.empty (digits := .witness)
    (need := need) (code := fun _ => .undefined) (strings := True)
    (ghost := g) (projectionIds := EndToEnd.dispatcherIds)
  let cells := Memory.injectBytes (CertiLean.Runtime.stringRuntimeBytes "")
  obtain ⟨m, storage, made⟩ := Contract.StringStorage.exists Memory.empty "".length
    (cells := cells) (capacity := 5) (by decide +kernel) (by decide)
  have block := StringBlock.of_storage (text := "") storage (by decide +kernel) (by decide)
  obtain ⟨change, related⟩ := (RouteTie.stringWriteLaws (need := need) route.framed
    rfl rfl rfl trivial).allocate ready.1 ready.2 (fun _ h => h.elim) made
      (by decide +kernel) block
  let s := (CertiLean.Runtime.State.empty.allocate (stringObject "" 5)).1
  refine ⟨p, _, g, w, _, _, m, [.heap 0, .scalar (.uint32 'a'.val)], s,
    s.replaceObject 0 (stringObject ("".push 'a') 5), .heap 0,
    [.pointer Memory.empty.nextBlock Offset.zero, .int 'a'.val], within, route,
    ?_, change.relation, ⟨change.tied.1, _, change.tied.2⟩, fun _ h => h.elim,
    .cons related (.cons ⟨by constructor, trivial⟩ .nil), fun _ => .cons rfl (.cons rfl .nil)⟩
  exact ⟨0, stringObject "" 5, "", 5, _, rfl, rfl, rfl, rfl, rfl, 'a', rfl,
    .inPlace rfl (by decide +kernel) (by decide +kernel)⟩

/-- The header refines every source push. Only growth or shared ownership
requires the external implementation of `lean_string_push_cold`. -/
@[inline_row _root_.String.push]
theorem refines : Refines (StringWriteOp.table.Step .push) tied code where
  run := fun _ within _ _ _ _ route _ contracts _ _ _ _ step =>
    run within contracts route.framed step
  foreign := by
    intro contract member
    obtain rfl := List.mem_singleton.mp member
    decide +kernel
  covered := covered

end CertiLean.Tactic.Header.Inline.StringPush
