/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Counted
public import CertiLean.Passes.CoalesceRC.CheckedRelease
public import CertiLean.Passes.ModuleBodies
public import CertiLean.Simulation.Concrete.Call.HeapBelow

/-!
# Transport Clight certificates through checked reference-count coalescing

The scalar and single-entry rules vary the entry body. The module rules also
rewrite every recursive callee. All rules preserve the emitted function,
runtime, memory conditions and continuations.
-/

@[expose] public section

namespace CertiLean.EndToEnd
open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

variable {program : CheckedProgram} {fn : Clight.Function} {decl : Decl .impure}
  {before after : Code .impure} {room : Nat} {globals : GlobalInfo}

/-- Transfer a scalar refinement to the code before the pass. -/
theorem Refines.beforeCoalescing {params contract}
    (proof : Refines program fn params after contract)
    (checked : CoalesceRC.Validated before after) :
    Refines program fn params before contract := by
  intro runtime prim satisfies ids args typed memory k result run
  exact proof runtime prim satisfies ids args typed memory k result (checked.exec.mp run)

/-- Keep the closure handler and the precise entry-count requirement. -/
theorem EntryCountedRefinesWith.beforeCoalescing {applyClosure}
    (proof : EntryCountedRefinesWith program fn decl after room globals applyClosure)
    (checked : CoalesceRC.Validated before after) :
    EntryCountedRefinesWith program fn decl before room globals applyClosure := by
  intro args state entry result body typed bound run
  exact proof args state entry result body typed bound (checked.exec.mp run)

end CertiLean.EndToEnd

namespace CertiLean.CoalesceRC
open Lean.Compiler.LCNF

/-- Apply the checked normal form independently to each declaration. -/
def normalizeModule (P : List (Decl .impure)) : List (Decl .impure) :=
  P.map (Source.mapBody fun c => normalize (codeFuel c) c)

/-- The normalized module answers every call exactly as before, even for
mutual recursion and partial applications at externally supplied arities. -/
theorem closeCallsAt_eq {P Q : List (Decl .impure)} (checked : normalizeModule P = Q)
    (globals : GlobalInfo) (prim : Runtime.Primitives) :
    prim.closeCallsAt globals Q = prim.closeCallsAt globals P := by
  subst Q
  unfold Runtime.Primitives.closeCallsAt normalizeModule
  refine congrArg (fun calls : Source.CallRel (Runtime.model (prim.withPartialApply globals)) =>
    ({ prim.withPartialApply globals with call := calls } : Runtime.Primitives)) ?_
  exact Source.mapBody_closedCall (rt := Runtime.model (prim.withPartialApply globals))
    (fun c => normalize (codeFuel c) c) (fun R s c v t =>
      normalize_iff { prim.withPartialApply globals with call := R } (codeFuel c)
        .empty s c (.returned v t)) P prim.call Source.Model.enter Source.Model.leave

/-- Ordinary closed calls also use the module's own arities, which are unchanged. -/
theorem closeCalls_eq {P Q : List (Decl .impure)} (checked : normalizeModule P = Q)
    (prim : Runtime.Primitives) :
    prim.closeCalls Q = prim.closeCalls P := by
  change prim.closeCallsAt (GlobalInfo.ofDecls Q) Q = prim.closeCallsAt (GlobalInfo.ofDecls P) P
  rw [closeCallsAt_eq checked, ← checked]
  unfold normalizeModule
  rw [Source.mapBody_globals]

end CertiLean.CoalesceRC

namespace CertiLean.EndToEnd
open Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete

/-- Recover a counted entry with its original callees, retaining external arities
and the same headroom requirement on the caller's heap. -/
theorem ModuleEntryCountedRefinesWith.beforeCoalescing {program runtime ids globals fn room}
    {P Q : List (Decl .impure)} {decl : Decl .impure} {before after : Code .impure}
    (proof : ModuleEntryCountedRefinesWith program runtime ids globals Q fn decl after room)
    (moduleCheck : CoalesceRC.normalizeModule P = Q)
    (entryCheck : CoalesceRC.Validated before after) :
    ModuleEntryCountedRefinesWith program runtime ids globals P fn decl before room := by
  unfold ModuleEntryCountedRefinesWith at proof
  rw [CoalesceRC.closeCallsAt_eq moduleCheck] at proof
  intro args state entry result body typed bound run
  exact proof args state entry result body typed bound (entryCheck.exec.mp run)

/-- Recover the original entry and recursive callees from a module certificate.
The Clight function and runtime are those of the compiled module. -/
theorem ModuleCallRefinesAt.beforeCoalescing {program runtime ids fn}
    {P Q : List (Decl .impure)} {decl : Decl .impure} {before after : Code .impure}
    (proof : ModuleCallRefinesAt program runtime ids Q fn decl after)
    (moduleCheck : CoalesceRC.normalizeModule P = Q)
    (entryCheck : CoalesceRC.Validated before after) :
    ModuleCallRefinesAt program runtime ids P fn decl before := by
  unfold ModuleCallRefinesAt at proof
  rw [CoalesceRC.closeCalls_eq moduleCheck] at proof
  intro args state entry result body typed bound run
  exact proof args state entry result body typed bound (entryCheck.exec.mp run)

end CertiLean.EndToEnd

namespace CertiLean.EndToEnd
open Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CoalesceRC

/-- Counts in the caller's heap suffice at function entry. Neither clearing
the local environment nor binding arguments changes a reference count. -/
private theorem entryRoom {pr : CertiLean.Runtime.Primitives} {params args state entry}
    {allocation memory budget need}
    (bound : bindParams (CertiLean.Runtime.model pr) params args (Source.Model.enter state) = some entry)
    (counts : Concrete.Runtime.CountsReady budget allocation state memory)
    (le : need ≤ budget) : Room need entry := by
  refine bindParams_invariant (rt := CertiLean.Runtime.model pr) (Room need)
    (fun _ _ _ h pos a o read => h pos a o read) bound ?_
  exact fun _ a o read => ((counts a o read).2.1).mono le

/-- Carry a counted refinement through a checked release rewrite. The same
headroom suffices when the computed demand is already within the budget. -/
theorem EntryCountedRefinesWith.beforeReleases {program fn globals applyClosure room budget}
    {decl : Decl .impure} {before after : Code .impure}
    (proof : EntryCountedRefinesWith program fn decl after room globals applyClosure)
    (matched : ReleaseMatch before after) (original : room ≤ budget)
    (enough : (prepare before).need ≤ budget) :
    EntryCountedRefinesWith program fn decl before budget globals applyClosure := by
  intro args state entry result body typed bound run reserved allocation memory values caller
    locals temps continuation temporary relation counts
  have moved := matched.exec rfl (entryRoom bound counts enough) run
  exact proof args state entry result body typed bound moved reserved allocation memory values
    caller locals temps continuation temporary relation (counts.mono original)

/-- The same transfer with a fixed table of recursive callees, preserving
the runtime interface, global arities and projection identifiers. -/
theorem ModuleEntryCountedRefinesWith.beforeReleases {program runtime ids globals P fn room budget}
    {decl : Decl .impure} {before after : Code .impure}
    (proof : ModuleEntryCountedRefinesWith program runtime ids globals P fn decl after room)
    (matched : ReleaseMatch before after) (original : room ≤ budget)
    (enough : (prepare before).need ≤ budget) :
    ModuleEntryCountedRefinesWith program runtime ids globals P fn decl before budget := by
  intro args state entry result body typed bound run reserved allocation memory values caller
    locals temps continuation temporary relation counts
  have moved := matched.exec rfl (entryRoom bound counts enough) run
  exact proof args state entry result body typed bound moved reserved allocation memory values
    caller locals temps continuation temporary relation (counts.mono original)

end CertiLean.EndToEnd
