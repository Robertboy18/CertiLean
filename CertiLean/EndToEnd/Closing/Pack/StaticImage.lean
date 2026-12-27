/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.ArrayPersistent.ReadOnly
public import CertiLean.EndToEnd.Closing.Pack.Transition

/-! # Carrying a static array across a publication boundary -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Tactic.Certify.ArrayCall
open CertiLean.Tactic.Certify.ArrayCall.PersistentPush

/-- A global backing object is outside the reserved slots. The read-only frame
keeps the object itself, including capacity, and its contents remain available. -/
theorem Transition.staticImage {program : CheckedProgram} {reserved : Block → Prop}
    {slot cell : Clight.Ident} {initial m n : Memory.State} {w next : BlockAllocation}
    {s t : CertiLean.Runtime.State} {a cap vs}
    (step : Transition program reserved slot cell initial m n w next s t)
    (before : AllocationStateRelation dispatcherIds reserved w s m)
    (after : AllocationStateRelation dispatcherIds reserved next t n)
    (counts : CountsReady 0 next t n)
    (image : Image w s m a cap vs) (fixed : PersistentPush.readOnly m (w.embedding a)) :
    Image next t n a cap vs ∧ PersistentPush.readOnly n (next.embedding a) := by
  have agree := step.readOnly.agrees _ (before.heapBlockValid image.source) fixed
  refine ⟨image.of_agreesAt before after counts step.extendsWorld step.objects agree, ?_⟩
  intro i
  rw [step.extendsWorld.toBlock_eq (before.heapAddressBelow image.source), ← agree.hasPermission]
  exact fixed i

end CertiLean.EndToEnd.Closing.Pack
