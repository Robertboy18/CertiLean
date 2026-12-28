/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.OrderedReader
import CertiLean.CompCert.V318.Concrete.Memory.StoreLoad

/-! # A reader with an initialized pointer in its own file

The two checked recordings agree on the module, the registered
initializer, and both emitted names. The reader already owns the pointer
block. Its remaining initialization calls preserve that block, so the
subsequent placement needs no link or change of permissions.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication.Supplier

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- There is no linking step or synthetic global for an owned pointer. -/
def PlacedHere (codes : Name → Value) (input : Closing.Input) (plan : StaticPlan)
    (names : List (Name × String)) (key : Name × String) (after : AfterCells)
    (tag : Nat) (xs : List Nat) : Prop :=
  let p := input.program.input
  let items := input.programCertificate.surfaceUnit.items
  let statics := plan.statics items names
  ∃ orig first slot,
    Global.initialMemory p = some orig ∧ StaticWorld p items codes plan first orig ∧
    (Global.ofProgram p).findSymbol (LiveRoot.entry key).2 = some slot ∧
    orig.validAccess .int64 slot 0 .writable = true ∧
    statics.Placed p (statics.PointerBlock p) first orig ∧
    ∀ digits, LiveRoot.Installed codes p statics key first slot orig after digits
      (rebuilt plan.state tag xs) (plan.state.next + 1)

/-- The caller graph and the specialization at the exact initialized contents. -/
def Defined (file : Supplier) (codes : Name → Value) (input : Closing.Input) (plan : StaticPlan)
    (names : List (Name × String)) (key : Name × String) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (access : Bool) (after : AfterCells) : Prop :=
  file.Matches input key ∧
  LiveRoot.Origin.defined.Runs codes input plan names key members pointers access after ∧
  file.Supplies key (PlacedHere codes input plan names key after)

/-- Use the symbol reserved in the reader's own initial memory. -/
theorem Checked.defined {file : Supplier} {codes : Name → Value} {input : Closing.Input}
    {plan : StaticPlan} {names : List (Name × String)} {key : Name × String}
    {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {access : Bool} {after : AfterCells}
    (ok : file.Checked key) (same : file.Matches input key)
    (read : LiveRoot.Origin.defined.Runs codes input plan names key members pointers access after) :
    file.Defined codes input plan names key members pointers access after := by
  refine ⟨same, read, ok.supplies ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ installed shape
  obtain ⟨_, _, _, orig, first, slot, linked, init, world, storage, placed, supply⟩ := read
  have own : linked = orig := storage.2.2
  subst linked
  obtain ⟨graph, root⟩ := installed.graph (codes := codes) plan.state shape
  exact ⟨orig, first, slot, init, world, storage.symbol, storage.writable, placed,
    fun digits => (supply digits _ graph).1 _ root⟩

/-- In the local case the slot after the reader's own initializers
already holds the exact memory and permissions used for placement. -/
theorem supply_eq {orig last : Memory.State} {slot : Block} (same : orig.AgreesAt last slot) :
    LiveRoot.supply last orig slot = last := by
  simp only [LiveRoot.supply, same.contents, same.currentPermission, same.maximumPermission,
    Memory.updateBlock_self]

/-- Slot preservation removes the need for any change to the memory
between the ordered calls and the placement of the reference. -/
theorem Checked.definedAfter {file : Supplier} {codes : Name → Value} {input : Closing.Input}
    {plan : StaticPlan} {names : List (Name × String)} {key : Name × String}
    {members : List Closing.Input} {units : List CellUnit} {order : InitializerOrder}
    {inits : List (Name × Clight.Ident)} {arities : CellUnit → GlobalInfo}
    {own : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {ids : ProjectionHeaderClight.Identifiers} {base : MpzGhost → Runtime.Interface}
    {need : RouteNeeds} {access : Bool} {after : AfterCells}
    (ok : file.Checked key) (matched : file.Matches input key)
    (read : LiveRoot.Origin.defined.Ordered codes input plan names key members units order inits
      arities own pointers cells ids base need access after) :
    file.DefinedAfter codes input plan names key members units order inits arities own pointers
      cells ids base need access after := by
  refine ⟨matched, read, ok.supplies ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ installed shape digits
  obtain ⟨_, _, _, _, _, _, _, start⟩ := read
  obtain ⟨orig, slot, linked, first, value, final, world, last, fuel, init, table, beginAt,
    storage, _, replay, calls, _, _, _, same, _, _, held⟩ := start digits
  have ownSlot : linked = orig := storage.2.2
  subst linked
  rw [supply_eq same] at held
  obtain ⟨graph, root⟩ := installed.graph (codes := codes) final.view shape
  exact ⟨orig, slot, first, value, final, world, last, fuel, init, table, beginAt,
    storage.symbol, replay, calls, same, (same.validAccess _ _ _).symm.trans storage.writable,
    (held _ graph).1 _ root⟩

end CertiLean.EndToEnd.IOPublication.Supplier
