/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Check
public import CertiLean.Tactic.Certify.CheckedTable.Graphs
public import CertiLean.Tactic.Certify.Built.WriterCells
public import CertiLean.Tactic.Certify.Route.Raise

/-!
# Callers of a checked file after its initializers

Keep the cells, the warm tables and the write permissions at the reader's
switches. The initializer returns a tie at `noCode`, so the caller can pick
the code pointers for its own graph.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable.File

open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation

variable {input : Closing.Input} {file : CheckedTable.File input}
  {member : Closing.Input} {more : RouteConfig}
  {ids : ProjectionHeaderClight.Identifiers}

/-- The normal initializer configuration covers every fixed switch. The
ordinary storage check and the scalar implication check the rest. -/
theorem extendsFilled (need : RouteConfig) (scalars strings floats bytes : Bool)
    (fields : (!need.scalars || scalars) = true)
    (stores : RouteConfig.storesFor
      ⟨{ RouteNeeds.filled scalars with stringWrites := strings, floats }, bytes⟩ need = true) :
    RouteConfig.Extends
      ⟨{ RouteNeeds.filled scalars with stringWrites := strings, floats }, bytes⟩ need := by
  have enabled {n m : Bool} (h : (!n || m) = true) (on : n = true) : m = true := by
    simpa only [on, Bool.not_true, Bool.false_or] using h
  simp only [RouteConfig.storesFor, Bool.and_eq_true] at stores
  exact ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, enabled fields, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, enabled stores.1.1, enabled stores.1.2, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩, enabled stores.2⟩

/-- Run an arbitrary reader at the switches it actually needs. This
retains both byte storage facts even when a later graph adds arrays. -/
theorem afterTied {after : AfterCells} (le : RouteConfig.Extends more file.need)
    (use : ∀ ⦃value reserved world state memory⦄, file.TypedCells value →
      (∀ codes, HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program)
        reserved world state memory) →
      (file.need.byteWrites = true → ByteStorage world state memory) →
      file.warm value reserved world memory →
      after value reserved world state memory) :
    AfterCells.WithTables input.program file.members file.module.statics file.module.cells
      (AfterCells.tied more input.program ids noCode file.module.cells) after := by
  intro value reserved world state memory warm start
  obtain ⟨typed, valid, entry, tie⟩ := start
  refine use typed (fun codes => ?_) (fun on =>
    ⟨tie.tied.byteSpace (le.byteWrites on), tie.tied.byteOwner (le.byteWrites on)⟩) warm
  exact TieHeld.heapHeld (projectionIds := ids) (entry := entry)
    ⟨tie.relation, tie.counts, (tie.tied.changeCode codes).restrictTo le.toExtends nofun⟩ valid

/-- The ordinary warm-call conclusion suffices for every graph built on
the initialized world. This form has no additional roots to install. -/
theorem graphsAfterTied {prims : (Name → SourceValue) → CertiLean.Runtime.Primitives}
    {base : MpzGhost → Runtime.Interface} {codes : Name → Value}
    (le : RouteConfig.Extends more file.need)
    (runs : ∀ value : Name → SourceValue, file.TypedCells value →
      RouteWarmModuleCallRefinesAt codes file.globals file.need base (prims value)
        (file.warm value) input.program ids file.declarations
        member.function member.declaration member.code) :
    AfterCells.WithTables input.program file.members file.module.statics file.module.cells
      (AfterCells.tied more input.program ids noCode file.module.cells)
      (AfterCells.graphs file.need.toRouteNeeds codes input.program
        (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
        (fun value => (prims value).closeCallsAt file.globals file.declarations)
        member.function member.declaration member.code) := by
  refine afterTied (file := file) le ?_
  intro value reserved world state memory typed held bytes warm
  exact (runs value typed).onGraphsWith (held codes) (fun _ _ _ h => h)
    bytes (fun _ _ => Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ warm)

end CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable.File
