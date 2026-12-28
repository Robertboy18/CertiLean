/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Graph
public import CertiLean.Tactic.Certify.PersistentRef.Endpoint
public import CertiLean.Tactic.Certify.Built.Cells

/-! # Calling a persistent-reference reader on a caller graph

The reader receives its ordinary warm tables and the additional facts
about persistent references. Extending the heap preserves each such
block at the same address with the same permissions.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.PersistentRef

open Lean Lean.Compiler.LCNF CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- All warm tables, counts and slot representations at one code map. -/
def placed (need : RouteNeeds) (codes : Name → Value) (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : AfterCells :=
  fun value keep w state m =>
    AfterCells.atCodes need codes program members pointers cells value keep w state m ∧
    Slots w state m

/-- Execute the checked member at every graph over the initialized heap.
The target argument casts and exact return observations are unchanged. -/
theorem graphsWith {input : Closing.Input} {file : CheckedTable.File input}
    {more : RouteNeeds} {codes : Name → Value} {base : MpzGhost → Runtime.Interface}
    {fn : Clight.Function} {decl : Decl .impure} {body : Code .impure}
    {source : (Name → SourceValue) → CertiLean.Runtime.Primitives}
    {value : Name → SourceValue} {reserved : Block → Prop}
    {w : BlockAllocation} {start : CertiLean.Runtime.State} {m : Memory.State}
    (le : more.Extends file.need.toRouteNeeds) (noBytes : file.need.byteWrites = false)
    (runs : (∀ cell ∈ file.module.cells, GeneratedValueType (value cell.1) cell.2.1) →
      ∀ entry heap, file.WarmRun value (base (MpzGhost.withMalloc entry heap).headed)
        (source value) (Along (file.tie codes entry heap)) fn decl body)
    (initial : placed more codes input.program file.members file.module.statics file.module.cells
      value reserved w start m) :
      (AfterCells.graphs file.need.toRouteNeeds codes input.program
        (fun w heap => base (MpzGhost.withMalloc w heap).headed)
        (fun value => (source value).closeCallsAt file.globals file.declarations) fn decl body)
        value reserved w start m := by
  obtain ⟨⟨typed, built⟩, slots⟩ := initial
  intro state graph
  have init := built.restrictTo le
  obtain ⟨allocation, memory, ext, same, kept, h, stable, _⟩ := graph.realizeKeeping init.1
  have remain := slots.extend init.1 ext stable (earlier graph)
  have warm := Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ init.2 ext kept
  refine ⟨allocation, memory, same, h, ?_⟩
  intro args entry result final params bound exec targets related casts caller locals temps k tmp
  have ready := h.tieHeld Program.GeneratedMainInlineHeader.identifiers.projection
  have tie : file.tie codes allocation state.heap allocation state memory :=
    { ready.tied with
      byteSpace := fun on => nomatch noBytes.symm.trans on
      byteOwner := fun on => nomatch noBytes.symm.trans on }
  obtain ⟨v, m', w', traces, steps, extension, frame, after, _, word, resultType⟩ :=
    runs typed allocation state.heap args state entry result final params bound exec
      reserved allocation memory targets caller locals temps k tmp ready.relation
      ⟨ready.counts, tie, remain⟩ h.reservedValid warm related casts
  exact ⟨v, m', w', traces, steps, extension, frame, after.withIds _, word, resultType⟩

/-- Specialize to the noninterleaved persistent-reference table. -/
theorem graphs {input : Closing.Input} {file : CheckedTable.File input}
    {more : RouteNeeds} {codes : Name → Value} {base : MpzGhost → Runtime.Interface}
    {fn : Clight.Function} {decl : Decl .impure} {body : Code .impure}
    (le : more.Extends file.need.toRouteNeeds) (noBytes : file.need.byteWrites = false)
    (runs : ∀ value, (∀ cell ∈ file.module.cells, GeneratedValueType (value cell.1) cell.2.1) →
      Runs file value codes base fn decl body) :
    (placed more codes input.program file.members file.module.statics file.module.cells).Implies
      (AfterCells.graphs file.need.toRouteNeeds codes input.program
        (fun w heap => base (MpzGhost.withMalloc w heap).headed)
        (prims file) fn decl body) :=
  fun value _ _ _ _ held => graphsWith (source := source file) le noBytes (runs value) held

end CertiLean.Tactic.Certify.PersistentRef
