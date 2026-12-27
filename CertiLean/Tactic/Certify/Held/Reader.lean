/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Route.All
public import CertiLean.EndToEnd.Closing.Route.BuilderRuns
public import CertiLean.Tactic.Certify.Held.Cells

/-! # Reusing a reader after its initializers

An initializer can need more of the heap than the function reading the result.
Keep the reader's checked program, code and runtime. Project the stronger
invariant of the final heap to the components its call proof expects.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean CertiLean.EmitC.Simulation

/-- Each object property required by the reader follows from the corresponding
property in the larger tie. Byte writes have a separate storage condition. -/
theorem RouteTie.restrictTo {more need : RouteConfig} {code : Name → Value} {strings : Prop}
    {ghost : MpzGhost} {entry world : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (tied : RouteTie more code strings ghost entry world state memory)
    (le : more.toRouteNeeds.Extends need.toRouteNeeds)
    (writes : need.byteWrites = true → more.byteWrites = true) :
    RouteTie need code strings ghost entry world state memory where
  mpz := tied.mpz
  released h := tied.released (le.drops h)
  scalarHeaders h := tied.scalarHeaders (le.drops h)
  closureHeap h := tied.closureHeap (Bool.or_eq_true _ _ |>.mpr
    ((Bool.or_eq_true _ _ |>.mp h).imp le.drops le.closures))
  others h := tied.others (le.tags h)
  scalarHeap h := tied.scalarHeap (le.scalars h)
  reads h := tied.reads (le.arrays h)
  byteSpace h := tied.byteSpace (writes h)
  byteOwner h := tied.byteOwner (writes h)
  byteArrays h := tied.byteArrays (le.bytes h)
  stringCaps h s := tied.stringCaps (le.drops h) (le.stringWrites s)
  stringAreas h s := tied.stringAreas (le.drops h) (le.stringWrites s)
  floatArrays h := tied.floatArrays (le.floats h)
  arrayWrites h := tied.arrayWrites (le.writes h)
  externals h := tied.externals (le.handles h)
  cellWrites h := tied.cellWrites (le.cells h)
  tasks h := tied.tasks (le.tasks h)

/-- The three optional storage families must also be available after startup. -/
def RouteConfig.storesFor (more need : RouteConfig) : Bool :=
  (!need.stringWrites || more.stringWrites) && (!need.floats || more.floats) &&
    (!need.byteWrites || more.byteWrites)

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC

open Lean.Compiler.LCNF

/-- A reader may use the heap made by stronger initializers. Retain the
program's table facts and all blocks while forgetting unused object fields. -/
theorem BuiltMemory.restrictTo {need more : RouteNeeds} {codes : Name → Value}
    {program : CheckedProgram} {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {reserved : Block → Prop} {world : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (le : more.Extends need)
    (start : BuiltMemory more codes program warm reserved world state memory) :
    BuiltMemory need codes program warm reserved world state memory := by
  have held := start.1.tieHeld dispatcherIds
  refine ⟨TieHeld.heapHeld (projectionIds := dispatcherIds) (digits := world.digits) (entry := world) ?_
    start.1.reservedValid, start.2⟩
  exact ⟨held.relation, held.counts, held.tied.restrictTo le nofun⟩

/-- Project the invariants of a filled heap without changing its allocation,
its reference counts or any values visible to the reader. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.TieHeld.forReaderAt
    {need : RouteConfig} {ids : ProjectionHeaderClight.Identifiers}
    {codes : Name → Value} {reserved : Block → Prop} {strings : Prop} {ghost : MpzGhost}
    {entry world : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    {scalars writes floats bytes : Bool}
    (same : need.scalars = scalars)
    (checked : RouteConfig.storesFor
      ⟨{ RouteNeeds.filled scalars with stringWrites := writes, floats }, bytes⟩ need = true)
    (held : TieHeld ids reserved 0 (RouteTie
      ⟨{ RouteNeeds.filled scalars with stringWrites := writes, floats }, bytes⟩
        codes strings ghost entry) world state memory) :
    TieHeld ids reserved 0 (RouteTie need codes strings ghost entry) world state memory := by
  have enabled {n m : Bool} (h : (!n || m) = true) (on : n = true) : m = true := by
    simpa only [on, Bool.not_true, Bool.false_or] using h
  obtain ⟨⟨hs, hf⟩, hb⟩ := (Bool.and_eq_true _ _).mp checked |>.imp (Bool.and_eq_true _ _).mp id
  exact ⟨held.relation, held.counts, held.tied.restrictTo
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => same.symm.trans h,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, enabled hs, enabled hf, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
    (enabled hb)⟩

/-- The same projection for the closure-free initial heap. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.TieHeld.forReader
    {need : RouteConfig} {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {strings : Prop} {ghost : MpzGhost}
    {entry world : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    {scalars writes floats bytes : Bool}
    (same : need.scalars = scalars)
    (checked : RouteConfig.storesFor
      ⟨{ RouteNeeds.filled scalars with stringWrites := writes, floats }, bytes⟩ need = true)
    (held : TieHeld ids reserved 0 (RouteTie
      ⟨{ RouteNeeds.filled scalars with stringWrites := writes, floats }, bytes⟩
        noCode strings ghost entry) world state memory) :
    TieHeld ids reserved 0 (RouteTie need noCode strings ghost entry) world state memory :=
  held.forReaderAt same checked

/-- A reader can use a smaller part of a filled heap while all closures keep
their code pointers. The caller readiness proof comes from the complete heap. -/
theorem ReaderAtCodes.Ready.atFilled {after : ReaderAtCodes} {need : RouteConfig}
    {program : CheckedProgram} {context : Direct.Context}
    {ids : ProjectionHeaderClight.Identifiers}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (reader : after.Ready need program context ids cells)
    (scalars strings floats bytes : Bool)
    (same : need.scalars = scalars)
    (checked : RouteConfig.storesFor
      ⟨{ RouteNeeds.filled scalars with stringWrites := strings, floats }, bytes⟩ need = true) :
    after.Ready ⟨{ RouteNeeds.filled scalars with stringWrites := strings, floats }, bytes⟩
      program context ids cells := by
  intro codes atCodes value reserved entry world state memory typed caller held valid
  exact reader codes atCodes typed caller (held.forReaderAt same checked) valid

/-- A reader verified with fewer switches runs after initialization with the
same scalar layout. No body checks or hypotheses on the source run are added. -/
theorem AfterCells.FromTie.atFilled {after : AfterCells} {need : RouteConfig}
    {program : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (reader : after.FromTie need program ids cells)
    (scalars strings floats bytes : Bool)
    (same : need.scalars = scalars)
    (checked : RouteConfig.storesFor
      ⟨{ RouteNeeds.filled scalars with stringWrites := strings, floats }, bytes⟩ need = true) :
    after.FromTie ⟨{ RouteNeeds.filled scalars with stringWrites := strings, floats }, bytes⟩
      program ids cells := by
  intro value reserved entry world state memory typed held valid
  exact reader typed (held.forReader same checked) valid

/-- Even readers that never touch closures may reuse their original proof.
The full heap supplies caller readiness before the projection to the reader. -/
theorem RouteTablesModuleCallRefinesOver.atFilled {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {externs : Source.Model.Externs} {smallTags scalars : Bool}
    (refines : ∀ value : Name → SourceValue,
      (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) →
        RouteTablesModuleCallRefinesOver need base program ids members pointers cells
          value P function declaration code externs smallTags)
    (strings floats bytes : Bool)
    (same : need.scalars = scalars)
    (checked : RouteConfig.storesFor
      ⟨{ RouteNeeds.filled scalars with stringWrites := strings, floats }, bytes⟩ need = true) :
    (AfterCells.tables base program ids members pointers cells P function declaration code
      externs smallTags scalars).FromTie
        ⟨{ RouteNeeds.filled scalars with stringWrites := strings, floats }, bytes⟩
          program ids cells := by
  intro value reserved entry world state memory typed held valid
  refine ⟨fun on => held.tied.scalarHeap on, fun codes => ?_⟩
  exact (refines value typed codes).runsAfterWith same (held.caller rfl codes)
    (held.forReader same checked) valid

end CertiLean.EndToEnd
