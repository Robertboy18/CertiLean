/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Initial

/-!
# The counted claims from the initial memory with its statics

`EntryCountedInitialRuns` states the run of a counted claim from the initial memory of the
program and the empty source heap: the world of no statics. Its object arguments are addresses
with no object. Here the world is that of any table of ground statics: `GroundValueInitialWorld`
at the declarations `declarations`, the table `pointers` and the strings `strings`, whose source
heap holds the uncounted objects of the string and constructor statics of the table. The counted
claim `EntryCountedRefines` at any headroom gives the run from that world
(`EntryCountedRefines.staticInitialRuns`): the counts hold at every such world
(`GroundValueInitialWorld.countsReady`), and the world gives `AllocationStateRelation` and the
validity of the pointer blocks. So an object argument of these runs may be the address of a static
of the table, with the object, header and count that the world gives it.

At the empty table the statement is `EntryCountedInitialRuns`
(`entryCountedStaticInitialRuns_nil`), whose world every closing input has
(`Closing.Input.emptyInitialWorld`). A table that passes `Closing.Input.groundReadCheck` and
`Closing.Input.groundValueCheck` has its world at the initial memory
(`Closing.Input.groundValueInitialWorld`). The module claims have the same form
(`ModuleEntryCountedStaticInitialRunsWith`, `ModuleEntryCountedRefinesWith.staticInitialRuns`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- At the empty table of statics, with no declarations and no strings,
`EntryCountedStaticInitialRuns` is `EntryCountedInitialRuns`, the claim from the initial memory
and the empty source heap. -/
theorem entryCountedStaticInitialRuns_nil {program : CheckedProgram} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {globals : GlobalInfo} :
    EntryCountedStaticInitialRuns program function declaration code [] [] [] globals ↔
      EntryCountedInitialRuns program function declaration code globals :=
  Iff.rfl

/-- **A counted claim holds from the initial memory with the statics of any table.** From a world
`GroundValueInitialWorld` of the declarations `declarations`, the table `pointers` and the strings
`strings` at the initial memory of the program, `EntryCountedRefines` at any headroom gives
`EntryCountedStaticInitialRuns` at that table: the world gives `AllocationStateRelation` and the
validity of its pointer blocks, and its source heap of uncounted static objects is `CountsReady`
at the headroom (`GroundValueInitialWorld.countsReady`). With
`Closing.Input.groundValueInitialWorld` the world exists for every table that passes
`Closing.Input.groundReadCheck` and `Closing.Input.groundValueCheck`; at the empty table this is
`EntryCountedRefines.initialRuns` (`entryCountedStaticInitialRuns_nil`). -/
theorem EntryCountedRefines.staticInitialRuns {program : CheckedProgram}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {headroom : Nat} {globals : GlobalInfo} {declarations : List (Decl .impure)}
    {pointers : List (Name × Clight.Ident)} {strings : List (Name × String)}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects)
    (refines : EntryCountedRefines program function declaration code headroom globals) :
    EntryCountedStaticInitialRuns program function declaration code declarations pointers strings
      globals := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ := found
  refine ⟨memory, initialized, address, allocation, objects, world, ?_⟩
  intro arguments entryState result bodyState typed bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  exact refines arguments _ entryState result bodyState typed bound execution _ allocation memory
    argumentValues caller callerLocals callerTemps continuation temporary world.2.2.2.2.1
    (world.countsReady headroom) world.2.1 related casted

/-- At the empty table of statics, with no declarations and no strings,
`ModuleEntryCountedStaticInitialRunsWith` is `ModuleEntryCountedInitialRunsWith`, the module claim
from the initial memory and the empty source heap. -/
theorem moduleEntryCountedStaticInitialRunsWith_nil {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} :
    ModuleEntryCountedStaticInitialRunsWith program runtime projectionIds globals P function
        declaration code [] [] [] ↔
      ModuleEntryCountedInitialRunsWith program runtime projectionIds globals P function
        declaration code :=
  Iff.rfl

/-- **A module counted claim holds from the initial memory with the statics of any table.** From
a world `GroundValueInitialWorld` of the declarations `declarations`, the table `pointers` and the
strings `strings` at the initial memory of the program, `ModuleEntryCountedRefinesWith` at any
runtime, projection identifiers and headroom gives `ModuleEntryCountedStaticInitialRunsWith` at
that table: the world gives `AllocationStateRelation` at the projection identifiers
(`GroundValueInitialWorld.allocationStateRelation_ids`) and the validity of the pointer blocks, and
its source heap of uncounted static objects is `CountsReady` at the headroom
(`GroundValueInitialWorld.countsReady`). `ModuleEntryCountedRefinesAt` and
`ModuleEntryCountedRefines` are this claim at `GlobalInfo.ofDecls P` (and at the dispatcher) by
definition, so the theorem applies to them as it stands. -/
theorem ModuleEntryCountedRefinesWith.staticInitialRuns {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {headroom : Nat}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects)
    (refines : ModuleEntryCountedRefinesWith program runtime projectionIds globals P function
      declaration code headroom) :
    ModuleEntryCountedStaticInitialRunsWith program runtime projectionIds globals P function
      declaration code declarations pointers strings := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ := found
  refine ⟨memory, initialized, address, allocation, objects, world, ?_⟩
  intro arguments entryState result bodyState typed bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  exact refines arguments _ entryState result bodyState typed bound execution _ allocation memory
    argumentValues caller callerLocals callerTemps continuation temporary
    (world.allocationStateRelation_ids projectionIds) (world.countsReady headroom) world.2.1
    related casted

end CertiLean.EndToEnd
