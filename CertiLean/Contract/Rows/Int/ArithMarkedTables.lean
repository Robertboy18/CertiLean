/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Marked.Warm
public import CertiLean.Contract.Rows.Int.ArithDropsTables

/-!
# The contract module route with the `Int` arithmetic and both tables, at marked call positions

The contract module route with checked drops, the `Int` arithmetic of `lean.h` and both tables
(`CertiLean.Contract.Rows.Int.ArithDropsTables`) asks every `let` of the module to evaluate to a
big number at the locals that a body drops or passes to a call of the module
(`warmBigLetsModule`), so every argument of a member must be a big number. This file gives the
same claim at a marking of the call positions (`CertiLean.Contract.Marked.Warm`): only the
arguments at the parameters that a body drops or passes to a call at a marked position must be big
numbers, and a body may drop the result of a call of a member whose results are big numbers.

* `EndToEnd.CountedMarkedIntArithTablesModuleCallRefines` and
  `EndToEnd.HeaderCountedMarkedIntArithTablesModuleCallRefines`: the claims at `dispatcher program`
  and at the inline-closure header;
* `Closing.Input.CalleeEntryReady.countedMarkedIntArithTablesModuleCallRefines_linked`
  (`CertiLean.Contract.Rows.Int.ArithDropsTables`): every member of a module that passes
  `markedWarmModule` at the names of the tables refines from the calls of
  `countedBigArgumentsAt`, at every base runtime with a `lean_is_scalar` layer and all projection
  identifiers. It holds for every program.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- `CountedDropsIntArithTablesModuleCallRefines` from the calls of `countedBigArgumentsAt P marks`
(`CountedDropsWarmModuleCallRefinesOn`): the arguments are big numbers at the parameters that the
body of the declaration of `P` named `declaration.name` drops or passes to a call at a position
that `marks` gives; every other argument is any value. -/
def CountedMarkedIntArithTablesModuleCallRefines (marks : Name → Option (List Nat))
    (program : CheckedProgram) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsWarmModuleCallRefinesOn (countedBigArgumentsAt P marks)
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
    (IntArithRun.extend (dispatcher program)) MpzGhost.withMalloc program dispatcherIds
    (Closing.TablesWarm members program.input pointers cells value) P function declaration code

/-- `HeaderCountedDropsIntArithTablesModuleCallRefines` from the calls of
`countedBigArgumentsAt P marks`: the same as `CountedMarkedIntArithTablesModuleCallRefines` at the
inline-closure header, the base runtime `IntArithRun.extend` of the data runtime layers over
`dispatcherBase` at the generated-main projection identifiers. -/
def HeaderCountedMarkedIntArithTablesModuleCallRefines (marks : Name → Option (List Nat))
    (program : CheckedProgram) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsWarmModuleCallRefinesOn (countedBigArgumentsAt P marks)
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
    (IntArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))
    MpzGhost.withMalloc program Program.GeneratedMainInlineHeader.identifiers.projection
    (Closing.TablesWarm members program.input pointers cells value) P function declaration code

end CertiLean.EndToEnd
