/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.ArrayCheck

/-!
# The call table of the body validator

`BodyModule program functions` is the call table of a module that the body validator
(`BodyModule.validate`) reads: its call targets (`CallTarget`: a declaration name, its Clight
function in `functions`, its membership in the program and the distinct definition names of the
program), its ground statics and its once targets (`OnceTarget`), each named by position by the
witness of a body. `BodyModule.cells` is the table of once cells of the targets.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
`CallTarget program functions` is a call target of the module: a declaration name `name`, its
Clight function `function` in `functions`, and the definition of `function` as an internal
function under `identifier` in the assembled program, whose definition names are distinct.
-/
structure CallTarget (program : CheckedProgram) (functions : Name → Option Clight.Function) :
    Type where
  /-- The name of the declaration. -/
  name : Name
  /-- The identifier the program defines the function under. -/
  identifier : Clight.Ident
  /-- The Clight function of the declaration. -/
  function : Clight.Function
  /-- `functions` maps the declaration to its Clight function. -/
  functionLookup : functions name = some function
  /-- The program defines the function under `identifier`. -/
  member : (identifier, .function (.internal function)) ∈ program.input.definitions
  /-- The definition names of the assembled program are distinct. -/
  definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup

/-- The call target of a definition that the kernel finds by an association-list lookup, in a
program whose definition names are distinct. -/
def CallTarget.ofLookup {program : CheckedProgram} {functions : Name → Option Clight.Function}
    (name : Name) (identifier : Clight.Ident) (function : Clight.Function)
    (functionLookup : functions name = some function)
    (lookup :
      program.input.definitions.lookup identifier = some (.function (.internal function)))
    (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    CallTarget program functions where
  name := name
  identifier := identifier
  function := function
  functionLookup := functionLookup
  member := EndToEnd.mem_of_lookup lookup
  definitionNamesNodup := definitionNamesNodup

/-- The distinct definition names of a checked program assembled from the complete program
`certified`. -/
theorem definitionNamesNodup_of
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main)
    {program : CheckedProgram} (checkedProgramInput : program.input = certified.program) :
    (program.input.definitions.map Prod.fst).Nodup := by
  rw [checkedProgramInput]
  exact certified.definitionNamesNodup

/--
`OnceTarget program` is a once cell of the module: the closed term `name` of the IR type
`.const typeName []`, whose closed-term read is the once read `once` with the header identifiers
`ids`, its Surface C type `surface` and slot type `valueType`, and the identifiers `slot`, `cell`
and `init` of its global, once cell and initializer, with the facts of the program that the step of
a read of the cell uses (those of `BodyReadyWith.onceRead` that do not depend on the body).
-/
structure OnceTarget (program : CheckedProgram) : Type where
  /-- The closed term. -/
  name : Name
  /-- The name of its IR type. -/
  typeName : Name
  /-- The once read of that type. -/
  once : String
  /-- The identifiers of the once read and its cell layout. -/
  ids : OnceHeaderClight.Identifiers
  /-- The Surface C type of the IR type. -/
  surface : Surface.CType
  /-- The Clight type of the slot. -/
  valueType : Clight.CType
  /-- The identifiers of the global, the once cell and the initializer. -/
  slot : Clight.Ident
  cell : Clight.Ident
  init : Clight.Ident
  surfaceEmission : Direct.ofImpureType (.const typeName []) = .ok surface
  slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType
  readName : Direct.closedTermReadName (.const typeName []) = some once
  onceResolution : LP64ClightContext.context.identifier once = some ids.once
  cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers
  onceMember :
    (ids.once, .function (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))) ∈
      program.input.definitions
  separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup
  stateOffset :
    FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
      some (Offset.zero, .full)
  initDefined : init ∈ program.input.definitions.map Prod.fst

/-- The entry `(name, type, slot, cell)` of a once target in a table of once cells
(`CalleeBodyReadyWith`). -/
def OnceTarget.entry {program : CheckedProgram} (target : OnceTarget program) :
    Name × Expr × Clight.Ident × Clight.Ident :=
  (target.name, .const target.typeName [], target.slot, target.cell)

/--
`BodyModule program functions` is the call table of a module: `targets` lists the call targets,
which a call witness names by position, `statics` the ground statics that a `read` witness
reads, and `onces` the once cells that a `once` witness reads, by position.
-/
structure BodyModule (program : CheckedProgram) (functions : Name → Option Clight.Function) :
    Type where
  /-- The call targets, by position. -/
  targets : List (CallTarget program functions) := []
  /-- The ground statics: the name of each closed constant with the identifier of its pointer
  global. -/
  statics : List (Name × Clight.Ident) := []
  /-- The once cells, by position. -/
  onces : List (OnceTarget program) := []

/-- The table of once cells of a call table: the entries of its once targets. -/
def BodyModule.cells {program : CheckedProgram} {functions : Name → Option Clight.Function}
    (module : BodyModule program functions) : List (Name × Expr × Clight.Ident × Clight.Ident) :=
  module.onces.map OnceTarget.entry

/-- `BodyModule.ofTargets targets` is the call table of the call targets `targets`, with no ground
static. -/
def BodyModule.ofTargets {program : CheckedProgram} {functions : Name → Option Clight.Function}
    (targets : List (CallTarget program functions)) : BodyModule program functions :=
  { targets }

end CertiLean.CompCert.V318.Concrete.Runtime
