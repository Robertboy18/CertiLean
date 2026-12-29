/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the external declarations that a unit repeats from its header

A unit whose functions compare `Nat`s defines the adapted external `lean_is_scalar` with the
`Nat` comparison bodies (`NatCompareClight.definitionsIn`, `ToClight.natCompareBodies`), and the
header of `Config.lp64InlineClosure` declares the same external with the same signature.
`Program.assemble` keeps the header's declaration and drops the unit's
(`Program.withoutRepeatedDeclarations`, `Program.repeatsDeclaration`), so such a unit assembles
instead of failing with `duplicateGlobalIdentifier`.

* Run by the interpreter (`#guard`): against the header of `Config.lp64InlineClosure`, the `Nat`
  comparison block of the LP64 context loses exactly its first definition, `lean_is_scalar`;
  against the header of `Config.lp64`, which declares no `lean_is_scalar`, it keeps every
  definition. In both cases the names of the header and of the kept definitions are distinct.
* Run by the interpreter: the unit of a function with one `Option UInt32` parameter that calls a
  `Nat` comparison defines `lean_is_scalar`, and under `Config.lp64InlineClosure` it passes the
  globals tests of `globalsRejection?` and assembles; so does the unit of the comparison under
  `Config.lp64`, which `certilean` certifies.
* Run by the interpreter: when that unit's `lean_is_scalar` instead returns `boolType`, its
  declaration differs from the header's, so `Program.withoutRepeatedDeclarations` keeps it and
  `Program.assemble` rejects the unit with `duplicateGlobalIdentifier`.
* Run by the interpreter: `Program.HeaderBoundary.withoutDefined` keeps the whole header of
  `Config.lp64` for the unit of `natEq`, which defines no header declaration. With an internal
  `lean_dec` at the type of the header's external declaration added, that unit assembles against
  the header without the declarations it defines, and the program's one `lean_dec` is the
  internal one. With a `lean_dec` that returns `boolType` instead, the declaration stays and
  assembly fails with `duplicateGlobalIdentifier`. A copy of an internal definition of the
  header of `Config.lp64InlineClosure` added to the unit of `eqOfOption` fails the same way.
-/

namespace CertiLeanTest.Header.RepeatedDeclaration

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd

/-! ## The `Nat` comparison block against the two headers -/

/-- Whether, against the header of `cfg`, `Program.withoutRepeatedDeclarations` keeps the
definitions of the `Nat` comparison block of the context of `cfg` whose names `kept` selects, and
the names of the header and of the kept definitions are distinct; `false` when the header or the
block does not build. -/
def keepsNatBlock (cfg : Config) (kept : List Clight.Ident → List Clight.Ident) : Bool :=
  match cfg.header, NatCompareClight.definitionsIn cfg.context NatCompareClight.comparisons with
  | .ok header, .ok definitions =>
      let names := (Program.withoutRepeatedDeclarations header.definitions definitions).map Prod.fst
      names == kept (definitions.map Prod.fst) &&
        natNodupCheck ((header.definitions.map Prod.fst ++ names).map Clight.Positive.toNat)
  | _, _ => false

-- Against the header of `Config.lp64InlineClosure`, the block loses its `lean_is_scalar`.
#guard keepsNatBlock Config.lp64InlineClosure List.tail

-- Against the header of `Config.lp64`, the block keeps every definition.
#guard keepsNatBlock Config.lp64 id

/-! ## A unit under `Config.lp64InlineClosure` -/

/-- `a == b` on `Nat`. -/
@[noinline] def natEq (a b : Nat) : Bool := a == b

set_option compiler.extract_closed false in
/-- `natEq 3 200`, with an object parameter: K evaluates its unit, which defines the `Nat`
comparison bodies, under `Config.lp64InlineClosure`. -/
def eqOfOption (_ : Option UInt32) : Bool := natEq 3 200

certilean_record eqOfOption

/-- Whether the unit of the recording `record`, evaluated under `cfg`, defines `lean_is_scalar`,
passes the interpreter's globals tests (`globalsRejection?`) and assembles. -/
def assemblesWithIsScalar (cfg : Config) (object : Bool) (record : Recording) : Bool :=
  match cfg.header, Program.helperDefinitions cfg.context, evaluate cfg record,
      UIntHeaderClight.identifierIn cfg.context NatCompareClight.isScalarName with
  | .ok header, .ok _, .ok evaluation, .ok isScalar =>
      evaluation.lowered.definitions.any (·.1 == isScalar) &&
        (CertiLean.Tactic.Certify.globalsRejection? evaluation object `cfg).isNone &&
        match Program.assemble cfg.context header evaluation.lowered
            ⟨evaluation.lowered.stringGlobals, List.Perm.refl _⟩ cfg.main with
        | .ok _ => true
        | .error _ => false
  | _, _, _, _ => false

#guard assemblesWithIsScalar Config.lp64InlineClosure true eqOfOption.certified.record

/-- Whether the unit of the recording `record`, evaluated under `cfg` with its `lean_is_scalar`
declared with the result type `boolType`, keeps that declaration through
`Program.withoutRepeatedDeclarations` and fails to assemble with `duplicateGlobalIdentifier`. -/
def rejectsBoolIsScalar (cfg : Config) (record : Recording) : Bool :=
  match cfg.header, evaluate cfg record,
      UIntHeaderClight.identifierIn cfg.context NatCompareClight.isScalarName with
  | .ok header, .ok evaluation, .ok isScalar =>
      let lowered := { evaluation.lowered with
        definitions := evaluation.lowered.definitions.map fun entry =>
          match entry with
          | (name, .function (.external function arguments _ convention)) =>
              if name == isScalar then
                (name, .function (.external function arguments ScalarClight.boolType convention))
              else entry
          | _ => entry }
      (Program.withoutRepeatedDeclarations header.definitions lowered.definitions).any
          (·.1 == isScalar) &&
        match Program.assemble cfg.context header lowered
            ⟨lowered.stringGlobals, List.Perm.refl _⟩ cfg.main with
        | .error .duplicateGlobalIdentifier => true
        | _ => false
  | _, _, _ => false

#guard rejectsBoolIsScalar Config.lp64InlineClosure eqOfOption.certified.record

/-! ## A unit under `Config.lp64` -/

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natEq
#assert_axioms natEq.certified.refines natEq.certified.total_numbers

#guard assemblesWithIsScalar Config.lp64 false natEq.certified.record

/-! ## Header declarations that a unit defines -/

/-- Whether the header of `cfg` stays whole without the declarations that the unit of the
recording `record` under `cfg` defines (`Program.HeaderBoundary.withoutDefined`). -/
def keepsHeader (cfg : Config) (record : Recording) : Bool :=
  match cfg.header, evaluate cfg record with
  | .ok header, .ok evaluation =>
      (header.withoutDefined evaluation.lowered.definitions).definitions.length ==
          header.definitions.length &&
        (header.withoutDefined evaluation.lowered.definitions).publicInDefinitionOrder.length ==
          header.publicInDefinitionOrder.length
  | _, _ => false

#guard keepsHeader Config.lp64 natEq.certified.record

/-- An internal function for the header entry `entry` of an external function declaration: its
parameter types, the return type `result` gives from its own, its calling convention and the body
`skip`; `none` for every other entry. -/
def internalOf (result : Clight.CType → Clight.CType) (entry : Clight.Ident × Clight.GlobDef) :
    Option Clight.GlobDef :=
  match entry.2 with
  | .function (.external _ arguments returned convention) =>
      some (.function (.internal
        { returnType := result returned, callingConvention := convention,
          parameters := arguments.map (entry.1, ·), variables := [], temporaries := [],
          body := .skip }))
  | _ => none

/-- The unit of the recording `record` under `cfg`, with the definition that `define` makes of the
first header entry that `select` picks added to its lowered definitions, assembled against the
header without the declarations that the unit defines (`Program.HeaderBoundary.withoutDefined`):
`some true` when it assembles and the program has exactly one definition with the entry's
identifier, an internal function; `some false` when assembly fails with
`duplicateGlobalIdentifier`; `none` otherwise, also when the unit already names the entry. -/
def assemblesDefining (cfg : Config) (record : Recording)
    (select : Clight.Ident × Clight.GlobDef → Bool)
    (define : Clight.Ident × Clight.GlobDef → Option Clight.GlobDef) : Option Bool :=
  match cfg.header, evaluate cfg record with
  | .ok header, .ok evaluation =>
      match header.definitions.find? select with
      | none => none
      | some entry =>
          match define entry with
          | none => none
          | some definition =>
              if evaluation.lowered.definitions.any (·.1 == entry.1) then none
              else
                let lowered := { evaluation.lowered with
                  definitions := evaluation.lowered.definitions ++ [(entry.1, definition)] }
                match Program.assemble cfg.context (header.withoutDefined lowered.definitions)
                    lowered ⟨lowered.stringGlobals, List.Perm.refl _⟩ cfg.main with
                | .ok program =>
                    some ((program.definitions.filter (·.1 == entry.1)).length == 1 &&
                      program.definitions.any fun global =>
                        global.1 == entry.1 && global.2.isInternal)
                | .error .duplicateGlobalIdentifier => some false
                | .error _ => none
  | _, _ => none

/-- Whether the header entry `entry` has the identifier of `name` in the context of `cfg`. -/
def entryNamed (cfg : Config) (name : String) (entry : Clight.Ident × Clight.GlobDef) : Bool :=
  match UIntHeaderClight.identifierIn cfg.context name with
  | .ok identifier => entry.1 == identifier
  | .error _ => false

-- An internal `lean_dec` at the type of the header's declaration replaces it.
#guard assemblesDefining Config.lp64 natEq.certified.record (entryNamed Config.lp64 "lean_dec")
  (internalOf id) == some true

-- An internal `lean_dec` that returns `boolType` does not, and assembly fails.
#guard assemblesDefining Config.lp64 natEq.certified.record (entryNamed Config.lp64 "lean_dec")
  (internalOf fun _ => ScalarClight.boolType) == some false

-- A copy of an internal header definition does not replace it, and assembly fails.
#guard assemblesDefining Config.lp64InlineClosure eqOfOption.certified.record
  (·.2.isInternal) (fun entry => some entry.2) == some false

end CertiLeanTest.Header.RepeatedDeclaration
