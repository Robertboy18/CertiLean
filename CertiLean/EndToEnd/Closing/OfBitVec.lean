/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closing
public import CertiLean.EndToEnd.Closing.Warm.Tables

import all CertiLean.EndToEnd.Config

/-!
# The `ofBitVec` conversions in the program of an input

The lowering adds the Clight1 `lean_uintN_of_nat_mk`, the C function of `UInt8.ofBitVec`, …,
`USize.ofBitVec`, to a file that declares it (`ToClight.ofBitVecUnitDefinitions`), at the
identifiers `lp64Identifiers` and `lp64MkIdentifiers`. Its body calls the external `lean_dec`,
which the header of every unfiltered input declares (`externalDec_mem`). `MkSlice.lp64` are the program facts
of a conversion in the program of an input, from the slice of its `lean_uintN_of_nat` and the lookup
of that function in the lowered file. `Closing.withConversions` joins a function map with the
conversions of selected kinds.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.OfNatClight
open CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat
open CertiLean.EndToEnd

/-- The identifiers of `lean_uintN_of_nat` of `kind` in a file of the LP64 lowering
(`ToClight.ofNatDefinitions`). -/
def lp64Identifiers (kind : Source.ScalarKind) : Identifiers :=
  identifiersOf (clightKind kind) (UIntHeaderClight.identifierOf LP64ClightContext.context)

/-- The identifiers of the body of `lean_uintN_of_nat_mk` of `kind` in a file of the LP64 lowering
(`ToClight.ofBitVecUnitDefinitions`). -/
def lp64MkIdentifiers (kind : Source.ScalarKind) : MkIdentifiers :=
  mkIdentifiersOf (clightKind kind) (UIntHeaderClight.identifierOf LP64ClightContext.context)

/-- Both headers declare the external `lean_dec` at the identifier that the body of a conversion
calls. -/
theorem lookup_externalDec (inline : Bool) (kind : Source.ScalarKind) :
    (Config.lp64WithFacts inline).header.definitions.lookup (lp64MkIdentifiers kind).dec =
      some (.function externalDec) := by
  cases inline <;> cases kind <;> kernel_rfl

/-- The external `lean_dec` is a definition of the program of every unfiltered input. -/
theorem externalDec_mem (input : Closing.Input) (unfiltered : input.filtered = false)
    (kind : Source.ScalarKind) :
    ((lp64MkIdentifiers kind).dec, .function externalDec) ∈ input.program.input.definitions := by
  have member := mem_of_lookup (lookup_externalDec input.inlineClosure kind)
  rw [← input.header_of_unfiltered unfiltered] at member
  exact input.programCertificate.headerDefinition_mem member

/-- **The program facts of a conversion in the program of an input**, at the identifiers of the LP64
lowering and the external `lean_dec` of the header, from the slice of the `lean_uintN_of_nat` of the
kind (`slice`) and the lookup of that function in the lowered file (`ofNatLookup`). -/
theorem MkSlice.lp64 {input : Closing.Input} (unfiltered : input.filtered = false)
    {kind : Source.ScalarKind}
    (slice : Contract.OfNat.Slice input.program (lp64Identifiers kind))
    (ofNatLookup :
      input.evaluation.lowered.definitions.lookup (lp64MkIdentifiers kind).ofNat =
        some (.function (.internal (clight1OfNatFunction (clightKind kind)
          NatComparison.objectPointer (lp64Identifiers kind))))) :
    MkSlice input.program kind (lp64Identifiers kind) (lp64MkIdentifiers kind) externalDec :=
  { slice with
    ofNatMember := Closing.Input.lowered_mem ofNatLookup (.inl rfl)
    decMember := externalDec_mem input unfiltered kind
    decType := by kernel_rfl
    ofNat_not_mem := by cases kind <;> decide +kernel
    dec_not_mem := by cases kind <;> decide +kernel
    argument_ne_result := by cases kind <;> decide +kernel }

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec

namespace CertiLean.EndToEnd.Closing

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- `functions` joined with the `ofBitVec` conversions of the kinds `selected` at the identifiers of
the LP64 lowering (`Contract.OfBitVec.lp64Identifiers`, `Contract.OfBitVec.lp64MkIdentifiers`),
without the names of the tables of closed terms (`withoutTables`). -/
def withConversions (functions : Name → Option Clight.Function)
    (selected : Source.ScalarKind → Bool) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Name → Option Clight.Function :=
  withoutTables (fun name => (functions name).or
    (Contract.OfBitVec.ofBitVecFunctions selected Contract.OfBitVec.lp64Identifiers
      Contract.OfBitVec.lp64MkIdentifiers name)) pointers cells

/-- `withConversions` maps no name of the tables. -/
theorem withConversions_unmapped (functions : Name → Option Clight.Function)
    (selected : Source.ScalarKind → Bool) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    tablesUnmapped (withConversions functions selected pointers cells) pointers cells = true :=
  withoutTables_unmapped _ _ _

end CertiLean.EndToEnd.Closing
