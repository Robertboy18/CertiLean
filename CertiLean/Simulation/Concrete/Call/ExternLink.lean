/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.UnsignedToNat

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Links of the header functions and of the `toNat` conversions

The line and callee routes link the Lean names that a body calls to the Clight functions that the
lowered file takes from `UIntHeaderClight.definitions`:

* `ExternLink name function`: `function` is the function of the table body of the header-row
  extern `name` over an injective naming (`HeaderLink`), or `name` is `UInt8.toNat`,
  `UInt16.toNat`, `UInt32.toNat` or an alias with the same C function and `function` is its table
  body over the naming `LP64ClightContext.sourceIdentifier` of the lowering
  (`Clight1Literal.uintToNatFunctions`), or `name` is `USize.toNat` or its alias `USize.toBitVec`
  and `function` is the header's `lean_usize_to_nat` over the LP64 identifiers
  (`Clight1Literal.usizeToNatFunctions`), or `name` is `UInt64.toNat` or its alias
  `UInt64.toBitVec` and `function` is the body of `lean_uint64_to_nat` over the LP64 identifiers
  (`Clight1Literal.uint64ToNatFunctions`).
* `ExternLink.mem_primNames`: a linked name is a modeled extern (`Source.primNames`).
* `callsRefine_externLinks`: for the program of a certificate with its literal header, at every
  runtime interface, the modeled externs refine over the lookup of a list of such links, for every
  module that declares no modeled extern: the header-row links by `callsRefine_rows`, the narrow
  conversions by `Clight1Literal.callsRefine_uintToNat`, `USize.toNat` by
  `Clight1Literal.callsRefine_usizeToNat` and `UInt64.toNat` by
  `Clight1Literal.callsRefine_uint64ToNat` (whose source steps carry the premise
  `n.toNat < smallNatBound lean64`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Header

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- `ExternLink name function`: `function` is linked to `name` as the function of the table body
of a header row (`HeaderLink`), as the table body of the narrow conversion whose canonical name
is that of `name` over the naming `LP64ClightContext.sourceIdentifier`
(`Clight1Literal.uintToNatFunctions`), as the header's `lean_usize_to_nat` when the canonical
name of `name` is `USize.toNat` (`Clight1Literal.usizeToNatFunctions`), or as the body of
`lean_uint64_to_nat` over the LP64 identifiers when the canonical name of `name` is
`UInt64.toNat` (`Clight1Literal.uint64ToNatFunctions`). -/
def ExternLink (name : Name) (function : Clight.Function) : Prop :=
  HeaderLink name function ∨
    Clight1Literal.uintToNatFunctions LP64ClightContext.sourceIdentifier name = some function ∨
    Clight1Literal.usizeToNatFunctions name = some function ∨
    Clight1Literal.uint64ToNatFunctions name = some function

/-- Every list of header-row links is a list of `ExternLink`s. -/
theorem externLinks_of_headerLinks {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, HeaderLink link.1 link.2) :
    ∀ link ∈ links, ExternLink link.1 link.2 :=
  fun link member => .inl (linked link member)

/-- The links of `(name, function) :: links` when `function` is linked to `name` and each link of
`links` holds. -/
theorem externLinks_cons {name : Name} {function : Clight.Function}
    {links : List (Name × Clight.Function)} (head : ExternLink name function)
    (tail : ∀ link ∈ links, ExternLink link.1 link.2) :
    ∀ link ∈ (name, function) :: links, ExternLink link.1 link.2 :=
  List.forall_mem_cons.2 ⟨head, tail⟩

/-- A name whose canonical name (`Source.canonical`) is a name of `Source.externNames` is a name
of `Source.externNames`. -/
theorem mem_externNames_of_canonical_mem {name : Name}
    (canonical : Source.canonical name ∈ Source.externNames) : name ∈ Source.externNames := by
  rcases Source.eq_or_mem_of_canonical (rfl : Source.canonical name = _) with same | extern
  · rw [same]
    exact canonical
  · exact extern

/-- A name whose canonical name is a narrow conversion is a name of `Source.externNames`. -/
theorem mem_externNames_of_narrowToNat {name : Name}
    (converted : Source.canonical name ∈ Source.Model.narrowToNatNames) :
    name ∈ Source.externNames :=
  mem_externNames_of_canonical_mem (Source.Model.narrowToNatNames_facts _ converted).1

attribute [local instance high] EmitC.Utf8.Name.bytesBEq in
/-- A name whose canonical name is `USize.toNat` is a name of `Source.externNames`. -/
theorem mem_externNames_of_usizeToNat {name : Name}
    (named : Source.canonical name = ``USize.toNat) : name ∈ Source.externNames :=
  mem_externNames_of_canonical_mem (by rw [named]; decide +kernel)

attribute [local instance high] EmitC.Utf8.Name.bytesBEq in
/-- A name whose canonical name is `UInt64.toNat` is a name of `Source.externNames`. -/
theorem mem_externNames_of_uint64ToNat {name : Name}
    (named : Source.canonical name = ``UInt64.toNat) : name ∈ Source.externNames :=
  mem_externNames_of_canonical_mem (by rw [named]; decide +kernel)

/-- A linked name is a modeled extern: a name with a header row, or a name of
`Source.externNames` whose canonical name is a narrow conversion, `USize.toNat` or
`UInt64.toNat`. -/
theorem ExternLink.mem_primNames {name : Name} {function : Clight.Function}
    (linked : ExternLink name function) : name ∈ Source.primNames := by
  rcases linked with ⟨_, _, found, -, -⟩ | found | found | found
  · exact List.mem_append_right _
      (List.mem_cons_of_mem _ (Source.rowOf?_mem (rowOf?_of_rowBodyOf? found)))
  · obtain ⟨kind, kindFound, -⟩ := Option.map_eq_some_iff.1 found
    exact List.mem_append_left _ (mem_externNames_of_narrowToNat
      (Source.ScalarKind.mem_narrowToNatNames
        (Clight1Literal.narrowToNat?_of_narrowToNatKind? kindFound)))
  · exact List.mem_append_left _ (mem_externNames_of_usizeToNat
      (Clight1Literal.canonical_of_usizeToNatFunctions found))
  · exact List.mem_append_left _ (mem_externNames_of_uint64ToNat
      (Clight1Literal.canonical_of_uint64ToNatFunctions found))

/-- **The modeled externs refine over a list of header-row and conversion links.** For the
program `program` of a certificate `certified` (`checkedProgramInput`) and its literal header
`header`, at every runtime interface and projection identifiers, for every list `links` of names
and Clight functions with `ExternLink` of each, and every module `P` that declares no modeled
extern (`Source.primNames`), the modeled externs (`Source.Model.prim`) refine (`CallsRefine`) over
the lookup of `links`: a header-row link by `callsRefine_rows` at the link alone, a narrow
conversion link by `Clight1Literal.callsRefine_uintToNat` at the naming
`LP64ClightContext.sourceIdentifier` (`LP64ClightContext.sourceIdentifier_injective`,
`Clight1Literal.sourceIdentifier_usizeToNat`), a `USize.toNat` link by
`Clight1Literal.callsRefine_usizeToNat` and a `UInt64.toNat` link by
`Clight1Literal.callsRefine_uint64ToNat`, whose source steps carry the premise
`n.toNat < smallNatBound lean64` on the word, so the theorem is silent about a call of
`USize.toNat` or `UInt64.toNat` on a word of `2 ^ 63` or more. -/
theorem callsRefine_externLinks
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames) :
    CallsRefine program runtime projectionIds P (fun name => links.lookup name)
      Source.Model.prim := by
  intro name arguments state finalState result call function mapped
  obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 mapped
  rcases linked (name, function) (List.mem_append_right before List.mem_cons_self) with
    row | found | found | found
  · have rows : ∀ d ∈ P, Source.rowOf? d.name = none := fun d member => by
      cases named : Source.rowOf? d.name with
      | none => rfl
      | some _ =>
        exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ (Source.rowOf?_mem named)))
          (undeclared d member)
    exact callsRefine_rows program runtime projectionIds (links := [(name, function)])
      (List.forall_mem_singleton.2 row) rows name arguments state finalState result call function
      List.lookup_cons_self
  · exact Clight1Literal.callsRefine_uintToNat certified program checkedProgramInput header
      runtime projectionIds LP64ClightContext.sourceIdentifier_injective
      (Clight1Literal.sourceIdentifier_usizeToNat header) rfl
      (fun d member converted =>
        undeclared d member (List.mem_append_left _ (mem_externNames_of_narrowToNat converted)))
      name arguments state finalState result call function found
  · exact Clight1Literal.callsRefine_usizeToNat certified program checkedProgramInput header
      runtime projectionIds
      (fun d member named =>
        undeclared d member (List.mem_append_left _ (mem_externNames_of_usizeToNat named)))
      name arguments state finalState result call function found
  · exact Clight1Literal.callsRefine_uint64ToNat header certified program checkedProgramInput
      runtime projectionIds
      (fun d member named =>
        undeclared d member (List.mem_append_left _ (mem_externNames_of_uint64ToNat named)))
      name arguments state finalState result call function found

end CertiLean.CompCert.V318.Concrete.Runtime.Header
