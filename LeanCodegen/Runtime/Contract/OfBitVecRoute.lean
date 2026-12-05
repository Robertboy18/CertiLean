/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Contract.OfBitVec

/-!
# The `ofBitVec` externs on the call route

The call route joins the refinements of the functions that a body calls by `CallsRefine.or`
(Simulation/Concrete/Call/Module.lean). This module states the Clight1 `lean_uintN_of_nat_mk`, the
C function of `UInt8.ofBitVec`, …, `USize.ofBitVec` that a filtered unit defines
(`ToClight.ofBitVecUnitDefinitions`), in that form. The five widths come from one table: the kinds
`Contract.OfNat.kinds` through the map `Contract.OfBitVec.ofBitVecFunctions`, which every theorem
here quantifies over (`selected`, `ids`, `mk`), so no theorem has a copy per width.

* `Contract.OfBitVec.callsRefine_ofBitVec`: the `good := True` instance of
  `callsRefineAt_ofBitVec`, as a `CallsRefine` over `ofBitVecFunctions selected ids mk`.
* `Contract.OfBitVec.canonical_ne_ofBitVecName`: a module that declares no modeled extern
  (`Source.primNames`) declares no name whose canonical name is an `ofBitVec` extern.
* `Header.callsRefine_externLinks_ofBitVec`: the header-row and conversion links
  (`Header.callsRefine_externLinks`) joined with the `ofBitVec` functions of the selected kinds by
  `CallsRefine.or`, the map a call-route node of `lean_uintN_of_nat_mk` would link beside the
  links of `Header.ExternLink`.

Scope. Both refinements hold at a runtime that includes the adapted `lean_is_scalar`
(`IsScalarRuntimeLayer.Includes`) and the contracts of the registry at a ghost
(`ContractLayer.Includes`), not at every runtime interface: under `-DLEAN_COMPCERT`,
`lean_is_scalar` is an `EF_external` call (Simulation/Concrete/IsScalar.lean), so the scalar
test of `lean_dec` in `lean_uintN_of_nat_mk` steps only at such a runtime. The bridge's
`entry_runs_of_total` needs a total at every runtime, so a filtered total through these functions
needs an Entry form over a runtime family (such as `ContractLayer.extend runtime ghost` over every
`runtime` with the `lean_is_scalar` layer), which is not stated here. A call exists only on
the small domain `n < smallNatBound lean64` (`Source.Model.Prim.uintOfBitVec`); nothing is claimed
for a larger `n`. No `certify` route uses these theorems;
tests/LeanCodegenTest/Header/OfBitVecRoundTrip.lean instantiates them.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.OfNatClight
open LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfNat

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/--
**The `ofBitVec` externs refine on the call route (`CallsRefine`).** Under the premises of
`callsRefineAt_ofBitVec` but with no invariant (`good` is `True`, which every call keeps), the
typed calls of the modeled externs (`Source.Model.prim`) refine over
`ofBitVecFunctions selected ids mk` in the form the call route composes (`CallsRefine`): every
program with the slices `OfBitVecSlice` of the selected kinds, every runtime that includes the
adapted `lean_is_scalar` (`isScalar`) and the contracts at a ghost `ghost` (`contracts`), and every
module `P` that declares no `ofBitVec` extern. A call exists only on the small domain
`n < smallNatBound lean64` (`Source.Model.Prim.uintOfBitVec`), so the theorem says nothing about a
larger `n`.
-/
theorem callsRefine_ofBitVec {selected : Source.ScalarKind → Bool}
    {ids : Source.ScalarKind → Identifiers} {mk : Source.ScalarKind → MkIdentifiers}
    {decIds : CtorReleaseHeaderClight.Identifiers}
    (slices : ∀ kind : Source.ScalarKind, selected kind = true →
      OfBitVecSlice program kind (ids kind) (mk kind) decIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, ∀ kind : Source.ScalarKind,
      Source.canonical d.name ≠ kind.ofBitVecName) :
    CallsRefine program runtime projectionIds P (ofBitVecFunctions selected ids mk)
      Source.Model.prim := by
  intro name arguments state finalState result typed function mapped
  obtain ⟨reads, run⟩ := callsRefineAt_ofBitVec (good := fun _ _ _ => True) (projectionIds :=
    projectionIds) slices isScalar contracts (fun _ _ _ _ _ _ _ _ _ _ => trivial) undeclared
    name arguments state finalState result typed function mapped
  refine ⟨reads, fun reserved allocation memory argumentValues caller callerLocals callerTemps
    continuation temporary relation valid related casted => ?_⟩
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final, _,
      valueRelated, resultTyped⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation trivial valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
    valueRelated, resultTyped⟩

/-- A module whose declarations are no modeled extern (`Source.primNames`) declares no name whose
canonical name is the `ofBitVec` extern of a kind: that extern is a name of `Source.externNames`
(`Source.Model.ofBitVecNames_facts`), and a name with that canonical name is the extern itself or
another name of `Source.externNames` (`Source.eq_or_mem_of_canonical`). -/
theorem canonical_ne_ofBitVecName {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames) :
    ∀ d ∈ P, ∀ kind : Source.ScalarKind, Source.canonical d.name ≠ kind.ofBitVecName := by
  intro d member kind named
  apply undeclared d member
  rcases Source.eq_or_mem_of_canonical named with same | mem
  · rw [same]
    exact List.mem_append_left _
      (Source.Model.ofBitVecNames_facts _ (Source.ScalarKind.ofBitVecName_mem rfl)).1
  · exact List.mem_append_left _ mem

end LeanCodegen.CompCert.V318.Concrete.Runtime.Contract.OfBitVec

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.Header

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/-- **The modeled externs refine over header-row and conversion links joined with the `ofBitVec`
functions.** For the program `program` of a certificate `certified` with its literal header
`header`, a list `links` of `ExternLink`s, the slices `OfBitVecSlice` of the selected kinds in
`program`, a runtime that includes the adapted `lean_is_scalar` and the contracts at a ghost
`ghost`, and every module `P` that declares no modeled extern (`Source.primNames`), the modeled
externs (`Source.Model.prim`) refine (`CallsRefine`) over the lookup of `links` and, at every name
it does not map, the `ofBitVec` functions of the selected kinds
(`Contract.OfBitVec.ofBitVecFunctions`): `callsRefine_externLinks` and
`Contract.OfBitVec.callsRefine_ofBitVec` joined by `CallsRefine.or`. The scope is the runtime
premises of `callsRefine_ofBitVec` (not every runtime interface) and, for a call of
`UInt64.toNat`, `USize.toNat` or an `ofBitVec` extern, the small domain `n < smallNatBound
lean64` of the source step. -/
theorem callsRefine_externLinks_ofBitVec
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
    {runtime : Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, ExternLink link.1 link.2)
    {selected : Source.ScalarKind → Bool}
    {ids : Source.ScalarKind → OfNatClight.Identifiers}
    {mk : Source.ScalarKind → OfNatClight.MkIdentifiers}
    {decIds : CtorReleaseHeaderClight.Identifiers}
    (slices : ∀ kind : Source.ScalarKind, selected kind = true →
      Contract.OfBitVec.OfBitVecSlice program kind (ids kind) (mk kind) decIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames) :
    CallsRefine program runtime projectionIds P
      (fun name =>
        (links.lookup name).or (Contract.OfBitVec.ofBitVecFunctions selected ids mk name))
      Source.Model.prim :=
  (callsRefine_externLinks certified program checkedProgramInput header runtime projectionIds
    linked undeclared).or
    (Contract.OfBitVec.callsRefine_ofBitVec slices isScalar contracts
      (Contract.OfBitVec.canonical_ne_ofBitVecName undeclared))

end LeanCodegen.CompCert.V318.Concrete.Runtime.Header
