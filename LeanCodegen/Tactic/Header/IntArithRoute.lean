/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.IntArithRun
import LeanCodegen.Tactic.Kernel

/-!
# The calls of a selection of the binary `Int` arithmetic of `lean.h` on the contract route

The lowering defines the Clight1 bodies of the kinds of `IntArithClight.Kind` that a unit declares
and does not define, with the adapted `lean_is_scalar`, `lean_scalar_to_int64`,
`lean_int64_to_int` and the externals of the slow paths (`IntArithClight.definitionsIn`). This
module states what the contract route needs of a selection of the binary operations
(`IntArithClight.Operation`: `lean_int_add`, `lean_int_sub` and `lean_int_mul`), for every list
of operations:

* `lp64Identifiers`, `lp64Function` and `lp64ScalarToInt64Function`: the identifiers of
  `IntArithClight.identifiersIn` at `LP64ClightContext.context` (`identifiersIn_lp64`), the
  Clight1 body of each operation over them and the lowered `lean_scalar_to_int64`
  (`scalarToInt64Definitions_lp64`); `kindDefinitions_lp64` states that the lowered slow path is
  the external of the contract `Contract.IntArith.family.entry (.big (contractOp operation))`.
* `Slice`: the program facts of the Clight1 body of an operation, with `Slice.unboxCall` (either
  header's `lean_unbox`, `Unbox.UnboxCall`) and `Slice.returnsApply`, the premise `returns` of
  `callsRefineAt_prim` (`IntArithBig.intBinary_callReturn`).
* `extend`: a runtime with the contracts of `Contract.IntArith.family` (the slow paths
  `lean_int_big_*` and `lean_big_int64_to_int`) at a ghost added as external calls, and
  `includesOf_extend`: the extended runtime includes those contracts.
* `selectedFunctions`: the map of the source names of a list of operations to their Clight1
  bodies at the LP64 identifiers.
* `callsRefineAt_selected`: in every program with the slice of each selected operation, at every
  runtime with the adapted `lean_is_scalar`, the contracts of the layer and the contracts of
  `Contract.IntArith.family` at the route ghost `MpzGhost.withWord entry entryHeap`, the typed
  calls of the modeled externs refine over `selectedFunctions selected` under the route invariant
  `MpzTied (MpzGhost.withWord entry entryHeap) entry`, for every module that declares no source
  name of a selected operation: `callsRefineAt_prim` at `Slice.returnsApply` for each operation,
  joined by `CallsRefineAt.or`.

`lean_int_neg` (`IntArithClight.Kind.neg`) has no contract of its slow path in
`Contract.IntArith`, so no selection takes it.
-/

namespace LeanCodegen.Tactic.Header.IntArithRun

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.IntArithClight (Operation clight1IntBinaryFunction)
open LeanCodegen.Tactic.Header.IntArithBig

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-! ## The LP64 slice -/

/-- The identifiers of the `Int` arithmetic in `LP64ClightContext.context`
(`IntArithClight.identifiersIn`, `identifiersIn_lp64`). -/
def lp64Identifiers : IntArithClight.Identifiers where
  isScalar := LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName
  scalarToInt64 := LP64ClightContext.sourceIdentifier NatCompareClight.scalarToInt64Name
  int64ToInt := LP64ClightContext.sourceIdentifier IntArithClight.int64ToIntName
  box := LP64ClightContext.sourceIdentifier "lean_box"
  bigInt64ToInt := LP64ClightContext.sourceIdentifier IntArithClight.bigInt64ToIntName
  value := LP64ClightContext.sourceIdentifier "n"
  argument := LP64ClightContext.sourceIdentifier "a"
  first := LP64ClightContext.sourceIdentifier "a1"
  second := LP64ClightContext.sourceIdentifier "a2"
  boxTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_box"
  bigTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_big"
  minimumTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_minimum"
  bothTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_both"
  maximumTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_maximum"
  firstLongTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_first_long"
  secondLongTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_second_long"
  resultTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_result"
  callTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_call"
  firstScalarTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_first_scalar"
  scalarsTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_scalars"
  secondScalarTemporary :=
    LP64ClightContext.sourceIdentifier "lean_header_temporary_second_scalar"

/-- The lowering's identifiers of the `Int` arithmetic at `LP64ClightContext.context` are
`lp64Identifiers`. -/
theorem identifiersIn_lp64 :
    IntArithClight.identifiersIn LP64ClightContext.context = .ok lp64Identifiers := by
  kernel_rfl

/-- The identifier of the slow path of `operation` in `LP64ClightContext.context`. -/
def lp64Big (operation : Operation) : Clight.Ident :=
  LP64ClightContext.sourceIdentifier (IntArithClight.Kind.binary operation).bigName

/-- The Clight1 function of `operation` at the LP64 identifiers. -/
def lp64Function (operation : Operation) : Clight.Function :=
  clight1IntBinaryFunction operation Contract.NatComparison.objectPointer lp64Identifiers
    (lp64Big operation)

/-- The Clight1 `lean_scalar_to_int64` of the LP64 lowering: `clight1ScalarToIntFunction` at
`int64_t` over the identifiers of `lean_unbox`, of its parameter `a` and of its temporary. -/
def lp64ScalarToInt64Function : Clight.Function :=
  NatCompareClight.clight1ScalarToIntFunction Contract.NatComparison.objectPointer
    (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName)
    (LP64ClightContext.sourceIdentifier "a")
    (LP64ClightContext.sourceIdentifier UIntHeaderClight.temporaryName)
    ScalarClight.signedLongType

/-- At `LP64ClightContext.context`, the definitions of the binary kind of `operation` are the
external of the contract of its slow path, `RuntimeHeaderClight.externalFundef` of the spec of
`Contract.IntArith.family.entry (.big (contractOp operation))`, at `lp64Big operation`, and the
Clight1 function `lp64Function operation` at the identifier of its symbol. -/
theorem kindDefinitions_lp64 (operation : Operation) :
    IntArithClight.kindDefinitions LP64ClightContext.context lp64Identifiers (.binary operation) =
      .ok [(lp64Big operation, .function
          (RuntimeHeaderClight.externalFundef LP64ClightContext.context
            (Contract.IntArith.family.entry (.big (contractOp operation))).spec)),
        (LP64ClightContext.sourceIdentifier (IntArithClight.Kind.binary operation).symbol,
          .function (.internal (lp64Function operation)))] := by
  cases operation <;> kernel_rfl

/-- At `LP64ClightContext.context`, the lowered `lean_scalar_to_int64` is
`lp64ScalarToInt64Function` at `lp64Identifiers.scalarToInt64`. -/
theorem scalarToInt64Definitions_lp64 :
    IntArithClight.scalarToInt64Definitions LP64ClightContext.context true =
      .ok [(lp64Identifiers.scalarToInt64, .function (.internal lp64ScalarToInt64Function))] := by
  kernel_rfl

/-- The program facts of the Clight1 body of `operation` at the LP64 identifiers
(`lp64Function`): distinct definition names; the adapted external `lean_is_scalar`; the lowered
`lean_scalar_to_int64` (`lp64ScalarToInt64Function`); the header's `lean_unbox`, the external of
`Contract.unboxEntry` or the Clight1 body of the inline header (`NatArithRun.unboxDefinition`);
the Clight1 `lean_int64_to_int`; the header's `lean_box` (the Clight1 body over
`NatArithRun.lp64InitializationIds`); the external `lean_big_int64_to_int` of the contract
`Contract.IntArith.family.entry .int64ToInt`; and the external `lean_int_big_add`,
`lean_int_big_sub` or `lean_int_big_mul` of the contract of the slow path of `operation`. -/
structure Slice (program : CheckedProgram) (operation : Operation) : Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  isScalarMember :
    (lp64Identifiers.isScalar,
        .function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)) ∈
      program.input.definitions
  scalarToInt64Member :
    (lp64Identifiers.scalarToInt64, .function (.internal lp64ScalarToInt64Function)) ∈
      program.input.definitions
  unboxMember : ∃ inline,
    (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName,
        NatArithRun.unboxDefinition inline) ∈ program.input.definitions
  int64ToIntMember :
    (lp64Identifiers.int64ToInt, .function (.internal
        (IntArithClight.clight1Int64ToIntFunction Contract.NatComparison.objectPointer
          lp64Identifiers))) ∈
      program.input.definitions
  boxMember :
    (lp64Identifiers.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
          NatArithRun.lp64InitializationIds))) ∈
      program.input.definitions
  bigInt64ToIntMember :
    (lp64Identifiers.bigInt64ToInt, .function
        (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (Contract.IntArith.family.entry .int64ToInt).spec)) ∈
      program.input.definitions
  bigMember :
    (lp64Big operation, .function
        (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (Contract.IntArith.family.entry (.big (contractOp operation))).spec)) ∈
      program.input.definitions

/-- The call of `lean_unbox` in the lowered `lean_scalar_to_int64`, in every program with the
slice of an operation, at every runtime that includes the contracts of the layer: the external of
`Contract.unboxEntry` (`Unbox.UnboxCall.external`) or the Clight1 body of the inline header
(`Unbox.UnboxCall.internal`), as the slice defines it. -/
theorem Slice.unboxCall {operation : Operation} (slice : Slice program operation)
    {ghost : MpzGhost} (layer : ContractLayer.Includes runtime ghost) :
    Unbox.UnboxCall program runtime lp64ScalarToInt64Function
      (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName)
      (InlineHeaderClight.objectPointerType Program.GeneratedMainInlineHeader.identifiers) := by
  obtain ⟨inline, member⟩ := slice.unboxMember
  cases inline
  · exact .external ⟨slice.namesNodup, member, by decide +kernel⟩ layer
  · exact .internal (headerIds := Program.GeneratedMainInlineHeader.identifiers) rfl
      ⟨slice.namesNodup, member, by decide +kernel⟩

/-- **The premise `returns` from the program facts.** In every program with the slice of
`operation` (`Slice`), at every runtime that includes the adapted `lean_is_scalar`, the contracts
of the layer (the header's `lean_unbox`) and the contracts of `Contract.IntArith.family` at a
ghost with the frame law, the Clight1 body of `operation` at the LP64 identifiers returns
`operation.apply a b` on every pair of `Int`s that the ghost reads (`ReturnsApply`):
`IntArithBig.intBinary_callReturn` with the call of `lean_unbox` of `Slice.unboxCall`. -/
theorem Slice.returnsApply {operation : Operation} (slice : Slice program operation)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) :
    ReturnsApply program runtime ghost operation (lp64Function operation) := by
  cases operation <;>
  exact fun _ _ _ _ memory reads =>
    intBinary_callReturn (ids := lp64Identifiers)
      (headerIds := Program.GeneratedMainInlineHeader.identifiers) _
      NatArithRun.lp64InitializationIds (by decide +kernel) (by decide +kernel)
      ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
      ⟨slice.namesNodup, slice.scalarToInt64Member, by decide +kernel⟩
      (slice.unboxCall layer)
      ⟨slice.namesNodup, slice.int64ToIntMember, by decide +kernel⟩
      ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩
      ⟨slice.namesNodup, slice.bigInt64ToIntMember, by decide +kernel⟩
      ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩ rfl
      isScalar contracts framed memory reads

/-! ## The route -/

/-- The runtime `base` with the contracts of `Contract.IntArith.family` at `ghost` added as
external calls (`ContractLayer.Call`). -/
def extend (base : Concrete.Runtime.Interface) (ghost : MpzGhost) :
    Concrete.Runtime.Interface :=
  externalUnion base (ContractLayer.Call Contract.IntArith.family.entries ghost base)

/-- The extended runtime includes the contracts of `Contract.IntArith.family` at the ghost. -/
theorem includesOf_extend (base : Concrete.Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf Contract.IntArith.family.entries (extend base ghost) ghost :=
  ⟨fun call => by
    cases call with
    | entry member external_eq trace_eq rule =>
        exact Or.inr (.entry member external_eq trace_eq rule)⟩

/-- The Clight1 functions of the operations `selected` at the LP64 identifiers: a name whose
canonical name is the source name of the extern of an operation of `selected` maps to the
Clight1 body of the first such operation (`functions operation (lp64Function operation)`), and no
other name maps to a function. -/
def selectedFunctions : List Operation → Lean.Name → Option Clight.Function
  | [] => fun _ => none
  | operation :: rest => fun name =>
      (functions operation (lp64Function operation) name).or (selectedFunctions rest name)

/--
**The calls of a selection refine on the contract route.** For every list `selected` of
operations, in every program with the slice of each operation of `selected` (`sliced`), at every
runtime that includes the adapted `lean_is_scalar` (`isScalar`), the contracts of the layer
(`layer`, the header's `lean_unbox`) and the contracts of `Contract.IntArith.family`
(`contracts`) at the route ghost `MpzGhost.withWord entry entryHeap`, and for every module `P`
that declares no name whose canonical name is the source name of the extern of an operation of
`selected` (`undeclared`), the typed calls of the modeled externs (`Source.Model.prim`) refine
over `selectedFunctions selected` under `MpzTied (MpzGhost.withWord entry entryHeap) entry`
(`CallsRefineAt`).
-/
theorem callsRefineAt_selected {entry : BlockAllocation} {entryHeap : LeanCodegen.Runtime.Heap}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime (MpzGhost.withWord entry entryHeap))
    (contracts :
      ContractLayer.IncludesOf Contract.IntArith.family.entries runtime
        (MpzGhost.withWord entry entryHeap)) :
    ∀ {selected : List Operation},
      (∀ operation ∈ selected, Slice program operation) →
      (∀ d ∈ P, ∀ operation ∈ selected,
        Source.canonical d.name ≠ (contractOp operation).source) →
      CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
        projectionIds P (selectedFunctions selected) Source.Model.prim
  | [], _, _ => by
    intro _ _ _ _ _ _ _ mapped
    exact absurd mapped (by simp [selectedFunctions])
  | operation :: _, sliced, undeclared =>
    CallsRefineAt.or
      (callsRefineAt_prim
        ((sliced operation List.mem_cons_self).returnsApply isScalar layer contracts
          (MpzGhost.withWord_framed entry entryHeap))
        fun d member => undeclared d member operation List.mem_cons_self)
      (callsRefineAt_selected isScalar layer contracts
        (fun other member => sliced other (List.mem_cons_of_mem _ member))
        fun d member other selected =>
          undeclared d member other (List.mem_cons_of_mem _ selected))

end LeanCodegen.Tactic.Header.IntArithRun
