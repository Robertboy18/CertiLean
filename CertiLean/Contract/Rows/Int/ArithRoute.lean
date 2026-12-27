/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Kernel.Evaluation
public import CertiLean.Contract.Rows.Int.ArithRun

/-!
# The calls of a selection of the `Int` arithmetic of `lean.h` on the contract route

The lowering defines the Clight1 bodies of the kinds of `IntArithClight.Kind` that a unit declares
and does not define, with the adapted `lean_is_scalar`, `lean_scalar_to_int64`,
`lean_int64_to_int`, `lean_scalar_to_int` for the division functions and the externals of the
slow paths (`IntArithClight.definitionsIn`). This module states what the contract route needs of
a selection of the kinds (`lean_int_neg`, `lean_int_add`, `lean_int_sub`, `lean_int_mul` and the
quotients `lean_int_div` and `lean_int_ediv`), for every list of kinds:

* `lp64Identifiers`, `lp64Function`, `lp64ScalarToInt64Function` and `lp64ScalarToIntFunction`:
  the identifiers of `IntArithClight.identifiersIn` at `LP64ClightContext.context`
  (`identifiersIn_lp64`), the Clight1 body of each kind over them and the division identifiers
  `IntArithClight.divisionIdentifiersOf LP64ClightContext.context`, the lowered
  `lean_scalar_to_int64` (`scalarToInt64Definitions_lp64`) and the lowered `lean_scalar_to_int`;
  `kindDefinitions_lp64` states that the lowered slow path is the external of the contract
  `Contract.IntArith.family.entry (slow kind)`.
* `SliceCore`: the program facts of the Clight1 body of a kind, with `SliceCore.unboxCall`
  (either header's `lean_unbox`, `Unbox.UnboxCall`) and, for the division functions,
  `divisionNames_nodup` and `SliceCore.divisionTargets` (`IntArithBig.DivisionTargets`).
* `Slice`: `SliceCore` at a kind whose calls build their results (`IntArithClight.Kind.builds`),
  with `Slice.returnsEval`, the premise `returns` of `callsRefineAt_prim`
  (`IntArithBig.intNeg_callReturn`, `IntArithBig.intBinary_callReturn`,
  `IntArithBig.DivisionTargets.callReturn`).
* `extend`: a runtime with the contracts of `Contract.IntArith.family` (the slow paths
  `lean_int_big_*` and `lean_big_int64_to_int`) at a ghost added as external calls, and
  `includesOf_extend`: the extended runtime includes those contracts.
* `selectedFunctions`: the map of the source names of a list of kinds to their Clight1 bodies at
  the LP64 identifiers.
* `callsRefineAt_selected`: in every program with the slice of each selected kind, at every
  runtime with the adapted `lean_is_scalar`, the contracts of the layer and the contracts of
  `Contract.IntArith.family` at the route ghost `MpzGhost.withWord entry entryHeap`, the typed
  calls of the modeled externs refine over `selectedFunctions selected` under the route invariant
  `MpzTied (MpzGhost.withWord entry entryHeap) entry`, for every module that declares no source
  name of a selected kind: `callsRefineAt_prim` at `Slice.returnsEval` for each kind, joined by
  `NatArithRun.callsRefineAt_selectedMap`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.IntArithRun

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.IntArithClight (Kind)
open CertiLean.Tactic.Header.IntArithBig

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

/-- The identifier of the slow path of `kind` in `LP64ClightContext.context`. -/
def lp64Big (kind : Kind) : Clight.Ident :=
  LP64ClightContext.sourceIdentifier kind.bigName

/-- The Clight1 function of `kind` at the LP64 identifiers. -/
def lp64Function (kind : Kind) : Clight.Function :=
  kind.function Contract.NatComparison.objectPointer lp64Identifiers
    (IntArithClight.divisionIdentifiersOf LP64ClightContext.context) (lp64Big kind)

/-- The Clight1 `lean_scalar_to_int64` of the LP64 lowering: `clight1ScalarToIntFunction` at
`int64_t` over the identifiers of `lean_unbox`, of its parameter `a` and of its temporary. -/
def lp64ScalarToInt64Function : Clight.Function :=
  NatCompareClight.clight1ScalarToIntFunction Contract.NatComparison.objectPointer
    (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName)
    (LP64ClightContext.sourceIdentifier "a")
    (LP64ClightContext.sourceIdentifier UIntHeaderClight.temporaryName)
    ScalarClight.signedLongType

/-- The Clight1 `lean_scalar_to_int` of the LP64 lowering: `clight1ScalarToIntFunction` at `int`
over the identifiers of `lean_unbox`, of its parameter `a1` and of its temporary, as
`IntArithClight.definitionsIn` and `NatCompareClight.scalarToIntDefinitions` define it. -/
def lp64ScalarToIntFunction : Clight.Function :=
  NatCompareClight.clight1ScalarToIntFunction Contract.NatComparison.objectPointer
    (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName)
    (LP64ClightContext.sourceIdentifier NatCompareClight.firstName)
    (LP64ClightContext.sourceIdentifier NatCompareClight.callTemporaryName)

/-- At `LP64ClightContext.context`, the definitions of `kind` are the external of the contract of
its slow path, `RuntimeHeaderClight.externalFundef` of the spec of
`Contract.IntArith.family.entry (slow kind)`, at `lp64Big kind`, and the Clight1 function
`lp64Function kind` at the identifier of its symbol. -/
theorem kindDefinitions_lp64 (kind : Kind) :
    IntArithClight.kindDefinitions LP64ClightContext.context lp64Identifiers kind =
      .ok [(lp64Big kind, .function
          (RuntimeHeaderClight.externalFundef LP64ClightContext.context
            (Contract.IntArith.family.entry (slow kind)).spec)),
        (LP64ClightContext.sourceIdentifier kind.symbol,
          .function (.internal (lp64Function kind)))] := by
  rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> kernel_rfl

/-- At `LP64ClightContext.context`, the lowered `lean_scalar_to_int64` is
`lp64ScalarToInt64Function` at `lp64Identifiers.scalarToInt64`. -/
theorem scalarToInt64Definitions_lp64 :
    IntArithClight.scalarToInt64Definitions LP64ClightContext.context true =
      .ok [(lp64Identifiers.scalarToInt64, .function (.internal lp64ScalarToInt64Function))] := by
  kernel_rfl

/-- The program facts of the Clight1 body of `kind` at the LP64 identifiers
(`lp64Function`): distinct definition names; the adapted external `lean_is_scalar`; the lowered
`lean_scalar_to_int64` (`lp64ScalarToInt64Function`); the header's `lean_unbox`, the external of
`Contract.unboxEntry` or the Clight1 body of the inline header (`NatArithRun.unboxDefinition`);
the Clight1 `lean_int64_to_int`; the header's `lean_box` (the Clight1 body over
`NatArithRun.lp64InitializationIds`); the external `lean_big_int64_to_int` of the contract
`Contract.IntArith.family.entry .int64ToInt`; and the external `lean_int_big_neg`,
`lean_int_big_add`, `lean_int_big_sub`, `lean_int_big_mul`, ... of the contract of the slow path of
`kind` (`slow kind`); and the lowered `lean_scalar_to_int` (`lp64ScalarToIntFunction`) when the
function of `kind` calls it (`IntArithClight.Kind.callsScalarToInt`). It holds for the remainders
as well. -/
structure SliceCore (program : CheckedProgram) (kind : Kind) : Prop where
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
    (lp64Big kind, .function
        (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (Contract.IntArith.family.entry (slow kind)).spec)) ∈
      program.input.definitions
  scalarToIntMember : kind.callsScalarToInt = true →
    ((IntArithClight.divisionIdentifiersOf LP64ClightContext.context).scalarToInt,
        .function (.internal lp64ScalarToIntFunction)) ∈ program.input.definitions

/-- The program facts of the Clight1 body of `kind` (`SliceCore`) for a kind every call of whose
function builds its result (`IntArithClight.Kind.builds`: not a remainder). -/
structure Slice (program : CheckedProgram) (kind : Kind) : Prop extends
    SliceCore program kind where
  builds : kind.builds = true

/-- The call of `lean_unbox` in every function that names no parameter or local variable
`lean_unbox` (`absent`: the lowered `lean_scalar_to_int64` and `lean_scalar_to_int`), in every
program with the slice of a kind, at every runtime that includes the contracts of the layer: the
external of `Contract.unboxEntry` (`Unbox.UnboxCall.external`) or the Clight1 body of the inline
header (`Unbox.UnboxCall.internal`), as the slice defines it (`NatArithRun.unboxCall_of_member`). -/
theorem SliceCore.unboxCall {kind : Kind} (slice : SliceCore program kind)
    {ghost : MpzGhost} (layer : ContractLayer.Includes runtime ghost) {function : Clight.Function}
    (absent : LP64ClightContext.sourceIdentifier NatCompareClight.unboxName ∉
      (function.parameters ++ function.variables).map Prod.fst) :
    Unbox.UnboxCall program runtime function
      (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName)
      (InlineHeaderClight.objectPointerType Program.GeneratedMainInlineHeader.identifiers) :=
  NatArithRun.unboxCall_of_member slice.namesNodup slice.unboxMember layer absent

/-- The variable names of the Clight1 body of each division function at the LP64 identifiers
have no duplicates. -/
theorem divisionNames_nodup (op : IntArithClight.Division) :
    (lp64Identifiers.first :: lp64Identifiers.second ::
      (op.variables (IntArithClight.divisionIdentifiersOf LP64ClightContext.context)).map
        Prod.fst).Nodup := by
  cases op <;> decide +kernel

/-- The call targets of a division function (`IntArithBig.DivisionTargets`) in every program with
its program facts (`SliceCore`), at every runtime that includes the contracts of the layer (the
header's `lean_unbox`, `SliceCore.unboxCall`), for the quotients and the remainders: the reader of
a quotient is `lean_scalar_to_int` over the parameter `a1` and the call temporary, that of a
remainder `lean_scalar_to_int64` over the parameter `a` and the temporary of the header
(`lp64ScalarToIntFunction`, `lp64ScalarToInt64Function`). -/
theorem SliceCore.divisionTargets {op : IntArithClight.Division}
    (slice : SliceCore program (.division op)) {ghost : MpzGhost}
    (layer : ContractLayer.Includes runtime ghost) :
    DivisionTargets program runtime op lp64Identifiers
      (IntArithClight.divisionIdentifiersOf LP64ClightContext.context)
      Program.GeneratedMainInlineHeader.identifiers (lp64Big (.division op))
      (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName)
      (LP64ClightContext.sourceIdentifier
        (if op.quotient then NatCompareClight.firstName else "a"))
      (LP64ClightContext.sourceIdentifier (if op.quotient then NatCompareClight.callTemporaryName
        else UIntHeaderClight.temporaryName))
      NatArithRun.lp64InitializationIds := by
  cases op <;>
  exact ⟨⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩,
    ⟨slice.namesNodup,
      by first | exact slice.scalarToIntMember rfl | exact slice.scalarToInt64Member,
      by decide +kernel⟩,
    slice.unboxCall layer (by decide +kernel),
    ⟨slice.namesNodup, slice.int64ToIntMember, by decide +kernel⟩,
    ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩,
    fun _ => ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩, rfl,
    ⟨slice.namesNodup, slice.bigInt64ToIntMember, by decide +kernel⟩,
    ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩⟩

/-- **The premise `returns` from the program facts.** In every program with the slice of `kind`
(`Slice`), at every runtime that includes the adapted `lean_is_scalar`, the contracts of the layer
(the header's `lean_unbox`) and the contracts of `Contract.IntArith.family` at a ghost with the
frame law, the Clight1 body of `kind` at the LP64 identifiers returns the value of its source
operation (`intOp kind`) on every list of `Int`s that the ghost reads (`ReturnsEval`):
`IntArithBig.intNeg_callReturn`, `IntArithBig.intBinary_callReturn` or, for the quotients,
`IntArithBig.DivisionTargets.callReturn` at `SliceCore.divisionTargets`; the remainders have no
slice (`Slice.builds`). -/
theorem Slice.returnsEval {kind : Kind} (slice : Slice program kind)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) :
    ReturnsEval program runtime ghost (intOp kind) (lp64Function kind) :=
  returnsEval_of
    (fun neg _ _ memory reads => by
      subst neg
      exact intNeg_callReturn (ids := lp64Identifiers)
        (headerIds := Program.GeneratedMainInlineHeader.identifiers)
        NatArithRun.lp64InitializationIds
        ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.scalarToInt64Member, by decide +kernel⟩
        (slice.unboxCall layer (by decide +kernel))
        ⟨slice.namesNodup, slice.int64ToIntMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.bigInt64ToIntMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩ rfl
        isScalar contracts framed memory reads)
    (fun operation binary _ _ _ _ memory reads => by
      subst binary
      cases operation <;>
      exact intBinary_callReturn (ids := lp64Identifiers)
        (headerIds := Program.GeneratedMainInlineHeader.identifiers) _
        NatArithRun.lp64InitializationIds (by decide +kernel) (by decide +kernel)
        ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.scalarToInt64Member, by decide +kernel⟩
        (slice.unboxCall layer (by decide +kernel))
        ⟨slice.namesNodup, slice.int64ToIntMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.bigInt64ToIntMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩ rfl
        isScalar contracts framed memory reads)
    (fun op division _ _ _ _ memory reads => by
      subst division
      cases op
      all_goals try exact absurd slice.builds (by decide)
      all_goals
        exact (slice.divisionTargets layer).callReturn (divisionNames_nodup _) isScalar contracts
          framed rfl memory reads)

/-! ## The route -/

/-- The runtime `base` with the contracts of `Contract.IntArith.family` at `ghost` added as
external calls (`ContractLayer.Call`). -/
def extend (base : Concrete.Runtime.Interface) (ghost : MpzGhost) :
    Concrete.Runtime.Interface :=
  externalUnion base (ContractLayer.Call Contract.IntArith.family.entries ghost base)

/-- The extended runtime includes the contracts of `Contract.IntArith.family` at the ghost. -/
theorem includesOf_extend (base : Concrete.Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf Contract.IntArith.family.entries (extend base ghost) ghost :=
  ContractLayer.includesOf_union _ _ _

/-- The Clight1 functions of the kinds `selected` at the LP64 identifiers
(`NatArithRun.selectedMap`): a name whose canonical name is the extern of the source operation of
a kind of `selected` maps to the Clight1 body of the first such kind
(`functions (intOp kind) (lp64Function kind)`), and no other name maps to a function. -/
def selectedFunctions : List Kind → Lean.Name → Option Clight.Function :=
  NatArithRun.selectedMap fun kind => functions (intOp kind) (lp64Function kind)

/-- Use the allocation and frame laws of the supplied route for every selected
integer operation. -/
theorem selectedAtRoute {entry : BlockAllocation} {ghost : MpzGhost} [route : ghost.Route entry]
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost)
    (contracts :
      ContractLayer.IncludesOf Contract.IntArith.family.entries runtime
        ghost) :
    ∀ {selected : List Kind},
      (∀ kind ∈ selected, Slice program kind) →
      (∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (intOp kind).name) →
      CallsRefineAt (MpzTied ghost entry) program runtime
        projectionIds P (selectedFunctions selected) Source.Model.prim :=
  fun sliced undeclared => NatArithRun.callsRefineAt_selectedMap fun kind selected =>
    callsRefineAt_prim_of (clightCallRunAt_route (retained?_intOp kind (sliced kind selected).builds)
      ((sliced kind selected).returnsEval isScalar layer contracts route.framed))
      fun d member => undeclared d member kind selected

/--
**The calls of a selection refine on the contract route.** For every list `selected` of kinds, in
every program with the slice of each kind of `selected` (`sliced`), at every
runtime that includes the adapted `lean_is_scalar` (`isScalar`), the contracts of the layer
(`layer`, the header's `lean_unbox`) and the contracts of `Contract.IntArith.family`
(`contracts`) at the route ghost `MpzGhost.withWord entry entryHeap`, and for every module `P`
that declares no name whose canonical name is the extern of the source operation of a kind of
`selected` (`undeclared`), the typed calls of the modeled externs (`Source.Model.prim`) refine
over `selectedFunctions selected` under `MpzTied (MpzGhost.withWord entry entryHeap) entry`
(`CallsRefineAt`).
-/
theorem callsRefineAt_selected {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime (MpzGhost.withWord entry entryHeap))
    (contracts :
      ContractLayer.IncludesOf Contract.IntArith.family.entries runtime
        (MpzGhost.withWord entry entryHeap)) :
    ∀ {selected : List Kind},
      (∀ kind ∈ selected, Slice program kind) →
      (∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (intOp kind).name) →
      CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
        projectionIds P (selectedFunctions selected) Source.Model.prim :=
  selectedAtRoute isScalar layer contracts

end CertiLean.Tactic.Header.IntArithRun
