/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Kernel.Evaluation
public import CertiLean.Contract.Rows.DivExactCalls
public import CertiLean.Simulation.Concrete.Body.ArrayCheck

/-!
# The slices of both exact quotients from lookups

`NatDivExact.Slice` and `IntDivExact.Slice` state members of the definitions of a checked
program. Clight definitions have no decidable equality, so a recorded program states them as
lookups of the definitions at the identifiers, which the kernel evaluates (`kernel_rfl`); a lookup
that finds a definition names a member (`EndToEnd.mem_of_lookup`).

* `NatDivExact.Slice.of_lookups`: distinct definition names and the lookups at the identifiers of
  `lean_is_scalar`, `lean_unbox`, `lean_nat_big_div_exact` and `lean_box` give the slice of
  `lean_nat_div_exact`.
* `IntDivExact.Slice.of_lookups`: distinct definition names and the lookups at the identifiers of
  `lean_is_scalar`, `lean_scalar_to_int`, `lean_unbox`, `lean_int64_to_int`, `lean_box`,
  `lean_big_int64_to_int` and `lean_int_big_div_exact` give the slice of `lean_int_div_exact`.

Scope: every checked program; nothing is assumed about how its definitions were lowered.
-/

@[expose] public section

namespace CertiLean.Tactic.Header

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

/-- **The slice of `lean_nat_div_exact` from lookups.** A checked program whose definition names
are distinct and whose definitions at the identifiers of `lean_is_scalar`, `lean_unbox` (one of
the two definitions `NatArithRun.unboxDefinition`), `lean_nat_big_div_exact` and `lean_box` are
those of `NatDivExact.Slice` has that slice. -/
theorem NatDivExact.Slice.of_lookups {program : CheckedProgram}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (isScalar : program.input.definitions.lookup
        (LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName) =
      some (.function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)))
    (unbox : ∃ inline, program.input.definitions.lookup
        (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName) =
      some (NatArithRun.unboxDefinition inline))
    (big : program.input.definitions.lookup NatDivExact.lp64Identifiers.big =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.NatDivExact.family.entry .bigDivExact).spec)))
    (box : program.input.definitions.lookup NatArithRun.lp64InitializationIds.box =
      some (.function (.internal (Clight1.InitializationHeader.boxFunction
        LP64ClightContext.context NatArithRun.lp64InitializationIds)))) :
    NatDivExact.Slice program where
  namesNodup := namesNodup
  isScalarMember := EndToEnd.mem_of_lookup isScalar
  unboxMember := unbox.imp fun _ found => EndToEnd.mem_of_lookup found
  bigMember := EndToEnd.mem_of_lookup big
  boxMember := EndToEnd.mem_of_lookup box

/-- **The slice of `lean_int_div_exact` from lookups.** A checked program whose definition names
are distinct and whose definitions at the identifiers of `lean_is_scalar`, `lean_scalar_to_int`,
`lean_unbox` (one of the two definitions `NatArithRun.unboxDefinition`), `lean_int64_to_int`,
`lean_box`, `lean_big_int64_to_int` and `lean_int_big_div_exact` are those of
`IntDivExact.Slice` has that slice. -/
theorem IntDivExact.Slice.of_lookups {program : CheckedProgram}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (isScalar : program.input.definitions.lookup IntArithRun.lp64Identifiers.isScalar =
      some (.function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)))
    (scalarToInt : program.input.definitions.lookup
        (IntArithClight.divisionIdentifiersOf LP64ClightContext.context).scalarToInt =
      some (.function (.internal IntArithRun.lp64ScalarToIntFunction)))
    (unbox : ∃ inline, program.input.definitions.lookup
        (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName) =
      some (NatArithRun.unboxDefinition inline))
    (int64ToInt : program.input.definitions.lookup IntArithRun.lp64Identifiers.int64ToInt =
      some (.function (.internal (IntArithClight.clight1Int64ToIntFunction
        Contract.NatComparison.objectPointer IntArithRun.lp64Identifiers))))
    (box : program.input.definitions.lookup IntArithRun.lp64Identifiers.box =
      some (.function (.internal (Clight1.InitializationHeader.boxFunction
        LP64ClightContext.context NatArithRun.lp64InitializationIds))))
    (bigInt64ToInt : program.input.definitions.lookup IntArithRun.lp64Identifiers.bigInt64ToInt =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.IntArith.family.entry .int64ToInt).spec)))
    (big : program.input.definitions.lookup IntDivExact.lp64Big =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.IntDivExact.family.entry .intBigDivExact).spec))) :
    IntDivExact.Slice program where
  namesNodup := namesNodup
  isScalarMember := EndToEnd.mem_of_lookup isScalar
  scalarToIntMember := EndToEnd.mem_of_lookup scalarToInt
  unboxMember := unbox.imp fun _ found => EndToEnd.mem_of_lookup found
  int64ToIntMember := EndToEnd.mem_of_lookup int64ToInt
  boxMember := EndToEnd.mem_of_lookup box
  bigInt64ToIntMember := EndToEnd.mem_of_lookup bigInt64ToInt
  bigMember := EndToEnd.mem_of_lookup big

namespace DivExact

/-- Check a single exact quotient by lookup. A present function must have both the
specified body and every dependency that its proof uses. -/
def Checked (program : CheckedProgram) (op : Source.Model.ExactOp) : Prop :=
  functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
      some (.internal (lp64Function op)) ∧ Slice program op

/-- Lookup results for both exact quotients, even when the unit declares just one. -/
structure Checks (program : CheckedProgram) : Prop where
  nat : Checked program .nat
  int : Checked program .int

/-- Distinct definition names turn successful lookups into slice proofs at every call. -/
theorem Checks.slices {program : CheckedProgram}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (checks : Checks program) : Slices program := by
  intro op identifier fundef resolution member
  obtain rfl := Option.some.inj resolution.symm
  have found := functionAt_of_mem nodup member
  have checked : Checked program op := by
    cases op
    · exact checks.nat
    · exact checks.int
  rcases checked with absent | ⟨present, slice⟩
  · cases absent.symm.trans found
  · exact ⟨Option.some.inj (found.symm.trans present), slice⟩

end DivExact

end CertiLean.Tactic.Header
