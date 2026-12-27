/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Nat.Compare
public import CertiLean.Contract.Rows.Inline.Row
public import CertiLean.Contract.Rows.Inline.Sample
public import CertiLean.Contract.Rows.Nat.ArithCounted

/-!
# The claims of the comparisons of `Nat` and `Int` in `lean.h`

`lean_nat_dec_eq`, `lean_nat_dec_lt`, `lean_nat_dec_le`, `lean_int_dec_eq`, `lean_int_dec_lt` and
`lean_int_dec_le` are `static inline`: on two small numbers they compare in the body, on the others
they call `lean_nat_big_eq` and its siblings, which `lean.h` declares only. `refines` states for
each that its body implements the source step of its extern on every pair of numbers, over the
contracts of the comparisons of big numbers (`Contract.NatComparison.entry`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Compare

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (NatComparison)
open CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison (objectPointer)
open CertiLean.EmitC
open CertiLean.EmitC.NatCompareClight

/-- The C names of a comparison in `lean.h`: the function of the extern and the comparison that it
calls. -/
def names : NatComparison → String × String
  | .eq => ("lean_nat_dec_eq", "lean_nat_eq")
  | .lt => ("lean_nat_dec_lt", "lean_nat_lt")
  | .le => ("lean_nat_dec_le", "lean_nat_le")
  | .intEq => ("lean_int_dec_eq", "lean_int_eq")
  | .intLt => ("lean_int_dec_lt", "lean_int_lt")
  | .intLe => ("lean_int_dec_le", "lean_int_le")

/-- The names are those of the comparisons that the lowering defines. -/
example :
    NatComparison.all.map (fun c => (names c, c.symbol)) =
      comparisons.map fun comparison => ((comparison.dec, comparison.compare), comparison.big) :=
  rfl

/-- The identifiers of a comparison at the names of the generated C. -/
def ids (c : NatComparison) : Identifiers where
  isScalar := LP64ClightContext.sourceIdentifier isScalarName
  big := LP64ClightContext.sourceIdentifier c.symbol
  compare := LP64ClightContext.sourceIdentifier (names c).2
  first := LP64ClightContext.sourceIdentifier firstName
  second := LP64ClightContext.sourceIdentifier secondName
  callTemporary := LP64ClightContext.sourceIdentifier callTemporaryName
  firstScalarTemporary := LP64ClightContext.sourceIdentifier firstScalarTemporaryName
  bothTemporary := LP64ClightContext.sourceIdentifier bothTemporaryName
  secondScalarTemporary := LP64ClightContext.sourceIdentifier secondScalarTemporaryName
  scalarToInt := LP64ClightContext.sourceIdentifier scalarToIntName
  unbox := LP64ClightContext.sourceIdentifier unboxName
  firstIntTemporary := LP64ClightContext.sourceIdentifier firstIntTemporaryName
  secondIntTemporary := LP64ClightContext.sourceIdentifier secondIntTemporaryName

/-- The C code of a comparison: the function of the extern, the comparison that it calls,
`lean_is_scalar`, the comparison of big numbers and, for the orders of `Int`, `lean_scalar_to_int`
and `lean_unbox`. -/
def code (c : NatComparison) : Code where
  symbol := (names c).1
  function := clight1DecFunction objectPointer (ids c)
  callees :=
    ((ids c).isScalar, .function (AdaptedHeader.isScalarFundef objectPointer)) ::
    ((ids c).big, .function (bigFundef objectPointer c.entry.external)) ::
    ((ids c).compare, .function (.internal
      (clight1CompareFunction c.fastPath c.operation objectPointer (ids c)))) ::
    if c.fastPath.isInt then
      [((ids c).scalarToInt, .function (.internal (clight1ScalarToIntFunction objectPointer
          (ids c).unbox (ids c).first (ids c).callTemporary))),
        ((ids c).unbox, NatArithRun.unboxDefinition true)]
    else []
  contracts := Contract.registry

/-- A program with distinct names that defines what a comparison reaches has the program facts of the
comparison. -/
theorem slice_of {c : NatComparison} {program : CheckedProgram}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (callees : (code c).callees ⊆ program.input.definitions) : c.Slice program (ids c) where
  namesNodup := nodup
  isScalarMember := callees (.head _)
  bigMember := callees (.tail _ (.head _))
  compareMember := callees (.tail _ (.tail _ (.head _)))
  first_ne_second := by cases c <;> decide +kernel
  isScalar_not_mem := by cases c <;> decide +kernel
  big_not_mem := by cases c <;> decide +kernel
  compare_not_mem := by cases c <;> decide +kernel
  int path := by
    cases c <;> first
      | (cases path; done)
      | exact {
          scalarToIntMember := callees (.tail _ (.tail _ (.tail _ (.head _))))
          unboxMember := .internal (headerIds := Program.GeneratedMainInlineHeader.identifiers) rfl
            (callees (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
          scalarToInt_not_mem := by decide +kernel
          unbox_not_mem := by decide +kernel
          firstInt_ne_secondInt := by decide +kernel }

/-- **The bodies of the comparisons of `lean.h` implement their externs**, on small and on big
numbers, over the contracts of the comparisons of big numbers. -/
@[inline_family NatComparison.all NatComparison.source]
theorem refines (c : NatComparison) :
    Refines (Source.Model.Prim c.source) MpzTied (code c) where
  run := by
    intro program within ids runtime ghost entry route data contracts arguments state finalState
      result taken
    obtain ⟨_, _, rfl⟩ := NatComparison.prim_arguments taken
    exact NatComparison.clightCallRunAt (slice_of within.nodup fun _ => within.callee) data.isScalar
      contracts
      (fun _ _ _ _ relation tied preserved =>
        (NatArithRun.mpzTied_reads Contract.NatArith.family relation tied preserved).2)
      (MpzTied.of_preservesExistingBlocks route.framed) taken trivial
  foreign := by cases c <;> decide +kernel
  covered := by
    refine Sample.covers (by cases c <;> decide +kernel) (by cases c <;> decide +kernel)
      Sample.mpzTied ⟨[.tagged 0, .tagged 0], Sample.state, ?_⟩
    have nat := Sample.natZero
    have int := Sample.intZero
    cases c
    · exact ⟨_, .natDecEq nat nat, by passes⟩
    · exact ⟨_, .natDecLt nat nat, by passes⟩
    · exact ⟨_, .natDecLe nat nat, by passes⟩
    · exact ⟨_, .intDecEq int int, by passes⟩
    · exact ⟨_, .intDecLt int int, by passes⟩
    · exact ⟨_, .intDecLe int int, by passes⟩

end CertiLean.Tactic.Header.Inline.Compare
