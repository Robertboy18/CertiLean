/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Certify.Arithmetic.Range
public import CertiLean.Contract.Rows.ClaimDispatcher
public import CertiLean.Contract.Rows.Int.ArithRoute

/-!
# `Int` arithmetic on small operands

These theorems are about the header functions of the binary `Int` operations, linked as in
`SliceCore` with the inline `lean_unbox`. Here an `Int` is small (`IntSmall`) when it lies in
`[-2^31, 2^31)`.

* `SliceCore.computesBinary` covers `+`, `-` and `*`, and `SliceCore.computesDivision` covers `Int.tdiv`,
  `Int.tmod`, `/` and `%`. Each proves that the function computes the boxed result
  from two small boxed operands whose result is small. The only runtime premise is the scalar
  test (`IsScalarRuntimeLayer.Includes`).
* `binaryKind` maps the Lean operation to its header function.
* `SmallPair op` is the type of such pairs of operands.
* `SliceCore.totalBinary` proves `TotalCorrect` for the function at the dispatcher on
  `SmallPair op`. It needs the call checks: the reachable functions are closed, and the externals
  they call are among the dispatcher externals and allowed bignum externals.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.IntArithRun

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.Source.Model (IntSmall intPayload)

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- With inline unboxing, small binary arithmetic needs only the scalar test
from the runtime. No big integer contract is assumed, even for multiplication. -/
theorem SliceCore.computesBinary {op : IntArithClight.Operation}
    (slice : SliceCore program (.binary op))
    (unbox : (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName,
      NatArithRun.unboxDefinition true) ∈ program.input.definitions)
    (scalar : IsScalarRuntimeLayer.Includes runtime) {a b : Int}
    (ha : IntSmall a) (hb : IntSmall b) (hout : IntSmall (op.apply a b)) :
    Computes program runtime (lp64Function (.binary op))
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      (.long (taggedWord (intPayload (op.apply a b)))) := by
  cases op <;>
    exact IntArith.computes_intBinary_small_of_unboxCall (ids := lp64Identifiers)
      (headerIds := Program.GeneratedMainInlineHeader.identifiers) _
      NatArithRun.lp64InitializationIds (by decide +kernel) (by decide +kernel)
      ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
      ⟨slice.namesNodup, slice.scalarToInt64Member, by decide +kernel⟩
      (.internal (headerIds := Program.GeneratedMainInlineHeader.identifiers) rfl
        ⟨slice.namesNodup, unbox, by decide +kernel⟩)
      ⟨slice.namesNodup, slice.int64ToIntMember, by decide +kernel⟩
      ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩ rfl scalar ha hb hout

/-- Both rounding modes and their remainders avoid slow calls on small operands
with a small result, including the division-by-zero branches of the header. -/
theorem SliceCore.computesDivision {op : IntArithClight.Division}
    (slice : SliceCore program (.division op))
    (unbox : (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName,
      NatArithRun.unboxDefinition true) ∈ program.input.definitions)
    (scalar : IsScalarRuntimeLayer.Includes runtime) {a b : Int}
    (ha : IntSmall a) (hb : IntSmall b) (hout : IntSmall (op.contract.apply a b)) :
    Computes program runtime (lp64Function (.division op))
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      (.long (taggedWord (intPayload (op.contract.apply a b)))) := by
  cases op <;>
    exact IntArith.computes_intDivision_small (ids := lp64Identifiers)
      (d := IntArithClight.divisionIdentifiersOf LP64ClightContext.context)
      (headerIds := Program.GeneratedMainInlineHeader.identifiers) _
      NatArithRun.lp64InitializationIds (divisionNames_nodup _)
      ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
      ⟨slice.namesNodup,
        by first | exact slice.scalarToIntMember rfl | exact slice.scalarToInt64Member,
        by decide +kernel⟩
      (.internal (headerIds := Program.GeneratedMainInlineHeader.identifiers) rfl
        ⟨slice.namesNodup, unbox, by decide +kernel⟩)
      ⟨slice.namesNodup, slice.int64ToIntMember, by decide +kernel⟩
      ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩
      (fun _ => ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩) rfl scalar ha hb hout

open CertiLean.Source.Claim CertiLean.EndToEnd

/-- Choose the emitted header function for a binary Lean integer operation. -/
def binaryKind : Contract.IntArith → IntArithClight.Kind
  | .add => .binary .add
  | .sub => .binary .sub
  | .mul => .binary .mul
  | .tdiv => .division .tdiv
  | .tmod => .division .tmod
  | .ediv => .division .ediv
  | .emod => .division .emod

/-- Pairs of small `Int`s (`IntSmall`, negative values and both ends of the range included) whose
result under `op` is small too. The header's scalar path also runs on small operands whose result
is not small, and those pairs are not here. -/
def SmallPair (op : Contract.IntArith) :=
  { ab : Int × Int // IntSmall ab.1 ∧ IntSmall ab.2 ∧ IntSmall (op.apply ab.1 ab.2) }

/-- Every execution of the linked arithmetic header on a represented pair terminates
and returns the tagged Lean result. The call graph checks constrain all reachable
externals. The successful run uses only the scalar test and internal functions. -/
theorem SliceCore.totalBinary {op : Contract.IntArith}
    (slice : SliceCore program (binaryKind op))
    (unbox : (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName,
      NatArithRun.unboxDefinition true) ∈ program.input.definitions)
    {functions : List Clight.Ident} {bignums : List Clight.ExternalFunction}
    (closed : callsClosedCheck program functions = true)
    (calls : calledExternalsCheck program functions (dispatcherExternals ++ bignums) = true)
    (allowed : bignums.all bignumExternal = true)
    {id : Clight.Ident} (member : id ∈ functions)
    (lookup : program.input.definitions.lookup id =
      some (.function (.internal (lp64Function (binaryKind op))))) :
    TotalCorrect (clightSystem program (dispatcher program) (lp64Function (binaryKind op)))
      (clightCallInputs program (dispatcher program) (fun x : SmallPair op =>
        [.long (taggedWord (intPayload x.val.1)), .long (taggedWord (intPayload x.val.2))]))
      (clightOutputs program (dispatcher program)
        (fun y : Subtype IntSmall => .long (taggedWord (intPayload y.val)))
        Certify.LeanScalar.smallIntTag_injective)
      (fun x => ⟨op.apply x.val.1 x.val.2, x.property.2.2⟩) := by
  refine totalCorrect_of_computes_calledExternalsCheck slice.namesNodup closed calls
    (functional_of_mem_dispatcherAllowed allowed) member lookup _ ?_
  intro x
  have scalar := (dataRuntimeIncludes_dispatcher program).isScalar
  obtain ⟨⟨a, b⟩, ha, hb, hout⟩ := x
  cases op <;> first
    | exact SliceCore.computesBinary slice unbox scalar ha hb hout
    | exact SliceCore.computesDivision slice unbox scalar ha hb hout

end CertiLean.Tactic.Header.IntArithRun
