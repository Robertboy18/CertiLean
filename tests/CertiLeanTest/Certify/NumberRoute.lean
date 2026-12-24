/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Closing.Number
import CertiLeanCertify.Claim

/-!
# Number calls and hash calls

Each refinement is over the compiled body at arbitrary represented inputs.
Only the consuming operation requires a caller count invariant.

`mixHash` and `mixHash32` have a source step in the number table only: the primitives of
`Source.Model.prims`, under which ground values are computed, have none. Another extern with the
same C function is rejected, since the table names the Lean function.

The number route takes a body whose external calls are all in the number table. A body that also
calls a function of `lean.h` with a header row, such as `UInt32.toUInt64`, is not certified here.
-/

namespace CertiLeanTest.Certify.NumberRoute

/-- Borrow an arbitrary integer, including an MPZ input. -/
def count (x : @& Int) : Nat := x.trailingZeros

/-- Interpret a word as a signed integer. -/
def signed (x : Int64) : Int := x.toInt

/-- A word below 64 bits always holds a small integer. -/
def signed8 (x : Int8) : Int := x.toInt

/-- The sign bit of 16 bits. -/
def signed16 (x : Int16) : Int := x.toInt

/-- The sign bit of 32 bits. -/
def signed32 (x : Int32) : Int := x.toInt

/-- `lean_isize_to_int` casts its local again. -/
def signedSize (x : ISize) : Int := x.toInt

/-- The natural input is owned by this constructor. -/
def negative (n : Nat) : Int := Int.negSucc n

/-- The generated C call omits the bound proof. -/
def bounded (n : @& Nat) (h : n < UInt64.size) : UInt64 := UInt64.ofNatLT n h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean count

example : CertiLean.EndToEnd.BorrowedNumbersRefine count.certified.program
    [count.certified.declaration]
    count.certified.function count.certified.declaration count.certified.code :=
  count.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean signed

example : CertiLean.EndToEnd.BorrowedNumbersRefine signed.certified.program
    [signed.certified.declaration]
    signed.certified.function signed.certified.declaration signed.certified.code :=
  signed.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean signed8

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean signed16

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean signed32

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean signedSize

example : CertiLean.EndToEnd.BorrowedNumbersRefine signedSize.certified.program
    [signedSize.certified.declaration]
    signedSize.certified.function signedSize.certified.declaration signedSize.certified.code :=
  signedSize.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean negative

example : CertiLean.EndToEnd.NumberCallRefines negative.certified.program
    negative.certified.function negative.certified.declaration negative.certified.code :=
  negative.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bounded

example : CertiLean.EndToEnd.BorrowedNumbersRefine bounded.certified.program
    [bounded.certified.declaration]
    bounded.certified.function bounded.certified.declaration bounded.certified.code :=
  bounded.certified.refines

/-! The conversions with a bound at the other widths, and the trailing-zero count of `Nat`. -/

/-- A number below `UInt8.size`. -/
def bounded8 (n : @& Nat) (h : n < UInt8.size) : UInt8 := UInt8.ofNatLT n h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bounded8

example : CertiLean.EndToEnd.BorrowedNumbersRefine bounded8.certified.program
    [bounded8.certified.declaration]
    bounded8.certified.function bounded8.certified.declaration bounded8.certified.code :=
  bounded8.certified.refines

/-- A number below `UInt16.size`. -/
def bounded16 (n : @& Nat) (h : n < UInt16.size) : UInt16 := UInt16.ofNatLT n h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bounded16

example : CertiLean.EndToEnd.BorrowedNumbersRefine bounded16.certified.program
    [bounded16.certified.declaration]
    bounded16.certified.function bounded16.certified.declaration bounded16.certified.code :=
  bounded16.certified.refines

/-- A number below `UInt32.size`. -/
def bounded32 (n : @& Nat) (h : n < UInt32.size) : UInt32 := UInt32.ofNatLT n h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bounded32

example : CertiLean.EndToEnd.BorrowedNumbersRefine bounded32.certified.program
    [bounded32.certified.declaration]
    bounded32.certified.function bounded32.certified.declaration bounded32.certified.code :=
  bounded32.certified.refines

/-- A number below `USize.size`, which may be a big number. -/
def boundedSize (n : @& Nat) (h : n < USize.size) : USize := USize.ofNatLT n h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean boundedSize

example : CertiLean.EndToEnd.BorrowedNumbersRefine boundedSize.certified.program
    [boundedSize.certified.declaration]
    boundedSize.certified.function boundedSize.certified.declaration boundedSize.certified.code :=
  boundedSize.certified.refines

/-- The bound does not depend on the platform. -/
def boundedSize32 (n : @& Nat) (h : n < 4294967296) : USize := USize.ofNat32 n h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean boundedSize32

example : CertiLean.EndToEnd.BorrowedNumbersRefine boundedSize32.certified.program
    [boundedSize32.certified.declaration]
    boundedSize32.certified.function boundedSize32.certified.declaration boundedSize32.certified.code :=
  boundedSize32.certified.refines

/-- A character is the word of its code. -/
def ofCode (n : @& Nat) (h : n.isValidChar) : Char := Char.ofNatAux n h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofCode

example : CertiLean.EndToEnd.BorrowedNumbersRefine ofCode.certified.program
    [ofCode.certified.declaration]
    ofCode.certified.function ofCode.certified.declaration ofCode.certified.code :=
  ofCode.certified.refines

/-- Borrow an arbitrary natural number, including an MPZ input. -/
def countNat (x : @& Nat) : Nat := x.trailingZeros

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean countNat

example : CertiLean.EndToEnd.BorrowedNumbersRefine countNat.certified.program
    [countNat.certified.declaration]
    countNat.certified.function countNat.certified.declaration countNat.certified.code :=
  countNat.certified.refines

/-- Mix two hashes. -/
def mixed (a b : UInt64) : UInt64 := mixHash a b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mixed

/-- The claim holds at every pair of words, with no premise on the caller's memory. -/
example : CertiLean.EndToEnd.BorrowedNumbersRefine mixed.certified.program
    [mixed.certified.declaration]
    mixed.certified.function mixed.certified.declaration mixed.certified.code :=
  mixed.certified.refines

/-- Mix 32-bit hashes twice, on one branch only. -/
def mixed32 (flag : Bool) (a b : UInt32) : UInt32 :=
  if flag then mixHash32 (mixHash32 a b) b else a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mixed32

example : CertiLean.EndToEnd.BorrowedNumbersRefine mixed32.certified.program
    [mixed32.certified.declaration]
    mixed32.certified.function mixed32.certified.declaration mixed32.certified.code :=
  mixed32.certified.refines

section

open CertiLean.Source.Model (HashWord NumberOp RuntimeTable prims)

/-- No hash function has a step in the primitives. -/
example (w : HashWord) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) :
    ¬ prims.call w.name arguments state finalState result :=
  CertiLean.Source.Model.Prim.not_of_not_mem
    (RuntimeTable.name_outside .numbers (NumberOp.mixHash w)).1

open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Certify.Number (Externals callee parameters)

/-- In a program that declares no other function of the number table, the calls of the table refine
at every invariant `good` and in every runtime with the two hash contracts. So a route with another
invariant can use the hash calls as they are. -/
example {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
    {ids : CertiLean.EmitC.ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    (includes : ContractLayer.IncludesOf Contract.MixHash.entries runtime ghost)
    (nodup : (program.input.definitions.map Prod.fst).Nodup) (externals : Externals program)
    (others : ∀ op : NumberOp, (∀ w, op ≠ .mixHash w) →
      functionAt program.input.definitions
        (CertiLean.EmitC.LP64ClightContext.sourceIdentifier op.symbol) = none) :
    CertiLean.EndToEnd.TableCallsAt .numbers good program runtime ids P primitives := by
  intro R closed direct caller
  refine TableCallsRefineAt.of_runs (T := NumberOp.table) (q := primitives) callee parameters
    (by
      intro op
      -- The signed conversion has a different C parameter type at each width.
      cases op with
      | toInt width => cases width <;> exact ⟨_, _, rfl⟩
      | _ => exact ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => NumberOp.Step.reads step) (fun _ _ _ _ _ => id)
    (CertiLean.EndToEnd.tableDefines .numbers callee nodup externals) closed ?_
  intro op identifier fn resolved member resultTyped args state final result step typed
  change op.Step args state final result at step
  obtain rfl := Option.some.inj resolved.symm
  have declared := functionAt_of_mem nodup member
  rcases Classical.em (∃ w, op = .mixHash w) with ⟨w, rfl⟩ | other
  · have run := CertiLean.Tactic.Header.NumberExternal.mixHashRun (good := good)
      (program := program) (projectionIds := ids) (parameterTypes := parameters (.mixHash w))
      includes step typed
    obtain ⟨_, _, rfl, -⟩ := step
    exact run.fundefCallRunAt _ _
  · cases (others op fun w same => other ⟨w, same⟩).symm.trans declared

end

/-- Another Lean function with the C function of `mixHash`. -/
@[extern "lean_uint64_mix_hash"]
opaque otherMix : UInt64 → UInt64 → UInt64

/-- A call of `otherMix`, which has no contract. -/
def mixedOther (a b : UInt64) : UInt64 := otherMix a b

/-- the body of CertiLeanTest.Certify.NumberRoute.mixedOther has a call of lean_uint64_mix_hash -/
#guard_msgs (substring := true) in
certilean mixedOther

/--
info: some #[]
---
info: some #["NumberExternal.Counts (Number.consumes program) caller"]
-/
#guard_msgs in
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  Lean.logInfo m!"{repr (CertiLeanCertify.claimPremises env ``signed.certified.refines)}"
  Lean.logInfo m!"{repr (CertiLeanCertify.claimPremises env ``negative.certified.refines)}"

end CertiLeanTest.Certify.NumberRoute
