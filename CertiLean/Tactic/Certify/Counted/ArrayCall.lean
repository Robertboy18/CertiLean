/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Writes
public import CertiLean.Contract.Certify.ArrayCall
public import CertiLean.Tactic.Certify.Array.NewCall
public import CertiLean.Tactic.Certify.String.NewCall

/-!
# The calls that write or make an array, and those that make a string

`ArrayCall.callee_callRunAt` gives the call step of every operation of the `Array` table on an array
with one reference. This file gives the call step of the six operations that write an array
(`Array.push`, `Array.set`, `Array.uset`, `Array.pop`, `Array.swap`, `Array.swapIfInBounds`) for all
steps of `ArrayOp.CountedStep`: the array may have any number of references, and the element that a
store or a pop gives up may be any object. It gives that of the three operations that make an array
(`Array.mkEmpty`, `Array.emptyWithCapacity`, `Array.replicate`) at the same ties.

* `ArrayLaws.refines`: **the rule of an operation that writes an array refines all its steps**, if
  its calls that copy nothing refine the steps of the table and its write in place refines the write
  of the source. `ArrayLaws.refines_of_writes`: the same for the operations whose steps in the table
  are writes in place.
* `ArrayLaws.callee_callRunAt`: **the call step of the six operations**, at every runtime that
  includes their contracts (`Contract.arrayWriteEntries`). The write in place of each operation is a
  lemma of `ArrayWriteLaws` (Array/WriteCall.lean).
* `ArrayLaws.newCallee_callRunAt`: **the call step of the operations that make an array**, from
  `NewArrayLaws.empty` and `NewArrayLaws.replicate` (Array/NewCall.lean).
* `StringLaws.callee_callRunAt`: **the call step of the operations that make a string**, from
  `StringLaws.extract` (String/NewCall.lean), at every tie with the laws of strings.

All results hold for every program, world, state, memory and tie with the laws of arrays
(`ArrayLaws`) at which the runtime releases every object (`ReleasesObjects`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (CopyRule AfterCopy)
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ArrayOp)
open CertiLean.Tactic.Certify.ArrayCall (arrayEntries callee calleeParameters stringOp)

variable
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {ids : ProjectionHeaderClight.Identifiers} {arguments : List CertiLean.Runtime.Value}
  {state later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}

/-- **The call step of an external function from the refinement of its contract**, at every runtime
that includes the contract. -/
theorem RuleRefines.fundefCallRunAt {program : CheckedProgram} {runtime : Runtime.Interface}
    {ghost : MpzGhost} {entries : List Contract.Entry} {entry : Contract.Entry} [entry.Exact]
    (refines : RuleRefines good ids (entry.rule ghost) arguments state later result)
    (includes : ContractLayer.IncludesOf entries runtime ghost) (member : entry ∈ entries)
    {resultTyped : CertiLean.Runtime.Value → Prop} (typed : resultTyped result)
    (parameterTypes : List Clight.CType) (resultType : Clight.CType)
    (convention : Clight.CallingConvention) :
    FundefCallRunAt good program runtime ids
      (.external entry.external parameterTypes resultType convention) parameterTypes resultTyped
      arguments state later result :=
  (refines.externalCallRunAt includes member typed).fundefCallRunAt _ _

/-! ## All steps of an operation -/

namespace ArrayLaws

/-- **The rule of an operation that writes an array refines all its steps** (`ArrayOp.CountedStep`),
on arrays with any number of references. `direct` has the calls that copy nothing, and they include
the write `inPlace`. If the calls of `direct` refine the steps of the table (`steps`) and those of
`inPlace` the writes in place of the source (`writes`), then these calls together with those that
copy the array first (`AfterCopy`) refine every step. -/
theorem refines (laws : ArrayLaws fresh good) {op : ArrayOp} {rule : CopyRule} {mask : List Bool}
    {direct inPlace : List Value → Memory.State → Value → Memory.State → Prop}
    (copies : op.copyRule? = some rule) (dropped : op.dropped = true :: false :: mask)
    (included : ∀ {words memory word laterMemory},
      inPlace words memory word laterMemory → direct words memory word laterMemory)
    (steps : ∀ {arguments state later result}, op.Step arguments state later result →
      RuleRefines (WithCounts 0 good) ids direct (presentBy op.dropped arguments) state later
        result)
    (writes : ∀ {arguments state later result}, op.WriteStep arguments state later result →
      RuleRefines (WithCounts 0 good) ids inPlace (presentBy op.dropped arguments) state later
        result)
    (step : op.CountedStep arguments state later result) :
    RuleRefines (WithCounts 0 good) ids
      (fun words memory word laterMemory => direct words memory word laterMemory ∨
        AfterCopy rule inPlace words memory word laterMemory)
      (presentBy op.dropped arguments) state later result := by
  rcases step.cases with step | ⟨_, same, write | ⟨_, _, _, _, _, rfl, copied, write⟩⟩
  · exact (steps step).mono Or.inl
  · exact (writes write).mono fun call => Or.inl (included call)
  · obtain rfl := Option.some.inj (copies.symm.trans same)
    have write := writes write
    rw [dropped] at write ⊢
    exact (laws.afterCopy copied write).mono Or.inr

/-- `ArrayLaws.refines` for an operation whose steps in the table are writes in place: every one but
`Array.swapIfInBounds`. -/
theorem refines_of_writes (laws : ArrayLaws fresh good) {op : ArrayOp} {rule : CopyRule}
    {mask : List Bool} {inPlace : List Value → Memory.State → Value → Memory.State → Prop}
    (copies : op.copyRule? = some rule) (dropped : op.dropped = true :: false :: mask)
    (inBounds : op ≠ .swapIfInBounds)
    (writes : ∀ {arguments state later result}, op.WriteStep arguments state later result →
      RuleRefines (WithCounts 0 good) ids inPlace (presentBy op.dropped arguments) state later
        result)
    (step : op.CountedStep arguments state later result) :
    RuleRefines (WithCounts 0 good) ids
      (fun words memory word laterMemory => inPlace words memory word laterMemory ∨
        AfterCopy rule inPlace words memory word laterMemory)
      (presentBy op.dropped arguments) state later result :=
  laws.refines copies dropped id
    (fun step _ _ _ _ relation =>
      writes (step.writeStep inBounds relation.sourceWellFormed) relation)
    writes step

/-- **The call step of the six operations that write an array, on arrays with any number of
references.** At every runtime that includes the contracts of these functions
(`Contract.arrayWriteEntries`), every step of `ArrayOp.CountedStep` of such an operation has a
`FundefCallRunAt` of its C function on the arguments that the C call passes, at every tie with the
laws of arrays at which the runtime releases every object. -/
theorem callee_callRunAt (laws : ArrayLaws fresh good)
    (releases : ReleasesObjects (WithCounts 0 good)) {program : CheckedProgram}
    {runtime : Runtime.Interface} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf Contract.arrayWriteEntries runtime ghost) {op : ArrayOp}
    (writing : op.copyRule?.isSome = true) {resultTyped : CertiLean.Runtime.Value → Prop}
    (step : op.CountedStep arguments state later result) (typed : resultTyped result) :
    FundefCallRunAt (WithCounts 0 good) program runtime ids (callee op) (calleeParameters op)
      resultTyped (presentBy op.dropped arguments) state later result := by
  have writes := laws.toArrayWriteLaws
  cases op with
  | push =>
    exact RuleRefines.fundefCallRunAt (entry := Contract.arrayPushCountedEntry)
      (laws.refines_of_writes (op := .push) rfl rfl (by simp) writes.push step) includes
      (by simp [Contract.arrayWriteEntries]) typed _ _ _
  | set =>
    exact RuleRefines.fundefCallRunAt (entry := Contract.arraySetCountedEntry)
      (laws.refines_of_writes (op := .set) rfl rfl (by simp) (writes.set releases) step) includes
      (by simp [Contract.arrayWriteEntries]) typed _ _ _
  | uset =>
    exact RuleRefines.fundefCallRunAt (entry := Contract.arrayUsetCountedEntry)
      (laws.refines_of_writes (op := .uset) rfl rfl (by simp) (writes.uset releases) step) includes
      (by simp [Contract.arrayWriteEntries]) typed _ _ _
  | pop =>
    exact RuleRefines.fundefCallRunAt (entry := Contract.arrayPopCountedEntry)
      (laws.refines_of_writes (op := .pop) rfl rfl (by simp) (writes.popStep releases) step)
      includes (by simp [Contract.arrayWriteEntries]) typed _ _ _
  | swap =>
    exact RuleRefines.fundefCallRunAt (entry := Contract.arraySwapCountedEntry)
      (laws.refines_of_writes (op := .swap) rfl rfl (by simp) writes.swap step) includes
      (by simp [Contract.arrayWriteEntries]) typed _ _ _
  | swapIfInBounds =>
    exact RuleRefines.fundefCallRunAt (entry := Contract.arraySwapIfInBoundsCountedEntry)
      (laws.refines (op := .swapIfInBounds) rfl rfl Or.inl writes.swapIfInBounds
        writes.swapInBounds step) includes (by simp [Contract.arrayWriteEntries]) typed _ _ _
  | _ => cases writing

/-- **The call step of the operations that make an array.** At every runtime that includes the
contracts of the table (`ArrayCall.arrayEntries`), every step of `Array.mkEmpty`,
`Array.emptyWithCapacity` and `Array.replicate` has a `FundefCallRunAt` of its C function on the
arguments that the C call passes, at every tie with the laws of arrays. -/
theorem newCallee_callRunAt (laws : ArrayLaws fresh good) {program : CheckedProgram}
    {runtime : Runtime.Interface} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost) {op : ArrayOp}
    (makes : op.makesArray = true) {resultTyped : CertiLean.Runtime.Value → Prop}
    (step : op.Step arguments state later result) (typed : resultTyped result) :
    FundefCallRunAt (WithCounts 0 good) program runtime ids (callee op) (calleeParameters op)
      resultTyped (presentBy op.dropped arguments) state later result := by
  cases op with
  | mkEmpty | emptyWithCapacity =>
    obtain ⟨_, capacity, rfl, fits, allocated⟩ := step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj allocated
    exact RuleRefines.fundefCallRunAt (entry := Contract.arrayEmptyEntry)
      (laws.withCounts.empty fits) includes (by simp [arrayEntries]) typed _ _ _
  | replicate =>
    obtain ⟨_, size, value, middle, rfl, fits, object, bound, allocated, increment⟩ := step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj allocated
    exact RuleRefines.fundefCallRunAt (entry := Contract.arrayReplicateEntry)
      (laws.replicate laws.increment fits object bound increment) includes (by simp [arrayEntries])
      typed _ _ _
  | _ => cases makes

end ArrayLaws

/-- An operation that makes a string is one on strings. -/
theorem stringOp_of_makesString {op : ArrayOp} (makes : op.makesString = true) :
    stringOp op = true := by
  cases op <;> first | rfl | exact nomatch makes

/-- **The call step of the operations that make a string.** At every runtime that includes the
contracts of the table (`ArrayCall.arrayEntries`), every step of `String.extract`,
`String.Pos.Raw.extract` and `String.Internal.extract` has a `FundefCallRunAt` of its C function on
the arguments that the C call passes, at every tie with the laws of strings. -/
theorem StringLaws.callee_callRunAt [CertiLean.ObjectReading] (laws : StringLaws fresh good)
    {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost) {op : ArrayOp}
    (makes : op.makesString = true) {resultTyped : CertiLean.Runtime.Value → Prop}
    (step : op.Step arguments state later result) (typed : resultTyped result) :
    FundefCallRunAt (WithCounts 0 good) program runtime ids (callee op) (calleeParameters op)
      resultTyped (presentBy op.dropped arguments) state later result := by
  have kept : presentBy op.dropped arguments = arguments := by
    cases op <;> first | exact presentBy_prefix 0 3 arguments | exact nomatch makes
  rw [kept]
  cases op with
  | extract =>
    exact RuleRefines.fundefCallRunAt (entry := Contract.stringExtractFastEntry)
      (laws.withCounts.extract step) includes (by simp [arrayEntries]) typed _ _ _
  | rawExtract | internalExtract =>
    exact RuleRefines.fundefCallRunAt (entry := Contract.stringExtractRawEntry)
      (laws.withCounts.extract step) includes (by simp [arrayEntries]) typed _ _ _
  | _ => cases makes

end CertiLean.CompCert.V318.Concrete.Runtime
