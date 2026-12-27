/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Unbox
public import CertiLean.Runtime.Header.NatCompare
public import CertiLean.Simulation.Concrete.Main.Inline
public import CertiLean.Simulation.Contract.Call

import all CertiLean.CompCert.V318.Concrete.Laws
import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The comparisons on the concrete model under the contract

The Clight1 `lean_nat_dec_eq`, `lean_nat_dec_lt`, `lean_nat_dec_le`, `lean_int_dec_eq`,
`lean_int_dec_lt` and `lean_int_dec_le` of `Runtime/Header/NatCompare.lean` in the concrete model
`clightModel program runtime`, where `runtime` includes the adapted `lean_is_scalar`
(`IsScalarRuntimeLayer.Includes`) and the contracts of `lean_unbox` and of the slow paths
`lean_nat_big_eq`, `_lt`, `_le` and `lean_int_big_eq`, `_lt`, `_le` (`ContractLayer.Includes`).
Each theorem is stated once over the family `NatComparison`, whose members read their arguments
in their number domain (`NumberDomain.read`); the scalar branch of a member compares the words
(`FastPath.word`) or, for the `Int` orders, the signed 32-bit payloads that two calls of
`lean_scalar_to_int` return (`FastPath.int`, `scalarToInt_callReturn`, `binary_int`).

* `Slice c program ids`: the program facts the bodies need: distinct definition names, the
  definitions of `lean_is_scalar`, of `c.symbol` as the contract's external and of the
  comparison function, distinct parameters that are neither temporaries nor these names, and for
  the `Int` orders `IntSlice program ids`: the lowered `lean_scalar_to_int` and the header's
  `lean_unbox` (`UnboxMember`: the LP64 header's external or the inline-closure header's
  body). `slice_slicesProgram`: a concrete program with the slices of the six comparisons.
* `arguments_of_entry`, `environment_of_entry`, `scalarBranch_of_tagged` and
  `heapBranch_of_not_tagged` build the hypothesis structures `Arguments`, `Environment`,
  `ScalarBranch` and `HeapBranch` of the step theorems over the concrete model, from the slice,
  the two layers and values that a ghost reads in the domain of the comparison.
* `compare_callReturn` and `dec_callReturn`: the call of the comparison and of its `dec`
  wrapper on such values returns the C `bool` of `c.test` to every caller frame.
* `clightCallRunAt`: **the call of the `dec` wrapper refines the source step** of
  `Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt` or `Int.decLe` under every
  invariant of the world, the source state and the memory that ties the ghost and that the call
  keeps (`ClightCallRunAt`), such as `MpzTied` at a ghost with the frame law.
* `callsRefineAt_of_runs`: on the call route, the typed calls of the modeled externs refine
  over `functions selected ids`, which maps the source extern of each comparison of `selected` to
  its `dec` wrapper, under every invariant at which the wrappers run the source steps
  (`CallsRefineAt`); `callsRefineAt_prim` is its instance at `MpzTied` of a ghost with the frame
  law. The contract route joins it with the header-row externs and the narrow conversions
  (`Header.callsRefineAt_externLinks`) for the extern calls of a module
  (`Closing.Input.CalleeEntryReady.contractCallRefinesTied_linked`).

These are compiler IR → C refinement results (operational refinement): some run of the call returns the related
result. They hold under the contracts of the slow paths, which the registry
(`Simulation/Contract.lean`) states.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.NatCompareClight

/-- `lean_object *`, the parameter type of the comparison functions and of the slow paths'
signature (`entry`). -/
abbrev objectPointer : Clight.CType :=
  RuntimeHeaderClight.objectPointerType LP64ClightContext.context

/-- The Clight operation of the fast path: `==`, `<` or `<=` (lean.h:1811, :1843, :1829,
:2177, :2197, :2189). -/
def operation : NatComparison → Clight.BinaryOperation
  | .eq | .intEq => .equal
  | .lt | .intLt => .less
  | .le | .intLe => .lessEqual

/-- The fast path of the comparison: the comparison of the two words, or for `Int.decLt` and
`Int.decLe` the comparison of their `lean_scalar_to_int` results (lean.h:2189, :2197). -/
def fastPath : NatComparison → FastPath
  | .intLt | .intLe => .int
  | .eq | .lt | .le | .intEq => .word

/-- On two words, the word fast path of the concrete model is the word comparison: `wx op wy` on
`lean_object *` operands is the CompCert boolean of `c.wordTest wx wy`. -/
theorem binary_long (program : CheckedProgram) (runtime : Runtime.Interface) (c : NatComparison)
    (word : c.fastPath = .word) (wx wy : UInt64) (memory : Memory.State) :
    (clightModel program runtime).binary c.operation (.long wx) objectPointer (.long wy)
        objectPointer memory =
      some (Scalar.valueOfBool (c.wordTest wx wy)) := by
  have equal : FixedWord.equal wx wy = decide (wx = wy) := by
    simp only [FixedWord.equal, FixedWidth.equal]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact UInt64.toBitVec_inj
  cases c
  case eq | intEq =>
    show some (Scalar.valueOfBool (FixedWord.equal wx wy)) = _
    rw [equal]
    rfl
  case lt =>
    show some (Scalar.valueOfBool (FixedWord.unsignedLess wx wy)) = _
    have same : FixedWord.unsignedLess wx wy = decide (wx < wy) := by
      simp only [FixedWord.unsignedLess, FixedWord.toBits, FixedWidth.unsignedLess, BitVec.ult,
        UInt64.toNat_toBitVec]
      exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt.symm
    rw [same]
    rfl
  case le =>
    show some (Scalar.valueOfBool (FixedWord.unsignedLessEqual wx wy)) = _
    have same : FixedWord.unsignedLessEqual wx wy = decide (wx ≤ wy) := by
      simp only [FixedWord.unsignedLessEqual, FixedWord.toBits, FixedWidth.unsignedLessEqual, BitVec.ule,
        UInt64.toNat_toBitVec]
      exact decide_eq_decide.mpr UInt64.le_iff_toNat_le.symm
    rw [same]
    rfl
  case intLt | intLe => cases word

/-- On the `lean_scalar_to_int` results of two words, the `int` fast path of the concrete model
is the signed comparison: `lowWord (wx >>> 1) op lowWord (wy >>> 1)` on `int` operands is the
CompCert boolean of `c.wordTest wx wy`. -/
theorem binary_int (program : CheckedProgram) (runtime : Runtime.Interface) (c : NatComparison)
    (int : c.fastPath = .int) (wx wy : UInt64) (memory : Memory.State) :
    (clightModel program runtime).binary c.operation (.int (Word64.lowWord (wx >>> 1)))
        signedIntType (.int (Word64.lowWord (wy >>> 1))) signedIntType memory =
      some (Scalar.valueOfBool (c.wordTest wx wy)) := by
  cases c
  case intLt =>
    show some (Scalar.valueOfBool (FixedWord.signedLess _ _)) = _
    rfl
  case intLe =>
    show some (Scalar.valueOfBool (FixedWord.signedLessEqual _ _)) = _
    rfl
  all_goals cases int

/-- A value that a ghost reads as a natural number `n` is a tagged word `w` with `n = w / 2`,
or a pointer at offset zero. -/
theorem natOf_shape {ghost : MpzGhost} {memory : Memory.State} {v : Value} {n : Nat}
    (read : ghost.natOf memory v = some n) :
    (∃ w, v = .long w ∧ w % 2 = 1 ∧ n = w.toNat / 2) ∨ ∃ block, v = .pointer block Offset.zero := by
  cases v with
  | long w =>
      by_cases odd : w % 2 = 1
      · simp only [MpzGhost.natOf, odd, ite_true, Option.some.injEq] at read
        exact Or.inl ⟨w, rfl, odd, read.symm⟩
      · simp [MpzGhost.natOf, odd] at read
  | pointer block offset =>
      by_cases zero : offset = Offset.zero
      · exact Or.inr ⟨block, by rw [zero]⟩
      · simp [MpzGhost.natOf, zero] at read
  | _ => simp [MpzGhost.natOf] at read

/-- A value that the domain of a comparison reads is a tagged word or a pointer at offset
zero. -/
theorem read_shape {c : NatComparison} {ghost : MpzGhost} {memory : Memory.State} {v : Value}
    {a : Int} (found : c.domain.read ghost memory v = some a) :
    (∃ w, v = .long w ∧ w % 2 = 1) ∨ ∃ block, v = .pointer block Offset.zero := by
  generalize c.domain = d at found
  cases d with
  | nat =>
      cases read : ghost.natOf memory v with
      | none => simp [NumberDomain.read, read] at found
      | some n =>
          rcases natOf_shape read with ⟨w, rfl, odd, -⟩ | ⟨block, rfl⟩
          · exact Or.inl ⟨w, rfl, odd⟩
          · exact Or.inr ⟨block, rfl⟩
  | int =>
      cases v with
      | long w =>
          by_cases odd : w % 2 = 1
          · exact Or.inl ⟨w, rfl, odd⟩
          · simp [NumberDomain.read, MpzGhost.intOf, odd] at found
      | pointer block offset =>
          by_cases zero : offset = Offset.zero
          · exact Or.inr ⟨block, by rw [zero]⟩
          · simp [NumberDomain.read, MpzGhost.intOf, zero] at found
      | _ => simp [NumberDomain.read, MpzGhost.intOf] at found

section Concrete

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/-- A value that the domain of a comparison reads is fixed by the cast from `lean_object *` to
`lean_object *`. -/
theorem cast_of_read {c : NatComparison} {ghost : MpzGhost} {memory : Memory.State} {v : Value}
    {a : Int} (found : c.domain.read ghost memory v = some a) (castMemory : Memory.State) :
    (clightModel program runtime).cast v objectPointer objectPointer castMemory = some v := by
  rcases read_shape found with ⟨w, rfl, -⟩ | ⟨block, rfl⟩ <;> rfl

/-- A value that the domain of a comparison reads reads back from a `lean_object *` local. -/
theorem readback_of_read {c : NatComparison} {ghost : MpzGhost} {memory : Memory.State}
    {v : Value} {a : Int} (found : c.domain.read ghost memory v = some a) :
    ClightSemantics.AssignmentReadback (clightModel program runtime) objectPointer v := by
  rcases read_shape found with ⟨w, rfl, -⟩ | ⟨block, rfl⟩
  · exact (byValueAssignment program runtime).byValueReadback (.pointer _ _)
      (fun _ => rfl)
  · exact (pointerMemory program runtime).pointerAssignmentReadback _ _ block Offset.zero

end Concrete

/-- `lean_unbox` at `unbox` in the checked program `program`: the external of the LP64 header
(`unboxEntry`, `external`), or the Clight1 body of the inline-closure header over identifiers
whose `lean_object *` is `objectPointer` (`internal`). At either, the call of `lean_unbox` on a
word `w` returns `w >>> 1` (`scalarToInt_callReturn_at`). -/
inductive UnboxMember (program : CheckedProgram) (unbox : Clight.Ident) : Prop
  | external
      (member :
        (unbox, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context unboxEntry.spec)) ∈
          program.input.definitions)
  | internal {headerIds : GeneratedMain.InlineHeaderClight.Identifiers}
      (pointer_eq : GeneratedMain.InlineHeaderClight.objectPointerType headerIds = objectPointer)
      (member :
        (unbox, .function (.internal (GeneratedMain.Clight1Header.unboxFunction headerIds))) ∈
          program.input.definitions)

/-- The program facts of the `int` fast path at the identifiers `ids`: `ids.scalarToInt` is the
Clight1 `lean_scalar_to_int` over `ids.unbox`, `ids.unbox` the header's `lean_unbox`
(`UnboxMember`), neither name is a parameter of the function that calls it, and the two `int`
temporaries are distinct. -/
structure IntSlice (program : CheckedProgram) (ids : Identifiers) : Prop where
  scalarToIntMember :
    (ids.scalarToInt, .function (.internal
        (clight1ScalarToIntFunction objectPointer ids.unbox ids.first ids.callTemporary))) ∈
      program.input.definitions
  unboxMember : UnboxMember program ids.unbox
  scalarToInt_not_mem : ids.scalarToInt ∉ [ids.first, ids.second]
  unbox_not_mem : ids.unbox ∉ [ids.first]
  firstInt_ne_secondInt : ids.firstIntTemporary ≠ ids.secondIntTemporary

/--
The program facts of the comparison `c` in the checked program `program` at the identifiers
`ids`: the definition names are distinct; `ids.isScalar` is the adapted external
`lean_is_scalar`, `ids.big` the external of the contract `c.entry` (`c.symbol`), and
`ids.compare` the Clight1 comparison of `c.fastPath` and `c.operation`; the two parameters are
distinct, none of the three names is a parameter, and the `int` fast path has its `IntSlice`.
-/
structure Slice (c : NatComparison) (program : CheckedProgram) (ids : Identifiers) : Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  isScalarMember :
    (ids.isScalar, .function (AdaptedHeader.isScalarFundef objectPointer)) ∈
      program.input.definitions
  bigMember :
    (ids.big, .function (bigFundef objectPointer c.entry.external)) ∈ program.input.definitions
  compareMember :
    (ids.compare,
        .function (.internal (clight1CompareFunction c.fastPath c.operation objectPointer ids))) ∈
      program.input.definitions
  first_ne_second : ids.first ≠ ids.second
  isScalar_not_mem : ids.isScalar ∉ [ids.first, ids.second]
  big_not_mem : ids.big ∉ [ids.first, ids.second]
  compare_not_mem : ids.compare ∉ [ids.first, ids.second]
  int : c.fastPath = .int → IntSlice program ids

/-- The `int` facts of a comparison with the word fast path. -/
theorem IntSlice.of_word {c : NatComparison} {program : CheckedProgram} {ids : Identifiers}
    (word : c.fastPath = .word) : c.fastPath = .int → IntSlice program ids :=
  fun int => nomatch word.symm.trans int

/-- The identifiers of the `int` fast path in `slicesProgram`: those of `sliceIdentifiers`, with
`lean_scalar_to_int` at `26` and `lean_unbox` at `27`. -/
def intIdentifiers : Identifiers :=
  { sliceIdentifiers with
    scalarToInt := .bit0 (.bit1 (.bit0 (.bit1 .one)))
    unbox := .bit1 (.bit1 (.bit0 (.bit1 .one))) }

/-- The identifiers of the slice of `c` in `slicesProgram`: those of `sliceIdentifiers`, with
the slow path and the comparison at `2` and `3` for `eq`, `11` and `12` for `lt`, `14` and `15`
for `le`, and `17` and `18` for `intEq`; those of `intIdentifiers` with `20` and `21` for
`intLt` and `23` and `24` for `intLe`. -/
def slicesIdentifiers : NatComparison → Identifiers
  | .eq => sliceIdentifiers
  | .lt =>
      { sliceIdentifiers with
        big := .bit1 (.bit1 (.bit0 .one))
        compare := .bit0 (.bit0 (.bit1 .one)) }
  | .le =>
      { sliceIdentifiers with
        big := .bit0 (.bit1 (.bit1 .one))
        compare := .bit1 (.bit1 (.bit1 .one)) }
  | .intEq =>
      { sliceIdentifiers with
        big := .bit1 (.bit0 (.bit0 (.bit0 .one)))
        compare := .bit0 (.bit1 (.bit0 (.bit0 .one))) }
  | .intLt =>
      { intIdentifiers with
        big := .bit0 (.bit0 (.bit1 (.bit0 .one)))
        compare := .bit1 (.bit0 (.bit1 (.bit0 .one))) }
  | .intLe =>
      { intIdentifiers with
        big := .bit1 (.bit1 (.bit1 (.bit0 .one)))
        compare := .bit0 (.bit0 (.bit0 (.bit1 .one))) }

/-- The identifier of the `dec` wrapper of `c` in `slicesProgram`: `10`, `13`, `16`, `19`, `22`
or `25`. -/
def decIdentifier : NatComparison → Clight.Ident
  | .eq => .bit0 (.bit1 (.bit0 .one))
  | .lt => .bit1 (.bit0 (.bit1 .one))
  | .le => .bit0 (.bit0 (.bit0 (.bit0 .one)))
  | .intEq => .bit1 (.bit1 (.bit0 (.bit0 .one)))
  | .intLt => .bit0 (.bit1 (.bit1 (.bit0 .one)))
  | .intLe => .bit1 (.bit0 (.bit0 (.bit1 .one)))

/-- The definitions of the slice of `c` at `slicesIdentifiers c` other than `lean_is_scalar`:
`c.symbol` as the contract's external, the comparison and its `dec` wrapper. -/
def sliceDefinitions (c : NatComparison) : List (Clight.Ident × Clight.GlobDef) :=
  [((slicesIdentifiers c).big, .function (bigFundef objectPointer c.entry.external)),
    ((slicesIdentifiers c).compare,
      .function (.internal (clight1CompareFunction c.fastPath c.operation objectPointer
        (slicesIdentifiers c)))),
    (decIdentifier c,
      .function (.internal (clight1DecFunction objectPointer (slicesIdentifiers c))))]

/-- A checked program with the slices of the comparisons at `slicesIdentifiers`:
`lean_is_scalar`, `lean_scalar_to_int` and `lean_unbox` at `intIdentifiers`, then
`sliceDefinitions` of each member of `all`, and no composite type. -/
def slicesProgram : CheckedProgram where
  input :=
    { compositeTypes := []
      definitions :=
        (sliceIdentifiers.isScalar, .function (AdaptedHeader.isScalarFundef objectPointer)) ::
          (intIdentifiers.scalarToInt, .function (.internal (clight1ScalarToIntFunction
            objectPointer intIdentifiers.unbox intIdentifiers.first
            intIdentifiers.callTemporary))) ::
          (intIdentifiers.unbox, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context unboxEntry.spec)) ::
          all.flatMap sliceDefinitions
      publicNames := all.map decIdentifier
      main := decIdentifier .eq }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- `slicesProgram` has the slice of every comparison `c` at `slicesIdentifiers c`. -/
theorem slice_slicesProgram (c : NatComparison) :
    c.Slice slicesProgram (slicesIdentifiers c) := by
  have included : sliceDefinitions c ⊆ slicesProgram.input.definitions := by
    intro definition member
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.2 ⟨c, by cases c <;> simp [all], member⟩)))
  exact {
    namesNodup := by decide
    isScalarMember := by cases c <;> exact .head _
    bigMember := included (.head _)
    compareMember := included (.tail _ (.head _))
    first_ne_second := by cases c <;> decide
    isScalar_not_mem := by cases c <;> decide
    big_not_mem := by cases c <;> decide
    compare_not_mem := by cases c <;> decide
    int := by
      cases c
      case intLt | intLe =>
        exact fun _ =>
          { scalarToIntMember := .tail _ (.head _)
            unboxMember := .external (.tail _ (.tail _ (.head _)))
            scalarToInt_not_mem := by decide
            unbox_not_mem := by decide
            firstInt_ne_secondInt := by decide }
      all_goals exact IntSlice.of_word rfl }

section Concrete

variable {program : CheckedProgram} {runtime : Runtime.Interface} {c : NatComparison}
  {ids : Identifiers}

/-- The parameter reads of a comparison or `dec` body entered on two values that a ghost reads
in the domain of `c` (`Arguments`, over the concrete model with the Clight1 entry). -/
theorem arguments_of_entry {function : Clight.Function} {ghost : MpzGhost} {x y : Value}
    {a b : Int} {initialMemory bodyMemory : Memory.State}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (parameters_eq : function.parameters = parameters objectPointer ids)
    (entry :
      Clight1FunctionEntry program runtime function [x, y] initialMemory locals temps bodyMemory)
    (readX : c.domain.read ghost initialMemory x = some a)
    (readY : c.domain.read ghost initialMemory y = some b) :
    Arguments (clightModel program runtime) locals bodyMemory objectPointer ids x y := by
  have firstMember :
      ClightSemantics.ParameterValueMember (model := clightModel program runtime) ids.first
        objectPointer x function.parameters [x, y] := by
    rw [parameters_eq]
    exact .head _ _
  have secondMember :
      ClightSemantics.ParameterValueMember (model := clightModel program runtime) ids.second
        objectPointer y function.parameters [x, y] := by
    rw [parameters_eq]
    exact .tail _ _ _ (.head _ _)
  obtain ⟨_, firstLookup, firstRead⟩ :=
    entry.parameterDereference (assignmentSeparation program runtime)
      ((functionEntryLocalBlocksInjective program runtime) entry) firstMember
      (readback_of_read readX)
  obtain ⟨_, secondLookup, secondRead⟩ :=
    entry.parameterDereference (assignmentSeparation program runtime)
      ((functionEntryLocalBlocksInjective program runtime) entry) secondMember
      (readback_of_read readY)
  exact
    { first := fun _ => .lvalue (.local firstLookup) firstRead
      second := fun _ => .lvalue (.local secondLookup) secondRead
      firstCast := cast_of_read readX bodyMemory
      secondCast := cast_of_read readY bodyMemory }

/-- The facts of a comparison body of the slice that do not depend on its branch
(`Environment`, over the concrete model with the Clight1 entry), on two values that a ghost reads
in the domain of `c`: the parameter reads, the two classifications, and the function values of
`lean_is_scalar` and `c.symbol` from the global environment, for either fast path. -/
theorem environment_of_entry (slice : c.Slice program ids) {fastPath : FastPath} {ghost : MpzGhost}
    {x y : Value} {a b : Int} {initialMemory bodyMemory : Memory.State}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      Clight1FunctionEntry program runtime
        (clight1CompareFunction fastPath c.operation objectPointer ids) [x, y] initialMemory
        locals temps bodyMemory)
    (readX : c.domain.read ghost initialMemory x = some a)
    (readY : c.domain.read ghost initialMemory y = some b) :
    Environment (clightModel program runtime) locals bodyMemory objectPointer ids c.entry.external
      x y :=
  let isScalar :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      slice.isScalarMember locals (entry.localAbsent slice.isScalar_not_mem)
  let big :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      slice.bigMember locals (entry.localAbsent slice.big_not_mem)
  { toArguments := arguments_of_entry rfl entry readX readY
    classifyIsScalar := rfl
    classifyBig := rfl
    isScalarFunction := ⟨isScalar.value, isScalar.evaluation, isScalar.findFunction⟩
    bigFunction := ⟨big.value, big.evaluation, big.findFunction⟩ }

/-- The scalar branch (`ScalarBranch`, over the concrete model) of a comparison with the word
fast path on two tagged words that a ghost reads as `a` and `b`, at a runtime that includes the
adapted `lean_is_scalar`: both calls answer `1`, and `x op y` casts to the C `bool` of
`c.test a b`. -/
theorem scalarBranch_of_tagged (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (c : NatComparison) (word : c.fastPath = .word) {ghost : MpzGhost} {x y : Value} {a b : Int}
    {readMemory : Memory.State} (memory : Memory.State)
    (readX : c.domain.read ghost readMemory x = some a)
    (readY : c.domain.read ghost readMemory y = some b)
    (tagged : IsTaggedWord x ∧ IsTaggedWord y) :
    ScalarBranch (clightModel program runtime) memory c.operation objectPointer x y
      (.int (if c.test a b then 1 else 0)) := by
  obtain ⟨wx, rfl, oddX⟩ := tagged.1.exists_long
  obtain ⟨wy, rfl, oddY⟩ := tagged.2.exists_long
  refine
    { first := ⟨_, isScalar.call (.tagged oddX), rfl⟩
      second := ⟨_, _, isScalar.call (.tagged oddY), rfl, rfl⟩
      compare := ⟨_, binary_long program runtime c word wx wy memory, ?_⟩ }
  rw [wordTest_of_read c readX readY]
  cases c.test a b <;> rfl

/-- The heap branch (`HeapBranch`, over the concrete model) on two values that the ghost `ghost`
reads as `a` and `b` at `memory`, not both tagged words, at a runtime that includes the adapted
`lean_is_scalar` and the contracts at `ghost`: the `&&` is false, and the slow path `c.symbol`
returns the C `bool` of `c.test a b` by its contract (`ContractLayer.IncludesOf.exact`). -/
theorem heapBranch_of_not_tagged (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {ghost : MpzGhost} (contracts : ContractLayer.Includes runtime ghost) (c : NatComparison)
    {x y : Value} {a b : Int} {memory : Memory.State}
    (readX : c.domain.read ghost memory x = some a) (readY : c.domain.read ghost memory y = some b)
    (notTagged : ¬ (IsTaggedWord x ∧ IsTaggedWord y)) :
    HeapBranch (clightModel program runtime) memory c.entry.external x y
      (.int (if c.test a b then 1 else 0)) := by
  refine ⟨?_, ⟨_, contracts.exact c.entry_mem_registry
    ⟨x, y, a, b, rfl, notTagged, readX, readY, rfl, rfl⟩, ?_⟩⟩
  · rcases read_shape readX with ⟨wx, rfl, oddX⟩ | ⟨_, rfl⟩
    · rcases read_shape readY with ⟨wy, rfl, oddY⟩ | ⟨_, rfl⟩
      · exact (notTagged ⟨oddX, oddY⟩).elim
      · exact Or.inr ⟨_, isScalar.call (.tagged oddX), rfl, _, _,
          isScalar.call (.heap (by decide)), rfl, rfl⟩
    · exact Or.inl ⟨_, isScalar.call (.heap (by decide)), rfl, rfl⟩
  · cases c.test a b <;> rfl

/--
**The call of `lean_unbox` at either header.** The function of `program` at an identifier `unbox` that
is the header's `lean_unbox` (`UnboxMember`: the external of `unboxEntry`, or the inline-closure
header's body, `Tactic.Header.Unbox.computes_unbox`) has the type of `lean_unbox`, and its call on a
word `w`, at a runtime that includes the contracts at `ghost`, runs from `memory` and every caller
frame back to the caller, which executes `skip` with `w >>> 1` in the temporary, in a memory that
preserves every block of `memory`. The traces do not depend on the caller frame.
-/
theorem UnboxMember.callReturn {unbox : Clight.Ident} (unboxMember : UnboxMember program unbox)
    {ghost : MpzGhost} (contracts : ContractLayer.Includes runtime ghost) (w : UInt64)
    (memory : Memory.State) :
    ∃ fundef : Clight.Fundef, (unbox, .function fundef) ∈ program.input.definitions ∧
      ClightSemantics.fundefType fundef = NatCompareClight.unboxType objectPointer ∧
      ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
        ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
          (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
          (continuation : ClightSemantics.Continuation (clightModel program runtime)),
          ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
            (.calling fundef [.long w]
              (.call (some target) caller callerLocals callerTemps continuation) memory)
            traces
            (.executing caller .skip continuation callerLocals
              (callerTemps.set target (.long (w >>> 1))) finalMemory) := by
  cases unboxMember with
  | external member =>
      exact ⟨_, member, rfl, memory, .refl memory, _, fun _ _ _ _ _ =>
        .cons (.externalFunction (contracts.exact unboxEntry_mem_registry ⟨w, rfl, rfl, rfl⟩))
          (.cons .returnState (.refl _))⟩
  | internal pointer_eq member =>
      obtain ⟨finalMemory, preservation, run⟩ :=
        Tactic.Header.Unbox.computes_unbox (program := program) (runtime := runtime) _ w memory
      obtain ⟨_, stop⟩ := run .stop
      exact ⟨_, member, by rw [← pointer_eq]; rfl, finalMemory, preservation, _,
        fun _ target locals temps continuation =>
          stop.callReturn (some target) _ locals temps continuation⟩

/--
The call of the Clight1 `lean_scalar_to_int` at the identifiers `unbox`, `first` and `temporary`
and the return type `returnType` in the concrete model on a word `w`, where `unbox` is the header's
`lean_unbox` (`UnboxMember`: the external of `unboxEntry`, or the inline-closure header's body,
`Tactic.Header.Unbox.computes_unbox`) and not the parameter `first`, at a runtime that includes the
contracts at `ghost` (`lean_unbox` returns `w >>> 1`): from `memory`, the call from every caller
frame runs back to the caller, which executes `skip` with `returned`, the cast of
`(int)(unsigned)(w >>> 1)` to `returnType`, in the temporary, in a memory that preserves every
block of `memory`. The traces do not depend on the caller frame. At `returnType = int64_t` this is
`lean_scalar_to_int64` (lean.h:1961), whose `returned` is the sign extension
(`scalarToInt64_callReturn`).
-/
theorem scalarToInt_callReturn_at (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {unbox first temporary : Clight.Ident} {returnType : Clight.CType}
    (unboxMember : UnboxMember program unbox)
    (unbox_not_mem : unbox ∉ [first]) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost) (w : UInt64) {returned : Value}
    (returnCast : ∀ memory : Memory.State,
      (clightModel program runtime).cast (.int (Word64.lowWord (w >>> 1))) signedIntType
        returnType memory = some returned)
    (memory : Memory.State) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (clight1ScalarToIntFunction objectPointer unbox first temporary
              returnType)) [.long w]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals (callerTemps.set target returned)
            finalMemory) := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (clight1ScalarToIntFunction objectPointer unbox first temporary returnType) first
      objectPointer (.long w) memory rfl rfl (.pointer _ _)
  obtain ⟨read⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  obtain ⟨_, member, type, unboxMemory, unboxPreservation, _, unboxSteps⟩ :=
    unboxMember.callReturn contracts w bodyMemory
  let unboxFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember namesNodup member
      locals (entry.localAbsent unbox_not_mem)
  obtain ⟨finalMemory, freeLocals, preservation⟩ :=
    Memory.functionEntry_freeLocalsAfterPreservation program runtime entry unboxPreservation
  exact ⟨finalMemory, preservation, NatCompareClight.clight1_scalarToInt_steps_of_unboxSteps entry
    rfl rfl (fun _ => read.evaluation) rfl rfl
    ⟨unboxFunction.value, type ▸ unboxFunction.evaluation, unboxFunction.findFunction⟩ type
    unboxSteps rfl rfl (returnCast _) freeLocals⟩

/--
The call of the Clight1 `lean_scalar_to_int` of the `int` facts `intSlice` in the concrete model
on a word `w`, at a runtime that includes the contracts at `ghost` (`lean_unbox` returns
`w >>> 1`, `unboxEntry`): from `memory`, the call from every caller frame runs back to the caller,
which executes `skip` with `(int)(unsigned)(w >>> 1)` in the temporary, in a memory that
preserves every block of `memory`. The traces do not depend on the caller frame.
-/
theorem scalarToInt_callReturn (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (intSlice : IntSlice program ids) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost) (w : UInt64) (memory : Memory.State) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (clight1ScalarToIntFunction objectPointer ids.unbox ids.first
              ids.callTemporary)) [.long w]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target (.int (Word64.lowWord (w >>> 1)))) finalMemory) :=
  scalarToInt_callReturn_at namesNodup intSlice.unboxMember intSlice.unbox_not_mem contracts w
    (fun _ => rfl) memory

/--
The call of the Clight1 `lean_scalar_to_int64` (lean.h:1961, `clight1ScalarToIntFunction` at the
return type `int64_t`) at the identifiers `unbox`, `first` and `temporary` in the concrete model
on a word `w`, where `unbox` is the header's external `lean_unbox` and not the parameter: the call
from every caller frame runs back to the caller with the sign extension to 64 bits of
`(int)(unsigned)(w >>> 1)` in the temporary (`scalarToInt_callReturn_at`).
-/
theorem scalarToInt64_callReturn (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {unbox first temporary : Clight.Ident}
    (unboxMember :
      (unbox,
          .function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
            unboxEntry.spec)) ∈ program.input.definitions)
    (unbox_not_mem : unbox ∉ [first]) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost) (w : UInt64) (memory : Memory.State) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (clight1ScalarToIntFunction objectPointer unbox first temporary
              (.long .signed Clight.noAttr))) [.long w]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target
              (.long (Word32.toLong .signed (Word64.lowWord (w >>> 1))))) finalMemory) :=
  scalarToInt_callReturn_at namesNodup (.external unboxMember) unbox_not_mem contracts w
    (fun _ => rfl) memory

/--
The call of the Clight1 `lean_nat_eq`, `lean_nat_lt`, `lean_nat_le`, `lean_int_eq`, `lean_int_lt` or
`lean_int_le` of `c` in the concrete model, on two values that the ghost `ghost` reads as `a` and
`b` at every memory that preserves the blocks of `memory`, at a runtime that includes the adapted
`lean_is_scalar` and the contracts at `ghost`: from `memory`, the call from every caller frame runs
back to the caller, which executes `skip` with the C `bool` of `c.test a b` in the temporary, in a
memory that preserves every block of `memory`.
-/
theorem compare_callReturn (slice : c.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost) {x y : Value} {a b : Int}
    (memory : Memory.State)
    (readX : ∀ later, memory.PreservesExistingBlocks later → c.domain.read ghost later x = some a)
    (readY : ∀ later, memory.PreservesExistingBlocks later → c.domain.read ghost later y = some b) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∀ (caller : Clight.Function) (temporary : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ∃ traces, ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.calling (.internal (clight1CompareFunction c.fastPath c.operation objectPointer ids))
              [x, y]
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary (.int (if c.test a b then 1 else 0))) finalMemory) := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    GeneratedMain.Clight1Execution.Entry.binary_nonempty program runtime
      (clight1CompareFunction c.fastPath c.operation objectPointer ids) ids.first ids.second
      objectPointer objectPointer x y memory rfl rfl slice.first_ne_second (.pointer _ _)
      (.pointer _ _)
  have entryPreservation := Memory.functionEntry_preservesExistingBlocks program runtime entry
  have readX₀ := readX memory (Memory.State.PreservesExistingBlocks.refl memory)
  have readY₀ := readY memory (Memory.State.PreservesExistingBlocks.refl memory)
  have environment := environment_of_entry slice entry readX₀ readY₀
  by_cases tagged : IsTaggedWord x ∧ IsTaggedWord y
  · cases fast : c.fastPath with
    | word =>
        rw [fast] at entry
        obtain ⟨finalMemory, freeLocals, preservation⟩ :=
          Memory.functionEntry_freeLocals program runtime entry
        exact ⟨finalMemory, preservation,
          fun caller temporary callerLocals callerTemps continuation =>
            clight1_compare_scalar_steps entry environment
              (scalarBranch_of_tagged isScalar c fast bodyMemory readX₀ readY₀
                tagged)
              freeLocals caller temporary callerLocals callerTemps continuation⟩
    | int =>
        rw [fast] at entry
        have intSlice := slice.int fast
        obtain ⟨wx, rfl, oddX⟩ := tagged.1.exists_long
        obtain ⟨wy, rfl, oddY⟩ := tagged.2.exists_long
        obtain ⟨firstMemory, firstPreservation, firstTraces, firstCall⟩ :=
          scalarToInt_callReturn slice.namesNodup intSlice contracts wx bodyMemory
        obtain ⟨secondMemory, secondPreservation, secondTraces, secondCall⟩ :=
          scalarToInt_callReturn slice.namesNodup intSlice contracts wy firstMemory
        obtain ⟨secondRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
          (by exact .tail _ _ _ (.head _ _)) (readback_of_read readY₀)
        have secondAgain :=
          Laws.LocalRead.afterEntryPreservation entry secondRead firstPreservation
        obtain ⟨finalMemory, freeLocals, preservation⟩ :=
          Memory.functionEntry_freeLocalsAfterPreservation program runtime entry
            (firstPreservation.trans secondPreservation)
        let scalarToInt :=
          (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
            slice.namesNodup intSlice.scalarToIntMember locals
            (entry.localAbsent intSlice.scalarToInt_not_mem)
        let scalarToIntAgain :=
          (Laws.globalEnvironment program runtime firstMemory).resolveFunctionMember
            slice.namesNodup intSlice.scalarToIntMember locals
            (entry.localAbsent intSlice.scalarToInt_not_mem)
        refine ⟨finalMemory, preservation,
          fun caller temporary callerLocals callerTemps continuation =>
            clight1_compare_int_steps entry environment
              ⟨_, isScalar.call (.tagged oddX), rfl⟩ ⟨_, _, isScalar.call (.tagged oddY), rfl, rfl⟩
              rfl scalarToInt.evaluation scalarToIntAgain.evaluation scalarToInt.findFunction rfl
              (fun temps continuation => firstCall _ _ _ temps continuation)
              (fun _ => secondAgain.evaluation) (cast_of_read readY₀ firstMemory)
              (fun temps continuation => secondCall _ _ _ temps continuation)
              intSlice.firstInt_ne_secondInt
              ⟨_, binary_int program runtime c fast wx wy secondMemory, ?_⟩ freeLocals caller
              temporary callerLocals callerTemps continuation⟩
        rw [wordTest_of_read c readX₀ readY₀]
        cases c.test a b <;> rfl
  · obtain ⟨finalMemory, freeLocals, preservation⟩ :=
      Memory.functionEntry_freeLocals program runtime entry
    exact ⟨finalMemory, preservation,
      fun caller temporary callerLocals callerTemps continuation =>
        clight1_compare_heap_steps entry environment
          (heapBranch_of_not_tagged isScalar contracts c (readX bodyMemory entryPreservation)
            (readY bodyMemory entryPreservation)
            tagged)
          freeLocals caller temporary callerLocals callerTemps continuation⟩

/--
The call of the Clight1 `lean_nat_dec_eq`, `lean_nat_dec_lt`, `lean_nat_dec_le` or
`lean_int_dec_eq` in the concrete model, under the slice of `c`, on two values that the ghost
`ghost` reads as `a` and `b` at every memory that preserves the blocks of `memory`, at a runtime
that includes the adapted `lean_is_scalar` and the contracts at `ghost`: from `memory`, the call
from every caller frame runs back to the caller, which executes `skip` with the `uint8_t` of
`c.test a b` in the temporary, in a memory that preserves every block of `memory`.
-/
theorem dec_callReturn (slice : c.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost) {x y : Value} {a b : Int}
    (memory : Memory.State)
    (readX : ∀ later, memory.PreservesExistingBlocks later → c.domain.read ghost later x = some a)
    (readY : ∀ later, memory.PreservesExistingBlocks later → c.domain.read ghost later y = some b) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∀ (caller : Clight.Function) (temporary : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ∃ traces, ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.calling (.internal (clight1DecFunction objectPointer ids)) [x, y]
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary (.int (if c.test a b then 1 else 0))) finalMemory) := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    GeneratedMain.Clight1Execution.Entry.binary_nonempty program runtime
      (clight1DecFunction objectPointer ids) ids.first ids.second objectPointer objectPointer x y
      memory rfl rfl slice.first_ne_second (.pointer _ _) (.pointer _ _)
  have entryPreservation := Memory.functionEntry_preservesExistingBlocks program runtime entry
  let compare :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      slice.compareMember locals (entry.localAbsent slice.compare_not_mem)
  obtain ⟨callMemory, callPreservation, call⟩ :=
    compare_callReturn slice isScalar contracts bodyMemory
      (fun later preserved => readX later (entryPreservation.trans preserved))
      (fun later preserved => readY later (entryPreservation.trans preserved))
  obtain ⟨finalMemory, freeLocals, preservation⟩ :=
    Memory.functionEntry_freeLocalsAfterPreservation program runtime entry callPreservation
  refine ⟨finalMemory, preservation,
    fun caller temporary callerLocals callerTemps continuation => ?_⟩
  refine clight1_dec_steps entry (arguments_of_entry rfl entry (readX memory
    (Memory.State.PreservesExistingBlocks.refl memory))
    (readY memory (Memory.State.PreservesExistingBlocks.refl memory))) rfl compare.evaluation
    compare.findFunction rfl
    (fun continuation => call _ _ _ _ continuation) ?_ freeLocals caller temporary callerLocals
    callerTemps continuation
  cases c.test a b <;> rfl

end Concrete

section Refinement

variable {program : CheckedProgram} {runtime : Runtime.Interface} {c : NatComparison}
  {ids : Identifiers}

/--
**The `dec` wrapper refines the source comparison under every invariant that ties the ghost and
that the call keeps.** Under the slice of `c`, at a runtime that includes the adapted
`lean_is_scalar` and the contracts at a ghost `ghost`, for an invariant `good` of the world, the
source state and the memory such that
* `good` at a world that `AllocationStateRelation` relates to a memory gives that `ghost` ties the
  heap at every memory that preserves the blocks of that memory (`tied`), and
* `good` at such a world gives `good` at every world that extends it and at every memory that
  preserves the blocks of that memory (`keeps`),
a source step of `Nat.decEq`, `Nat.decLt`, `Nat.decLe` or `Int.decEq` (`c.source`) on `[va, vb]`
from `state` to `finalState` with the result `result` has a `ClightCallRunAt good` of the Clight1
`dec` wrapper of `c`. The memory-reading invariant `MpzTied ghost entry` of a ghost with the frame
law (`MpzGhost.Framed`) has both premises: the call changes no existing block, and a source
address maps to a valid block (`AllocationStateRelation.heapBlockValid`).
-/
theorem clightCallRunAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (slice : c.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (tied : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → memory.PreservesExistingBlocks laterMemory →
          ghost.Ties allocation state.heap laterMemory)
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (step : Source.Model.Prim c.source [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds (clight1DecFunction objectPointer ids)
      resultTyped [va, vb] state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds valid related _
  obtain ⟨a, b, ha, hb, rfl, rfl⟩ := prim_inv step
  obtain ⟨x, y, rfl, relatedX, relatedY⟩ :
      ∃ x y, argumentValues = [x, y] ∧ allocation.ValueRelation va x ∧
        allocation.ValueRelation vb y := by
    cases related with
    | cons relatedX rest =>
        cases rest with
        | cons relatedY rest =>
            cases rest
            exact ⟨_, _, rfl, relatedX, relatedY⟩
  have readX : ∀ later, memory.PreservesExistingBlocks later →
      c.domain.read ghost later x = some a :=
    fun _ preserved => c.domain.read_of_rep (tied relation holds preserved) ha relatedX
  have readY : ∀ later, memory.PreservesExistingBlocks later →
      c.domain.read ghost later y = some b :=
    fun _ preserved => c.domain.read_of_rep (tied relation holds preserved) hb relatedY
  obtain ⟨finalMemory, preservation, run⟩ :=
    dec_callReturn slice isScalar contracts memory readX readY
  obtain ⟨traces, steps⟩ := run caller temporary callerLocals callerTemps continuation
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ := relation.preserveTarget preservation
  exact ⟨_, finalMemory, laterAllocation, traces, steps, extension,
    preservation.preservesReservedBlocks valid, laterRelation,
    keeps relation holds extension preservation, boolResult_related laterAllocation _, typed⟩

/-- The comparison whose source extern is the canonical name of `name` (`NatComparison.source`,
`Source.canonical`: the extern with the C function of `name`), if any. -/
def ofSource? (name : Lean.Name) : Option NatComparison :=
  all.find? fun c => c.source = Source.canonical name

/-- `ofSource?` finds the comparison of the canonical name. -/
theorem source_of_ofSource? {name : Lean.Name} {c : NatComparison}
    (found : ofSource? name = some c) : c.source = Source.canonical name := by
  unfold ofSource? at found
  simpa using List.find?_some found

/-- A source step of a comparison takes two arguments. -/
theorem prim_arguments {c : NatComparison} {arguments : List SourceValue}
    {state finalState : CertiLean.Runtime.State} {result : SourceValue}
    (step : Source.Model.Prim c.source arguments state finalState result) :
    ∃ va vb, arguments = [va, vb] := by
  generalize named : c.source = name at step
  cases step with
  | row call =>
      subst named
      cases c <;> exact absurd (Source.Model.rowCall?_mem call) (by decide +kernel)
  | intOfNat | usizeToNat | uint64ToNat => cases c <;> exact absurd named (by decide)
  | intArith => cases c <;> exact absurd named (Source.Model.IntOp.name_ne (by decide +kernel))
  | uintToNat kindNamed =>
      subst named
      cases c <;>
        exact absurd (Source.ScalarKind.mem_narrowToNatNames kindNamed) (by decide +kernel)
  | uintOfNat kindNamed =>
      subst named
      cases c <;> exact absurd (Source.ScalarKind.ofNatName_mem kindNamed) (by decide +kernel)
  | intOfInt kindNamed =>
      subst named
      cases c <;> exact absurd (Source.ScalarKind.ofIntName_mem kindNamed) (by decide +kernel)
  | uintOfBitVec kindNamed =>
      subst named
      cases c <;> exact absurd (Source.ScalarKind.ofBitVecName_mem kindNamed) (by decide +kernel)
  | cAlias canonical ne _ =>
      subst named canonical
      cases c <;> exact absurd (by decide +kernel) ne
  | intNatAbs => cases c <;> exact absurd named (by decide)
  | _ => exact ⟨_, _, rfl⟩

/-- The Clight functions of the comparisons `selected`: every name whose canonical name is the
source extern of a comparison `c` with `selected c` (`Nat.ble` for `.le`) maps to the Clight1
`dec` wrapper of `c` over the identifiers `ids c`, and no other name maps to a function. -/
def functions (selected : NatComparison → Bool) (ids : NatComparison → Identifiers) :
    Lean.Name → Option Clight.Function :=
  fun name =>
    ((ofSource? name).filter selected).map fun c => clight1DecFunction objectPointer (ids c)

/--
**The comparisons refine on the call route under an invariant of their calls.** For an invariant
`good` of the world, the source state and the memory, comparisons `selected` whose `dec` wrappers
over the identifiers `ids c` run every source step of their source externs under `good` with every
result predicate that holds of the result (`runs`), and every module `P` that declares no name
whose canonical name is the source extern of a comparison (`undeclared`), the typed calls of the
modeled externs (`Source.Model.prim`) refine over `functions selected ids` under `good`
(`CallsRefineAt good`): a call of a comparison, or of another constant with its C function
(`Source.Model.Prim.toCanonical`), keeps the state, and `runs` runs it on Clight.
`callsRefineAt_prim` is the instance at `MpzTied ghost entry` (`clightCallRunAt`).
-/
theorem callsRefineAt_of_runs
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {selected : NatComparison → Bool} {ids : NatComparison → Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (runs : ∀ c : NatComparison, selected c = true →
      ∀ {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State},
        Source.Model.Prim c.source [va, vb] state finalState result → resultTyped result →
          ClightCallRunAt good program runtime projectionIds
            (clight1DecFunction objectPointer (ids c)) resultTyped [va, vb] state finalState
            result)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, ∀ c : NatComparison, Source.canonical d.name ≠ c.source) :
    CallsRefineAt good program runtime projectionIds P (functions selected ids)
      Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  obtain ⟨c, found, rfl⟩ := Option.map_eq_some_iff.1 mapped
  obtain ⟨found, chosen⟩ := Option.filter_eq_some_iff.1 found
  have named := source_of_ofSource? found
  have step : Source.Model.Prim c.source arguments state finalState result := by
    rw [named]
    exact Source.Model.Prim.toCanonical call
  obtain ⟨va, vb, rfl⟩ := prim_arguments step
  obtain ⟨_, _, _, _, rfl, _⟩ := prim_inv step
  refine ⟨fun _ => rfl, runs c chosen step ?_⟩
  rintro ⟨d, member, declared⟩
  exact (undeclared d member c (by rw [declared]; exact named.symm)).elim

/--
**The comparisons refine on the call route under the memory-reading invariant.** For identifiers
`ids c` of every comparison `c` of `selected` under its slice of `program`, at a runtime that
includes the adapted `lean_is_scalar` and the contracts at a ghost `ghost` with the frame law
(`MpzGhost.Framed`), every entry world `entry`, and every module `P` that declares no name whose
canonical name is the source extern of a comparison (`undeclared`), the typed calls of the modeled
externs (`Source.Model.prim`) refine over `functions selected ids` under `MpzTied ghost entry`
(`CallsRefineAt`): `callsRefineAt_of_runs` at the runs of `clightCallRunAt`, whose premises
`MpzTied.of_preservesExistingBlocks` gives (the call keeps every existing block). It is the call
premise of `CalleeBodyReady.framedLocatedRecursive_mpzTied` for the comparisons, for every program
with the slices; `slice_slicesProgram` is a program with all six.
-/
theorem callsRefineAt_prim {selected : NatComparison → Bool} {ids : NatComparison → Identifiers}
    (slices : ∀ c : NatComparison, selected c = true → c.Slice program (ids c))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost} (framed : ghost.Framed)
    (contracts : ContractLayer.Includes runtime ghost) {entry : BlockAllocation}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, ∀ c : NatComparison, Source.canonical d.name ≠ c.source) :
    CallsRefineAt (MpzTied ghost entry) program runtime projectionIds P (functions selected ids)
      Source.Model.prim :=
  callsRefineAt_of_runs
    (fun c chosen => clightCallRunAt (slices c chosen) isScalar contracts
      (fun _ _ _ _ relation tied preserved =>
        (MpzTied.of_preservesExistingBlocks framed relation tied (BlockAllocation.Extends.refl _)
          preserved).2)
      (MpzTied.of_preservesExistingBlocks framed))
    undeclared

end Refinement

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison
