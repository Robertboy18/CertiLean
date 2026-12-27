/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.Scalar
public import CertiLean.Contract.Rows.Inline.ToNat
public import CertiLean.Runtime.Header.OfNatHeap

/-!
# The conversions of numbers to words

The claims of `lean_uintN_of_nat`, `lean_intN_of_nat` and `lean_intN_of_int` for every number. A
tagged number is unboxed and converted. A big one goes to `lean_uintN_of_big_nat` or
`lean_intN_of_big_int`, whose contracts (`Contract.Number.bigNat`, `Contract.BigWord.bigIntTo`) are
premises: they return the low bits of the number.

The body of `lean_uintN_of_nat` serves `UIntN.ofNat` and the externs that take a proof of the
range, `UIntN.ofNatLT`, `USize.ofNat32` and `Char.ofNatAux`, whose C function does not take the
proof. Its run (`nat_returned_of`) is at all identifiers and also holds in the programs of the LP64
header, where `lean_unbox` is an external function; the number table takes it from here
(`Tactic.Header.OfNatLT.run`).

The rows of `USize.ofNat`, `ISize.ofNat` and `ISize.ofInt` have the premise
`System.Platform.numBits = 64` of the 64-bit targets, where the word of a number is its residue
modulo `2 ^ 64`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.OfNat

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat (clightKind resultValue)
open CertiLean.CompCert.V318.Concrete.Runtime.Contract.BigWord (bigIntTo signedValue)
open CertiLean.CompCert.V318.Concrete.Runtime.Contract.Number (bigNat bigNat_rule)
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Source.Model (IntSmall intPayload)
open CertiLean.Tactic.Header.Inline renaming objectPointer → pointer

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The names of a kind. -/
abbrev names (kind : Source.ScalarKind) : OfNatClight.Identifiers :=
  OfNatClight.identifiersOf (clightKind kind) cName

/-- `lean_scalar_to_int64`. -/
def scalarToInt64 : Clight.Ident × Clight.GlobDef :=
  (cName NatCompareClight.scalarToInt64Name, .function (.internal
    (NatCompareClight.clight1ScalarToIntFunction pointer (cName NatCompareClight.unboxName)
      (cName "a") (cName UIntHeaderClight.temporaryName) ScalarClight.signedLongType)))

/-- The three bodies of a kind: from a natural number to the unsigned or the signed type, and from
an integer to the signed type. -/
inductive Body
  | nat
  | signedNat
  | int

/-- The C code. -/
def code (body : Body) (kind : Source.ScalarKind) : Code :=
  match body with
  | .nat => {
      symbol := (clightKind kind).symbol
      function := OfNatClight.clight1OfNatFunction (clightKind kind) pointer (names kind)
      callees := [isScalar, unbox, (cName (clightKind kind).bigSymbol, .function
        (RuntimeHeaderClight.externalFundef LP64ClightContext.context (bigNat kind).spec))]
      contracts := [bigNat kind] }
  | .signedNat => {
      symbol := (clightKind kind).intSymbol
      function := OfNatClight.clight1IntOfNatFunction (clightKind kind) pointer (names kind)
      callees := [isScalar, unbox, big]
      contracts := [bigIntTo kind] }
  | .int => {
      symbol := (clightKind kind).ofIntSymbol
      function := OfNatClight.clight1IntOfNatFunction (clightKind kind) pointer (names kind)
        (OfNatClight.ofIntInner (clightKind kind) (cName NatCompareClight.scalarToInt64Name))
      callees := [isScalar, scalarToInt64, big, unbox]
      contracts := [bigIntTo kind] }
where
  /-- `lean_intN_of_big_int`. -/
  big : Clight.Ident × Clight.GlobDef :=
    (cName (clightKind kind).intBigSymbol, .function
      (RuntimeHeaderClight.externalFundef LP64ClightContext.context (bigIntTo kind).spec))

theorem sound (body : Body) (kind : Source.ScalarKind) : (code body kind).Sound where
  names := by cases body <;> cases kind <;> decide +kernel
  placed := by cases body <;> cases kind <;> decide +kernel
  foreign := by cases body <;> cases kind <;> decide +kernel

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {memory : Memory.State}

/-- The residue modulo `2 ^ 64` of an integer, as a natural number. -/
abbrev residue (i : Int) : Nat := (i % 2 ^ 64).toNat

/-- The word of a kind of a natural number is that of its residue modulo `2 ^ 64`. -/
theorem resultValue_residue (kind : Source.ScalarKind) (n : Nat) :
    resultValue kind (residue n) = resultValue kind n := by
  have eq : residue n = n % 2 ^ 64 := by unfold residue; omega
  rw [eq]
  cases kind <;> simp only [resultValue, Value.int.injEq, Value.long.injEq]
  · exact congrArg _ (UInt8.toNat_inj.mp (by simp only [UInt8.toNat_ofNat']; omega))
  · exact congrArg _ (UInt16.toNat_inj.mp (by simp only [UInt16.toNat_ofNat']; omega))
  · exact UInt32.toNat_inj.mp (by simp only [UInt32.toNat_ofNat']; omega)
  · exact UInt64.toNat_inj.mp (by simp only [UInt64.toNat_ofNat']; omega)
  · exact UInt64.toNat_inj.mp (by simp only [UInt64.toNat_ofNat']; omega)

/-- The conversion of the 64-bit word of an integer to the signed type is the signed value of the
integer, whether the word has the unsigned or the signed 64-bit type. -/
theorem signedValue_narrow (kind : Source.ScalarKind) (i : Int) (m : Memory.State) :
    (clightModel program runtime).cast (.long (UInt64.ofNat (residue i))) ScalarClight.uint64Type
        (clightKind kind).signedType m = some (signedValue kind i) ∧
      (clightModel program runtime).cast (.long (UInt64.ofNat (residue i)))
        (.long .signed Clight.noAttr) (clightKind kind).signedType m =
          some (signedValue kind i) := by
  obtain ⟨narrowed, narrow, -⟩ := Contract.OfNat.intOfNat_casts program runtime m kind (residue i)
  have same : narrowed = signedValue kind i := by
    cases kind <;> exact (Option.some.inj narrow).symm
  subst same
  refine ⟨narrow, .trans ?_ narrow⟩
  generalize UInt64.ofNat (residue i) = w
  cases kind <;> rfl

/-- The signed value of an integer keeps its type in an assignment, and its conversion to the
unsigned type is the word of the integer. -/
theorem signedValue_casts (kind : Source.ScalarKind) (i : Int) :
    (∀ m, (clightModel program runtime).cast (signedValue kind i) (clightKind kind).signedType
        (clightKind kind).signedType m = some (signedValue kind i)) ∧
      ∀ m, (clightModel program runtime).cast (signedValue kind i) (clightKind kind).signedType
        (clightKind kind).width.type m = some (resultValue kind (residue i)) := by
  obtain ⟨narrowed, narrow, widen⟩ :=
    Contract.OfNat.intOfNat_casts program runtime Memory.empty kind (residue i)
  cases (narrow.symm.trans (signedValue_narrow kind i Memory.empty).1)
  exact ⟨(Laws.byValueAssignment program runtime).castedAfterCast narrow, widen⟩

/-- The value of the big branch of `lean_uintN_of_nat` after the promotion of the conditional and
the conversion to the result type. -/
theorem promoted_casts (kind : Source.ScalarKind) (n : Nat) (m : Memory.State) :
    ∃ promoted, (clightModel program runtime).cast (resultValue kind n)
        (clightKind kind).width.type (clightKind kind).width.operationType m = some promoted ∧
      (clightModel program runtime).cast promoted (clightKind kind).width.operationType
        (clightKind kind).width.type m = some (resultValue kind n) := by
  cases kind
  · exact ⟨_, rfl, congrArg (fun u => some (Value.int u))
      ((Tactic.Header.UInt32.cast_i8_unsigned _).trans (by simp))⟩
  · exact ⟨_, rfl, congrArg (fun u => some (Value.int u))
      ((Tactic.Header.UInt32.cast_i16_unsigned _).trans (by simp))⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

/-- The object that a body takes, as `lean_object *`. -/
theorem object_casts {x : Value} (object : (∃ w, x = .long w) ∨ ∃ block, x = .pointer block Offset.zero)
    (m : Memory.State) : (clightModel program runtime).cast x pointer pointer m = some x := by
  rcases object with ⟨w, rfl⟩ | ⟨block, rfl⟩ <;> rfl

/-- The value of the scalar branch of `lean_uintN_of_nat`. -/
theorem scalarValue_value {kind : OfNatClight.Kind} {var : Reader} {t : Clight.Ident}
    {temps : TempEnvironment (clightModel program runtime)} {m : Memory.State} {w : UInt64}
    {converted : Value}
    (casts : OfNatClight.ScalarCasts (clightModel program runtime) kind m (.long w) converted) :
    value? program runtime var (temps.set t (.long w)) m
      (OfNatClight.scalarValue kind (.tempVariable t ScalarClight.uint64Type)) =
        some converted := by
  unfold OfNatClight.ScalarCasts at casts
  unfold OfNatClight.scalarValue
  cases narrow : kind.narrow with
  | none =>
    rw [narrow] at casts
    exact (value?_cast _ (value?_set ..)).trans casts
  | some type =>
    rw [narrow] at casts
    obtain ⟨narrowed, first, second⟩ := casts
    exact (value?_cast _ ((value?_cast _ (value?_set ..)).trans first)).trans second

/-- A number that a body takes: the tagged word of a small one, or a pointer to an object. -/
theorem nat_shape {n : Nat} {x : Value} (reads : ghost.natOf memory x = some n) :
    (n < Source.Model.bound ∧ x = .long (taggedWord n)) ∨ ∃ block, x = .pointer block Offset.zero := by
  rcases Contract.NatComparison.natOf_shape reads with ⟨w, rfl, odd, -⟩ | object
  · obtain ⟨small, same⟩ := Contract.NatArith.tagged_of_natOf odd reads
    exact .inl ⟨small, congrArg Value.long same⟩
  · exact .inr object

/-- An integer that a body takes: the tagged payload of a small one, or a pointer to an object. -/
theorem int_shape {i : Int} {x : Value} (reads : ghost.intOf memory x = some i) :
    (IntSmall i ∧ x = .long (taggedWord (intPayload i))) ∨
      ∃ block, x = .pointer block Offset.zero := by
  rcases Contract.NatComparison.read_shape (c := .intEq) reads with ⟨w, rfl, odd⟩ | object
  · obtain ⟨small, same⟩ := Contract.IntArith.tagged_of_intOf odd reads
    exact .inl ⟨small, congrArg Value.long same⟩
  · exact .inr object

/-- **`lean_uintN_of_nat` returns the word of every number**, at all identifiers and in every
program with distinct definition names that has `lean_is_scalar` and `lean_unbox` there: the body of
the inline header, or the external function of the LP64 header with its contract
(`Contract.unboxEntry`). A number that is an object also needs the helper `lean_uintN_of_big_nat`
with its contract (`large`). -/
theorem nat_returned_of {kind : Source.ScalarKind} {names : OfNatClight.Identifiers}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (layer : IsScalarRuntimeLayer.Includes runtime)
    (isScalarMember : (names.isScalar, isScalar.2) ∈ program.input.definitions)
    (isScalar_not_mem : names.isScalar ∉ [names.argument])
    (unboxMember : (names.unbox, unbox.2) ∈ program.input.definitions ∨
      (names.unbox, NatArithRun.unboxDefinition false) ∈ program.input.definitions ∧
        ContractLayer.Includes runtime ghost)
    (unbox_not_mem : names.unbox ∉ [names.argument])
    {n : Nat} {x : Value}
    (large : (∃ block, x = .pointer block Offset.zero) →
      (names.big, .function
        (RuntimeHeaderClight.externalFundef LP64ClightContext.context (bigNat kind).spec)) ∈
          program.input.definitions ∧
      names.big ∉ [names.argument] ∧ ContractLayer.IncludesOf [bigNat kind] runtime ghost)
    (passed : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ghost.natOf later x = some n) :
    Returned program runtime (OfNatClight.clight1OfNatFunction (clightKind kind) pointer names)
      [x] memory (fun _ v => v = resultValue kind n) := by
  rcases nat_shape (passed memory (.refl _)) with ⟨small, rfl⟩ | ⟨block, rfl⟩
  · refine returned_of_bodyRuns (List.pairwise_singleton _ _)
      (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
      ⟨fun _ => rfl, trivial⟩ fun {_ temps bodyMemory} entered _ => ?_
    have read : declaredParameterValue? (V := Value)
        (OfNatClight.clight1OfNatFunction (clightKind kind) pointer names).parameters
        [.long (taggedWord n)] names.argument pointer = some (.long (taggedWord n)) :=
      declaredParameterValue?_cons_self _ _ StringSize.objectPointer_declarationTypeBEq
    have arguments (temps : TempEnvironment (clightModel program runtime)) (m : Memory.State) :
        values? program runtime (declaredParameterValue? (OfNatClight.clight1OfNatFunction
          (clightKind kind) pointer names).parameters [.long (taggedWord n)]) temps m
          [.variable names.argument pointer] [pointer] = some [.long (taggedWord n)] := by
      simp only [values?, value?, read, Clight.Expr.typeOf]
      rfl
    refine .sequence (.sequence (.sequence (.next (.external
      ⟨nodup, isScalarMember, by exact isScalar_not_mem⟩ (arguments _ _)
      (.refl _ _) (layer.call (.tagged (MpzGhost.taggedWord_odd small)))
      (.next ?_)))))
    refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
      (value?_set ..) rfl ?_
    have shifted := Contract.OfNat.taggedWord_shiftRight small
    have converted := fun m => Contract.OfNat.ofNat_casts program runtime m kind n
    rcases unboxMember with body | ⟨external, registry⟩
    · obtain ⟨v, after, preserved, rfl, run⟩ :=
        (Unbox.computes_unbox (program := program) (runtime := runtime)
          Program.GeneratedMainInlineHeader.identifiers (taggedWord n)).returned bodyMemory
          (R := fun _ v => v = .long (UInt64.ofNat n)) fun _ => congrArg Value.long shifted
      obtain ⟨_, scalarCasts, returnCast⟩ := converted after
      exact .sequence (.sequence (.next (.callBack
        ⟨nodup, body, by exact unbox_not_mem⟩ (arguments _ _)
        (preserved.outside _) run (.next (.setTemp (scalarValue_value scalarCasts)
          (.next (.return (value?_set ..) returnCast fun _ _ => rfl)))))))
    · have run := registry.exact Contract.unboxEntry_mem_registry (memory := bodyMemory)
        ⟨taggedWord n, rfl, rfl, rfl⟩
      rw [shifted] at run
      obtain ⟨_, scalarCasts, returnCast⟩ := converted bodyMemory
      exact .sequence (.sequence (.next (.external
        ⟨nodup, external, by exact unbox_not_mem⟩ (arguments _ _)
        (.refl _ _) run (.next (.setTemp (scalarValue_value scalarCasts)
          (.next (.return (value?_set ..) returnCast fun _ _ => rfl)))))))
  · obtain ⟨bigMember, big_not_mem, contracts⟩ := large ⟨block, rfl⟩
    obtain ⟨locals, _, bodyMemory, entered⟩ :=
      Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
        (OfNatClight.clight1OfNatFunction (clightKind kind) pointer names) names.argument pointer
        (.pointer block Offset.zero) memory rfl rfl (.pointer _ _)
    obtain ⟨final, freeLocals, preserved⟩ :=
      Memory.functionEntry_freeLocals program runtime entered
    obtain ⟨read⟩ := Laws.GeneratedMain.Clight1Execution.Parameters.selected_nonempty entered
      (by exact .head _ _)
      ((Laws.byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
    let test := (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      nodup isScalarMember locals (entered.localAbsent isScalar_not_mem)
    let helper := (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      nodup bigMember locals (entered.localAbsent big_not_mem)
    obtain ⟨_, promote, returnCast⟩ :=
      promoted_casts (program := program) (runtime := runtime) kind n bodyMemory
    obtain ⟨_, run⟩ := OfNatClight.clight1_ofNat_big_steps entered
      (fun _ => read.evaluation) rfl rfl test.evaluation test.findFunction
      (layer.call (.heap (by decide))) rfl rfl helper.evaluation helper.findFunction
      (contracts.exact (List.mem_singleton_self _) (bigNat_rule
        (passed bodyMemory (Memory.functionEntry_preservesExistingBlocks program runtime entered))))
      promote returnCast freeLocals
    exact ⟨_, final, preserved, rfl, fun _ _ _ _ _ => ⟨_, run _ _ _ _ _⟩⟩

/-- `lean_uintN_of_nat` on every number in a program of the inline header: the word of the
number. -/
theorem nat_returned {kind : Source.ScalarKind}
    (setting : Setting (code .nat kind) program runtime ids ghost memory) {n : Nat}
    {x : Value} (passed : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ghost.natOf later x = some n) :
    Returned program runtime (code .nat kind).function [x] memory
      (fun _ v => v = resultValue kind n) :=
  nat_returned_of setting.within.nodup setting.data.isScalar (setting.within.callee (.head _))
    (by cases kind <;> decide +kernel) (.inl (setting.within.callee (.tail _ (.head _))))
    (by cases kind <;> decide +kernel)
    (fun _ => ⟨setting.within.callee (.tail _ (.tail _ (.head _))),
      by cases kind <;> decide +kernel, setting.contracts⟩) passed

/-- Run the branch selected by the representation. Only a tagged argument
requires the inner scalar helper to have a definition in the program. -/
private theorem signed_branches {kind : Source.ScalarKind} {inner : OfNatClight.Inner}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (layer : IsScalarRuntimeLayer.Includes runtime)
    (isScalarMember : isScalar ∈ program.input.definitions)
    (bigMember : code.big kind ∈ program.input.definitions)
    (contracts : ContractLayer.IncludesOf [bigIntTo kind] runtime ghost) {i : Int} {x : Value}
    (shape : (∃ w, x = .long w ∧ w % 2 = 1 ∧ ∃ callee,
      (inner.function, .function (.internal callee)) ∈ program.input.definitions ∧
      functionType callee = inner.type pointer ∧
      inner.function ∉ [(names kind).argument, (names kind).intResult] ∧
      (∀ (var : Reader) (temps : TempEnvironment (clightModel program runtime)) m,
        ∃ u, value? program runtime var (temps.set (names kind).unboxTemporary
            (.long (UInt64.ofNat (residue i)))) m
            (inner.value (clightKind kind) (.tempVariable (names kind).unboxTemporary inner.result)) =
              some u ∧
          (clightModel program runtime).cast u
            (inner.value (clightKind kind)
              (.tempVariable (names kind).unboxTemporary inner.result)).typeOf
            (clightKind kind).signedType m = some (signedValue kind i)) ∧
      ∀ m : Memory.State, Returned program runtime callee [x] m
        fun _ v => v = .long (UInt64.ofNat (residue i))) ∨
      ∃ block, x = .pointer block Offset.zero ∧
        ∀ later : Memory.State, memory.PreservesExistingBlocks later →
          ghost.intOf later x = some i) :
    Returned program runtime
      (OfNatClight.clight1IntOfNatFunction (clightKind kind) pointer (names kind) inner) [x] memory
      (fun _ v => v = resultValue kind (residue i)) := by
  have casts := object_casts (program := program) (runtime := runtime) (x := x) <|
    shape.imp (fun ⟨w, same, _⟩ => ⟨w, same⟩) fun ⟨block, same, _⟩ => ⟨block, same⟩
  obtain ⟨assignCast, returnCast⟩ :=
    signedValue_casts (program := program) (runtime := runtime) kind i
  have resultCast := (Laws.byValueAssignment program runtime).castedAfterCast
    (returnCast Memory.empty)
  have byValue : ClightSemantics.ByValueType (clightKind kind).signedType := by
    cases kind <;> first | exact .int _ _ _ | exact .long _ _
  have sameType : Program.declarationTypeBEq (clightKind kind).signedType
      (clightKind kind).signedType = true := by cases kind <;> rfl
  refine returned_of_bodyRuns (show ([(names kind).argument, (names kind).intResult]).Nodup by
      cases kind <;> decide +kernel)
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨casts, trivial⟩ fun {_ temps bodyMemory} entered _ => ?_
  have read : declaredParameterValue? (V := Value)
      (OfNatClight.clight1IntOfNatFunction (clightKind kind) pointer (names kind) inner).parameters
      [x] (names kind).argument pointer = some x :=
    declaredParameterValue?_cons_self _ _ StringSize.objectPointer_declarationTypeBEq
  have arguments (temps : TempEnvironment (clightModel program runtime)) (m : Memory.State) :
      values? program runtime (declaredParameterValue? (OfNatClight.clight1IntOfNatFunction
        (clightKind kind) pointer (names kind) inner).parameters [x]) temps m
        [.variable (names kind).argument pointer] [pointer] = some [x] := by
    simp only [values?, value?, read, Clight.Expr.typeOf, casts]
  -- the end of both branches: the assignment of `res`, then the return
  have ends {locals} {owned : Block → Prop} {e : Clight.Expr} {u : Value} {temps m var}
      (value : value? program runtime var temps m e = some u)
      (cast : (clightModel program runtime).cast u e.typeOf (clightKind kind).signedType m =
        some (signedValue kind i)) :
      BodyRuns program runtime
        (OfNatClight.clight1IntOfNatFunction (clightKind kind) pointer (names kind) inner) locals
        owned (fun exit v => ∀ final, Leaves memory bodyMemory exit final →
          v = resultValue kind (residue i)) true
        (.assign (.variable (names kind).intResult (clightKind kind).signedType) e)
        [.sequence .skip (.return (some (.cast (.variable (names kind).intResult
          (clightKind kind).signedType) (clightKind kind).width.type)))] m var temps := by
    refine .assign (.tail _ (.head _)) byValue value cast fun block assigned _ _ =>
      .next (.sequence (.next (.return (u := resultValue kind (residue i)) ?_
        (resultCast _) fun _ _ => rfl)))
    simp only [value?, setDeclaredVariable, ↓reduceIte, sameType, Clight.Expr.typeOf]
    exact returnCast _
  have isScalarTarget : ExternalTarget program (OfNatClight.clight1IntOfNatFunction
      (clightKind kind) pointer (names kind) inner) (names kind).isScalar AdaptedHeader.isScalar
      [pointer] ScalarClight.uint8Type Clight.defaultCallingConvention :=
    ⟨nodup, isScalarMember, by cases kind <;> (show _ ∉ [_, _]; decide +kernel)⟩
  rcases shape with
    ⟨w, rfl, odd, callee, innerMember, innerType, innerAbsent, innerValue, returns⟩ |
    ⟨block, rfl, reads⟩
  · obtain ⟨v, after, preserved, rfl, run⟩ := returns bodyMemory
    refine .sequence (.sequence (.sequence (.next (.external isScalarTarget (arguments _ _)
      (.refl _ _) (layer.call (.tagged odd)) (.next ?_)))))
    refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
      (value?_set ..) rfl ?_
    show BodyRuns _ _ _ _ _ _ _ (.sequence (.sequence .skip (.call _ (.variable _ (inner.type pointer)) _))
      _) _ _ _ _
    rw [← innerType]
    obtain ⟨u, value, cast⟩ := innerValue _ _ after
    exact .sequence (.sequence (.next (.callBack ⟨nodup, innerMember, innerAbsent⟩
      (by rw [show callee.parameters.map Prod.snd = [pointer] from by
            have := innerType
            simp only [functionType, OfNatClight.Inner.type, Clight.CType.function.injEq] at this
            exact this.1]
          exact arguments _ _)
      (preserved.outside _) run (.next (ends value cast)))))
  · refine .sequence (.sequence (.sequence (.next (.external isScalarTarget (arguments _ _)
      (.refl _ _) (layer.call (.heap (by decide))) (.next ?_)))))
    refine .ifThenElse (u := .int (UInt32.ofNat 0)) (decision := false)
      (value?_set ..) rfl ?_
    exact .sequence (.sequence (.next (.external
      ⟨nodup, bigMember, by cases kind <;> (show _ ∉ [_, _]; decide +kernel)⟩ (arguments _ _)
      (.refl _ _) (contracts.exact (List.mem_singleton_self _)
        (Contract.BigWord.bigIntTo_rule (reads bodyMemory entered))) (.next (ends
          (u := signedValue kind i)
          (value?_set ..) (assignCast _))))))

/-- The body of `lean_intN_of_nat` and `lean_intN_of_int` on an object `x` of the integer `i`: the
word of `i`. The inner call of the scalar branch returns the 64-bit word of `i` when `x` is
tagged. -/
theorem signed_returned {kind : Source.ScalarKind} {inner : OfNatClight.Inner}
    {callee : Clight.Function} (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (layer : IsScalarRuntimeLayer.Includes runtime)
    (isScalarMember : isScalar ∈ program.input.definitions)
    (innerMember : (inner.function, .function (.internal callee)) ∈ program.input.definitions)
    (innerType : functionType callee = inner.type pointer)
    (innerAbsent : inner.function ∉ [(names kind).argument, (names kind).intResult])
    (bigMember : code.big kind ∈ program.input.definitions)
    (contracts : ContractLayer.IncludesOf [bigIntTo kind] runtime ghost) {i : Int} {x : Value}
    (innerValue : ∀ (var : Reader) (temps : TempEnvironment (clightModel program runtime)) m,
      ∃ u, value? program runtime var (temps.set (names kind).unboxTemporary
          (.long (UInt64.ofNat (residue i)))) m
          (inner.value (clightKind kind) (.tempVariable (names kind).unboxTemporary inner.result)) =
            some u ∧
        (clightModel program runtime).cast u
          (inner.value (clightKind kind)
            (.tempVariable (names kind).unboxTemporary inner.result)).typeOf
          (clightKind kind).signedType m = some (signedValue kind i))
    (shape : (∃ w, x = .long w ∧ w % 2 = 1 ∧ ∀ m : Memory.State,
        Returned program runtime callee [x] m
          fun _ v => v = .long (UInt64.ofNat (residue i))) ∨
      ∃ block, x = .pointer block Offset.zero ∧
        ∀ later : Memory.State, memory.PreservesExistingBlocks later →
          ghost.intOf later x = some i) :
    Returned program runtime
      (OfNatClight.clight1IntOfNatFunction (clightKind kind) pointer (names kind) inner) [x] memory
      (fun _ v => v = resultValue kind (residue i)) := by
  refine signed_branches nodup layer isScalarMember bigMember contracts (shape.imp ?_ id)
  rintro ⟨w, same, odd, returns⟩
  exact ⟨w, same, odd, callee, innerMember, innerType, innerAbsent, innerValue, returns⟩

/-- A cached MPZ object takes the big-number branch in either signed conversion.
The unused scalar helper may be an external declaration, as in the LP64 header. -/
theorem signed_mpz_returned {kind : Source.ScalarKind} {inner : OfNatClight.Inner}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (layer : IsScalarRuntimeLayer.Includes runtime)
    (isScalarMember : isScalar ∈ program.input.definitions)
    (bigMember : code.big kind ∈ program.input.definitions)
    (contracts : ContractLayer.IncludesOf [bigIntTo kind] runtime ghost)
    {i : Int} {block : Block}
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ghost.intOf later (.pointer block Offset.zero) = some i) :
    Returned program runtime
      (OfNatClight.clight1IntOfNatFunction (clightKind kind) pointer (names kind) inner)
      [.pointer block Offset.zero] memory (fun _ v => v = resultValue kind (residue i)) :=
  signed_branches nodup layer isScalarMember bigMember contracts (.inr ⟨block, rfl, reads⟩)

/-- The value that the scalar branch of `lean_intN_of_nat` and `lean_intN_of_int` assigns. -/
theorem inner_value (kind : Source.ScalarKind) (i : Int) (inner : OfNatClight.Inner)
    (which : inner = OfNatClight.unboxInner (names kind) ∨
      inner = OfNatClight.ofIntInner (clightKind kind) (cName NatCompareClight.scalarToInt64Name))
    (var : Reader) (temps : TempEnvironment (clightModel program runtime)) (m : Memory.State) :
    ∃ u, value? program runtime var (temps.set (names kind).unboxTemporary
        (.long (UInt64.ofNat (residue i)))) m
        (inner.value (clightKind kind) (.tempVariable (names kind).unboxTemporary inner.result)) =
          some u ∧
      (clightModel program runtime).cast u
        (inner.value (clightKind kind)
          (.tempVariable (names kind).unboxTemporary inner.result)).typeOf
        (clightKind kind).signedType m = some (signedValue kind i) := by
  have ⟨unsigned, signed⟩ := signedValue_narrow (program := program) (runtime := runtime) kind i m
  have assignCast := (signedValue_casts (program := program) (runtime := runtime) kind i).1 m
  refine ⟨signedValue kind i, ?_, ?_⟩
  · rcases which with rfl | rfl
    · exact (value?_cast _ (value?_set ..)).trans unsigned
    · cases kind
      case uint64 => exact value?_set ..
      all_goals exact (value?_cast _ (value?_set ..)).trans signed
  · rcases which with rfl | rfl <;> cases kind <;> exact assignCast

/-- `lean_intN_of_nat` on every number. -/
theorem signedNat_returned {kind : Source.ScalarKind}
    (setting : Setting (code .signedNat kind) program runtime ids ghost memory) {n : Nat}
    {x : Value} (passed : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ghost.natOf later x = some n) :
    Returned program runtime (code .signedNat kind).function [x] memory
      (fun _ v => v = resultValue kind n) := by
  rw [← resultValue_residue]
  refine signed_returned (inner := OfNatClight.unboxInner (names kind)) (i := n)
    setting.within.nodup setting.data.isScalar (setting.within.callee (.head _))
    (setting.within.callee (.tail _ (.head _))) rfl
    (by cases kind <;> decide +kernel) (setting.within.callee (.tail _ (.tail _ (.head _))))
    setting.contracts (inner_value kind n _ (.inl rfl)) ?_
  rcases nat_shape (passed memory (.refl _)) with ⟨small, rfl⟩ | ⟨block, rfl⟩
  · have word : UInt64.ofNat (residue n) = UInt64.ofNat n :=
      UInt64.toNat_inj.mp (by simp only [UInt64.toNat_ofNat', residue]; omega)
    refine .inl ⟨_, rfl, MpzGhost.taggedWord_odd small, fun m => ?_⟩
    rw [word]
    exact (Unbox.computes_unbox (program := program) (runtime := runtime)
      Program.GeneratedMainInlineHeader.identifiers (taggedWord n)).returned m fun _ =>
        congrArg Value.long (Contract.OfNat.taggedWord_shiftRight small)
  · refine .inr ⟨block, rfl, fun later preserved => ?_⟩
    obtain ⟨large, read⟩ := NatArithRun.mpzOf_of_natOf (passed later preserved)
    have bound_eq : Source.Model.bound = 2 ^ 63 := rfl
    have notSmall : ¬ IntSmall (n : Int) := fun small => by
      unfold IntSmall at small
      omega
    simp only [MpzGhost.intOf, ite_true, read, notSmall, ite_false]

/-- `lean_intN_of_int` on every integer. -/
theorem int_returned {kind : Source.ScalarKind}
    (setting : Setting (code .int kind) program runtime ids ghost memory) {i : Int}
    {x : Value} (passed : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ghost.intOf later x = some i) :
    Returned program runtime (code .int kind).function [x] memory
      (fun _ v => v = resultValue kind (residue i)) := by
  refine signed_returned
    (inner := OfNatClight.ofIntInner (clightKind kind) (cName NatCompareClight.scalarToInt64Name))
    setting.within.nodup setting.data.isScalar (setting.within.callee (.head _))
    (setting.within.callee (.tail _ (.head _))) rfl
    (by cases kind <;> decide +kernel) (setting.within.callee (.tail _ (.tail _ (.head _))))
    setting.contracts (inner_value kind i _ (.inr rfl)) ?_
  rcases int_shape (passed memory (.refl _)) with ⟨small, rfl⟩ | ⟨block, rfl⟩
  · have fits : intPayload i < Source.Model.bound :=
      Nat.lt_of_lt_of_le (Source.Model.intPayload_lt i) (by decide)
    refine .inl ⟨_, rfl, MpzGhost.taggedWord_odd fits, fun m => ?_⟩
    exact (IntArith.computes_scalarToInt64 (program := program) (runtime := runtime)
      (headerIds := Program.GeneratedMainInlineHeader.identifiers)
      ⟨setting.within.nodup, setting.within.callee (.tail _ (.tail _ (.tail _ (.head _)))),
        by decide +kernel⟩ (taggedWord (intPayload i))).returned m fun _ =>
          congrArg Value.long (Contract.OfNat.scalarToInt64_taggedWord small)
  · exact .inr ⟨block, rfl, passed⟩

/-! ## The rows -/

/-- The width of a kind in bits. -/
def width : Source.ScalarKind → Nat
  | .uint8 => 8
  | .uint16 => 16
  | .uint32 => 32
  | .uint64 | .usize => 64

/-- The C value of a result that is the word of `n`. -/
theorem target_eq {β : Type} [Word β] {b : β} {n : Nat}
    (word : Word.word b = (Word.kind β).ofNatWord n) :
    Word.target b = resultValue (Word.kind β) n := by
  unfold Word.target
  rw [word]
  generalize Word.kind β = kind
  cases kind <;> rfl

/-- A word whose number is `n` is the word of `n`. -/
theorem word_of_number {kind : Source.ScalarKind} {w : kind.Word} {n : Nat}
    (number : kind.wordToNat w = n) : w = kind.ofNatWord n := by
  subst number
  cases kind
  · exact UInt8.toNat_inj.mp (UInt8.toNat_ofNat'.trans (Nat.mod_eq_of_lt w.toNat_lt)).symm
  · exact UInt16.toNat_inj.mp (UInt16.toNat_ofNat'.trans (Nat.mod_eq_of_lt w.toNat_lt)).symm
  · exact UInt32.toNat_inj.mp (UInt32.toNat_ofNat'.trans (Nat.mod_eq_of_lt w.toNat_lt)).symm
  · exact UInt64.toNat_inj.mp (UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt w.toNat_lt)).symm
  · exact UInt64.toNat_inj.mp (UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt w.toNat_lt)).symm

/-- A word with the bits of the integer `i` is the word of the residue of `i`. -/
theorem word_of_int {kind : Source.ScalarKind} {w : kind.Word} {i : Int}
    (number : kind.wordToNat w = (BitVec.ofInt (width kind) i).toNat) :
    w = kind.ofNatWord (residue i) := by
  rw [BitVec.toNat_ofInt] at number
  cases kind <;> simp only [width, Source.ScalarKind.wordToNat] at number
  · exact UInt8.toNat_inj.mp (number.trans
      (by simp only [UInt8.toNat_ofNat', Source.ScalarKind.ofNatWord, residue]; omega))
  · exact UInt16.toNat_inj.mp (number.trans
      (by simp only [UInt16.toNat_ofNat', Source.ScalarKind.ofNatWord, residue]; omega))
  · exact UInt32.toNat_inj.mp (number.trans
      (by simp only [UInt32.toNat_ofNat', Source.ScalarKind.ofNatWord, residue]; omega))
  · exact UInt64.toNat_inj.mp (number.trans
      (by simp only [UInt64.toNat_ofNat', Source.ScalarKind.ofNatWord, residue]; omega))
  · exact UInt64.toNat_inj.mp (number.trans
      (by simp only [UInt64.toNat_ofNat', Source.ScalarKind.ofNatWord, residue]; omega))

/-- **`lean_uintN_of_nat` implements every function `f` whose result is the word of its
argument.** -/
theorem refines_nat {β : Type} [Word β] (f : Nat → β)
    (word : ∀ n, Word.word (f n) = (Word.kind β).ofNatWord n) :
    Refines (Step.unary f) MpzTied (code .nat (Word.kind β)) :=
  refines_unary (sound _ _) rfl rfl fun setting n x passed => by
    show Returned _ _ _ _ _ fun _ v => v = Word.target (f n)
    rw [target_eq (word n)]
    exact nat_returned setting passed

/-- The same for a function that also takes a proof about its argument, which the C function does
not take. -/
theorem refines_natProof {β : Type} [Word β] {P : Nat → Prop} (f : ∀ n, P n → β) (zero : P 0)
    (number : ∀ n h, (Word.kind β).wordToNat (Word.word (f n h)) = n) :
    Refines (Step.guarded f) MpzTied { code .nat (Word.kind β) with dropped := [false, true] } :=
  refines_guarded (sound _ _) rfl
    ⟨0, .tagged 0, zero, Sample.natZero, by decide +kernel, fun _ _ => .cons rfl .nil⟩
    fun setting n h x passed => by
      show Returned _ _ _ _ _ fun _ v => v = Word.target (f n h)
      rw [target_eq (word_of_number (number n h))]
      exact nat_returned setting passed

/-- **`lean_intN_of_nat` implements every function `f` whose result is the word of its
argument.** -/
theorem refines_signedNat {β : Type} [Word β] (f : Nat → β)
    (word : ∀ n, Word.word (f n) = (Word.kind β).ofNatWord n) :
    Refines (Step.unary f) MpzTied (code .signedNat (Word.kind β)) :=
  refines_unary (sound _ _) rfl rfl fun setting n x passed => by
    show Returned _ _ _ _ _ fun _ v => v = Word.target (f n)
    rw [target_eq (word n)]
    exact signedNat_returned setting passed

/-- **`lean_intN_of_int` implements every function `f` whose result has the bits of its
argument.** -/
theorem refines_int {β : Type} [Word β] (f : Int → β)
    (bits : ∀ i, (Word.kind β).wordToNat (Word.word (f i)) =
      (BitVec.ofInt (width (Word.kind β)) i).toNat) :
    Refines (Step.unary f) MpzTied (code .int (Word.kind β)) :=
  refines_unary (sound _ _) rfl rfl fun setting i x passed => by
    show Returned _ _ _ _ _ fun _ v => v = Word.target (f i)
    rw [target_eq (word_of_int (bits i))]
    exact int_returned setting passed

/-- On the 64-bit targets the word of `USize.ofNat n` is that of `n`. -/
theorem usize_ofNat (numBits : System.Platform.numBits = 64) (n : Nat) :
    (USize.ofNat n).toUInt64 = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  rw [USize.toNat_toUInt64, USize.toNat_ofNat', UInt64.toNat_ofNat', numBits]

/-- On the 64-bit targets `ISize.ofInt i` has the bits of the 64-bit word of `i`. -/
theorem isize_ofInt (numBits : System.Platform.numBits = 64) (i : Int) :
    (ISize.ofInt i).toUSize.toUInt64.toNat = (BitVec.ofInt 64 i).toNat := by
  show (BitVec.ofInt System.Platform.numBits i).toNat = _
  rw [numBits]

inline_rows f in [UInt8.ofNat, UInt16.ofNat, UInt32.ofNat, UInt64.ofNat] :=
  refines_nat f fun _ => rfl

inline_rows f in [USize.ofNat] :=
  fun numBits : System.Platform.numBits = 64 => refines_nat f (usize_ofNat numBits)

inline_rows f in [UInt8.ofNatLT, UInt16.ofNatLT, UInt32.ofNatLT, UInt64.ofNatLT, USize.ofNatLT,
  USize.ofNat32, Char.ofNatAux] := refines_natProof f (by first | decide | exact Nat.two_pow_pos _)
    fun _ _ => rfl

inline_rows f in [Int8.ofNat, Int16.ofNat, Int32.ofNat, Int64.ofNat] :=
  refines_signedNat f fun _ => rfl

inline_rows f in [ISize.ofNat] :=
  fun numBits : System.Platform.numBits = 64 => refines_signedNat f (usize_ofNat numBits)

inline_rows f in [Int8.ofInt, Int16.ofInt, Int32.ofInt, Int64.ofInt] :=
  refines_int f fun _ => rfl

inline_rows f in [ISize.ofInt] :=
  fun numBits : System.Platform.numBits = 64 => refines_int f fun i => by exact isize_ofInt numBits i

end CertiLean.Tactic.Header.Inline.OfNat
