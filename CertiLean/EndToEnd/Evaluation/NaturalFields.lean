/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NumericField
public import CertiLean.EndToEnd.Evaluation.CompareBranch

/-!
# Preparing operands from numerical constructor fields

Describe exactly the selected words of an object. A pair of distinct slots
can represent arbitrary natural numbers simultaneously. No separation of
the represented numerical values is required for execution.
-/

@[expose] public section

namespace CertiLean.EmitC.NumericField

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open Tactic.Header.Inline
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement

local notation "getField" => Program.GeneratedMainInlineHeader.identifiers.projection.objectGet

/-- Two canonical object words occupy distinct slots of a fresh constructor.
This also covers a collection pointer paired with a position. -/
theorem placeWords {i j : Fin 256} (distinct : i ≠ j) (m : Memory.State)
    (x y : Value) (left : Scalar.CanonicalFor object x) (right : Scalar.CanonicalFor object y) :
    ∃ t block, m.PreservesExistingBlocks t ∧ t.validBlock block ∧
      t.load .int64 block (Int.ofNat (8 + 8 * i.val)) = some x ∧
      t.load .int64 block (Int.ofNat (8 + 8 * j.val)) = some y := by
  let offset (k : Fin 256) := Int.ofNat (8 + 8 * k.val)
  let pair := m.allocate 0 2056
  have writable (k : Fin 256) : pair.1.validAccess .int64 pair.2 (offset k) .writable = true := by
    apply Memory.State.allocate_validAccess
    · exact Int.natCast_nonneg _
    · change offset k + 8 ≤ 2056
      unfold offset
      rw [Int.ofNat_eq_natCast]
      omega
    · change decide (offset k % 8 = 0) = true
      exact decide_eq_true (by unfold offset; rw [Int.ofNat_eq_natCast]; omega)
  obtain ⟨t, write⟩ := pair.1.store_exists_of_validAccess _ _ _ x (writable i)
  have available : t.validAccess .int64 pair.2 (offset j) .writable = true := by
    rw [Memory.State.validAccess_store write]
    exact writable j
  obtain ⟨u, put⟩ := t.store_exists_of_validAccess _ _ _ y available
  have fresh : ¬m.validBlock pair.2 := by simp [pair, Memory.State.validBlock]
  have kept := ((((Memory.State.PreservesExistingBlocks.refl m).allocate 0 2056).store
    fresh write).store fresh put)
  have valid : u.validBlock pair.2 := by
    unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store put, Memory.State.nextBlock_store write]
    exact Memory.State.allocate_validBlock_new _ _ _
  refine ⟨u, pair.2, kept, valid, ?_, ?_⟩
  · have apart : offset j + 8 ≤ offset i ∨ offset i + 8 ≤ offset j := by
      have diff : i.val ≠ j.val := fun h => distinct (Fin.ext h)
      simp only [offset, Int.ofNat_eq_natCast]
      omega
    rw [Memory.State.load_store_other_same_block put (readChunk := .int64)
      (readOffset := offset i) apart,
      Memory.State.load_store_same write]
    exact congrArg some (Memory.decode_encode_of_canonical rfl left)
  · rw [Memory.State.load_store_same put]
    exact congrArg some (Memory.decode_encode_of_canonical rfl right)

/-- Realize both payloads in a fresh object with up to 256 object slots.
Allocation of either number may itself require an arbitrarily large block. -/
theorem placePair {i j : Fin 256} (distinct : i ≠ j) (a b : Nat) :
    ∃ m block x y, Holds .natural m block i x a ∧ Holds .natural m block j y b := by
  obtain ⟨m, vs, _, args⟩ := Numbers.covers Numbers.nat Numbers.extent [a, b] Memory.empty
  obtain ⟨x, y, _, left, right⟩ := args.pair
  obtain ⟨t, block, kept, valid, first, second⟩ := placeWords distinct m x y
    (canonical (k := .natural) left) (canonical (k := .natural) right)
  exact ⟨t, block, x, y, ⟨valid, first, left.preserved Numbers.extent.framed kept⟩,
    ⟨valid, second, right.preserved Numbers.extent.framed kept⟩⟩

/-- The getter stores its result into a local and continues in the same frame. -/
def Layout.setup (l : Layout) (rest : Clight.Statement) : Clight.Statement :=
  let dst := Clight.Expr.variable l.dst object
  .sequence (.sequence (.sequence .skip l.read) (.assign dst (.tempVariable l.tmp object))) rest

open CompareBranch

/-- Execute the getter and record the allocation frontier. A later fresh
result must also be fresh for the caller at entry. -/
theorem Layout.prepareWordFrom {i : Closing.Input} {rt : Interface} {fn : Clight.Function}
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)}
    {m initial current : Memory.State} {xs : List Value} {block : Block} {v : Value}
    {rest : Clight.Statement} (l : Layout)
    (inline : i.inlineClosure = true)
    (getter : getField ∉ (fn.parameters ++ fn.variables).map Prod.fst)
    (dst : (l.dst, object) ∈ fn.parameters ++ fn.variables)
    (live : m.validBlock block)
    (load : m.load .int64 block (Int.ofNat (8 + 8 * l.field.val)) = some v)
    (shape : Scalar.CanonicalFor object v)
    (entry : Laws.Clight1FunctionEntry i.program rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (arg : Reads i.program rt locals current l.argument (.pointer block .zero))
    (latest : TempEnvironment (clightModel i.program rt)) :
    ∃ stored ts, current.nextBlock.toNat ≤ stored.nextBlock.toNat ∧
      Memory.ActiveLocals i.program rt locals m stored ∧
      Reads i.program rt locals stored l.dst v ∧
      (∀ {x w}, x ≠ l.dst → Reads i.program rt locals current x w →
        Reads i.program rt locals stored x w) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing fn (l.setup rest) .stop locals latest current) tr
        (.executing fn rest .stop locals ts stored) := by
  have cert : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate i.program := by
    rw [i.program_eq_headerProgram inline]
    exact .ofProgram i.programCertificate [] (i.inlineHeader_build_eq inline)
  have layout : i.program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites := by
    rw [i.program_eq_headerProgram inline]
    rfl
  let p := i.program
  obtain ⟨_, addr, loaded⟩ := arg
  have passed : EvalExprList (clightModel p rt) locals latest current
      [.variable l.argument object,
        .constInt (UInt32.ofNat l.field.val) (ToClight.intType .signed)]
      [object, ScalarClight.uint32Type] [.pointer block .zero, .int (UInt32.ofNat l.field.val)] := by
    refine .cons (.lvalue (.local addr) loaded) rfl (.cons .constInt ?_ .nil)
    simp [clightModel, Scalar.cast, classifyCast, Clight.Expr.typeOf,
      ScalarClight.uint32Type, ToClight.intType]
  obtain ⟨exit, ext, resume⟩ :=
    getWord (rt := rt) cert layout live load shape frame.preserved
  obtain ⟨d, loc⟩ := entry.localLookup dst
  obtain ⟨stored, assign, last⟩ := (frame.afterCall ext).store entry loc (.pointer _ _) v
  have cast : CastedValue (clightModel p rt) object v := shape.cast_eq
  have read := (Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) cast assign
  have next := Memory.nextBlock_assignLocation assign
  refine ⟨stored, latest.set l.tmp v, by rw [next]; exact ext.frontierMonotone,
    last, ⟨d, loc, read⟩, ?_, ?_⟩
  · rintro x w distinct ⟨b, found, load⟩
    refine ⟨b, found, Memory.assign_preserves_other_dereference ?_ assign ?_⟩
    · exact fun same => distinct (Memory.functionEntry_localBlocksInjective p rt entry found loc same.symm)
    · unfold Memory.dereference
      rw [← ext.dereferenceLocation (frame.allocated.blockValid found)]
      exact load
  · let dest := Clight.Expr.variable l.dst object
    let k : Continuation (clightModel p rt) :=
      .sequence (.assign dest (.tempVariable l.tmp object)) (.sequence rest .stop)
    obtain ⟨_, run⟩ := resume fn l.tmp locals latest k
    have target := (Laws.globalEnvironment p rt current).resolveFunctionMember
      i.programCertificate.definitionNamesNodup cert.objectGetMember locals (entry.localAbsent getter)
    exact ⟨_, .cons .sequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
      .cons (.call (argumentTypes := [object, ScalarClight.uint32Type]) (resultType := object)
        (convention := Clight.defaultCallingConvention) rfl (target.evaluation latest)
        passed target.findFunction rfl) <| run.trans <| .cons .skipSequence <|
      .cons (.assign (.local loc) Tactic.ClightSteps.EvalExpr.temp_set_self (cast _) assign) <|
      .cons .skipSequence (.refl _)⟩

/-- Execute the getter on a live constructor, preserving every other local.
The same rule applies to a second getter after another assignment. -/
theorem Layout.prepareWord {i : Closing.Input} {rt : Interface} {fn : Clight.Function}
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)}
    {m initial current : Memory.State} {xs : List Value} {block : Block} {v : Value}
    {rest : Clight.Statement} (l : Layout)
    (inline : i.inlineClosure = true)
    (getter : getField ∉ (fn.parameters ++ fn.variables).map Prod.fst)
    (dst : (l.dst, object) ∈ fn.parameters ++ fn.variables)
    (live : m.validBlock block)
    (load : m.load .int64 block (Int.ofNat (8 + 8 * l.field.val)) = some v)
    (shape : Scalar.CanonicalFor object v)
    (entry : Laws.Clight1FunctionEntry i.program rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (arg : Reads i.program rt locals current l.argument (.pointer block .zero))
    (latest : TempEnvironment (clightModel i.program rt)) :
    ∃ stored ts, Memory.ActiveLocals i.program rt locals m stored ∧
      Reads i.program rt locals stored l.dst v ∧
      (∀ {x w}, x ≠ l.dst → Reads i.program rt locals current x w →
        Reads i.program rt locals stored x w) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing fn (l.setup rest) .stop locals latest current) tr
        (.executing fn rest .stop locals ts stored) := by
  obtain ⟨_, _, _, results⟩ := l.prepareWordFrom (rest := rest) inline getter dst live load
    shape entry frame arg latest
  exact ⟨_, _, results⟩

/-- Specialize the getter to a natural number in a constructor field. -/
theorem Layout.prepare {i : Closing.Input} {rt : Interface} {fn : Clight.Function}
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)}
    {m initial current : Memory.State} {xs : List Value} {block : Block} {v : Value} {n : Nat}
    {rest : Clight.Statement} (l : Layout)
    (inline : i.inlineClosure = true)
    (getter : getField ∉ (fn.parameters ++ fn.variables).map Prod.fst)
    (dst : (l.dst, object) ∈ fn.parameters ++ fn.variables)
    (holds : Holds .natural m block l.field v n)
    (entry : Laws.Clight1FunctionEntry i.program rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (arg : Reads i.program rt locals current l.argument (.pointer block .zero))
    (latest : TempEnvironment (clightModel i.program rt)) :
    ∃ stored ts, Memory.ActiveLocals i.program rt locals m stored ∧
      Reads i.program rt locals stored l.dst v ∧
      (∀ {x w}, x ≠ l.dst → Reads i.program rt locals current x w →
        Reads i.program rt locals stored x w) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing fn (l.setup rest) .stop locals latest current) tr
        (.executing fn rest .stop locals ts stored) := by
  exact l.prepareWord inline getter dst holds.live holds.load (canonical holds.number)
    entry frame arg latest

end CertiLean.EmitC.NumericField
