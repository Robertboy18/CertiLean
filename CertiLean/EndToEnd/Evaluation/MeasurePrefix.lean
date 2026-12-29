/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ObjectMeasure
public import CertiLean.EndToEnd.Evaluation.NaturalOperands

/-!
# Measuring an argument or a field of the argument

The caller may first project a pointer from a constructor, then obtain a
boxed count using an external runtime operation. The representation covers
both paths with the same object contract.
-/

@[expose] public section

namespace CertiLean.EmitC.ObjectMeasure

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open NaturalOperands (Slot)

local notation "getField" => Program.GeneratedMainInlineHeader.identifiers.projection.objectGet

/-- The used parameter, the optional projection and the size call. -/
structure Reader where
  arg : Keep.Layout
  field : Option Slot
  callee : Clight.Ident
  tmp : Clight.Ident
  dst : Clight.Ident

/-- The used object can be the parameter itself or a child at a checked
object slot in its constructor. -/
def Link (field : Option Slot) (m : Memory.State) (src obj : Block) : Prop :=
  match field with
  | none => src = obj
  | some f => m.validBlock src ∧ m.load .int64 src (Int.ofNat (8 + 8 * f.field.val)) =
      some (.pointer obj .zero)

/-- Realize a parent for the borrowed object without changing it. -/
theorem link (field : Option Slot) (m : Memory.State) (obj : Block) :
    ∃ t src, m.PreservesExistingBlocks t ∧ Link field t src obj := by
  cases field with
  | none => exact ⟨m, obj, .refl _, rfl⟩
  | some f =>
    let off := Int.ofNat (8 + 8 * f.field.val)
    let pair := m.allocate 0 (off + 8)
    have access : pair.1.validAccess .int64 pair.2 off .writable = true := by
      apply Memory.State.allocate_validAccess
      · exact Int.natCast_nonneg _
      · exact Int.le_refl _
      · change decide (off % 8 = 0) = true
        exact decide_eq_true (by unfold off; rw [Int.ofNat_eq_natCast]; omega)
    obtain ⟨t, put⟩ := pair.1.store_exists_of_validAccess _ _ _ (.pointer obj .zero) access
    have kept := ((Memory.State.PreservesExistingBlocks.refl m).allocate 0 (off + 8)).store
      (by simp [pair, Memory.State.validBlock]) put
    refine ⟨t, pair.2, kept, ?_, ?_⟩
    · unfold Memory.State.validBlock
      rw [Memory.State.nextBlock_store put]
      exact Memory.State.allocate_validBlock_new _ _ _
    · rw [Memory.State.load_store_same put]
      exact congrArg some (Memory.decode_encode_of_canonical (type := object) rfl trivial)

/-- All live calls of this measurement. Only the selected argument position
is constrained, even when the source telescope has erased indices. -/
def inputs (p : CheckedProgram) (rt : Interface) (r : Reader)
    (k : Kind) (a : k.Source) (fits : k.Fits a) : Inputs Unit (ClightCall p rt) where
  Rep _ call := ∃ front src back obj, call.arguments = front ++ .pointer src .zero :: back ∧
    r.arg.before.length = front.length ∧ r.arg.after.length = back.length ∧
    Link r.field call.memory src obj ∧ k.Holds a call.memory obj
  covers _ := by
    obtain ⟨m, obj, holds⟩ := place fits
    obtain ⟨t, src, ext, path⟩ := link r.field m obj
    let front := List.replicate r.arg.before.length (Value.long 1)
    let back := List.replicate r.arg.after.length (Value.long 1)
    exact ⟨⟨front ++ .pointer src .zero :: back, t, .stop⟩, front, src, back, obj, rfl,
      (List.length_replicate ..).symm, (List.length_replicate ..).symm, path, preserved holds ext⟩

/-- The name containing the pointer passed to the external function. -/
def Reader.input (r : Reader) : Clight.Ident :=
  match r.field with
  | none => r.arg.argument
  | some f => f.dst

/-- A getter is emitted precisely when the object is in a constructor. -/
def Reader.get (r : Reader) (rest : Clight.Statement) : Clight.Statement :=
  match r.field with
  | none => rest
  | some f => (f.layout r.arg).setup rest

/-- Obtain the length word, store it in a local, and continue. -/
def Reader.measure (r : Reader) (rest : Clight.Statement) : Clight.Statement :=
  let fn := Clight.Expr.variable r.callee
    (.function [object] object Clight.defaultCallingConvention)
  let call := Clight.Statement.call (some r.tmp) fn [.variable r.input object]
  let dest := Clight.Expr.variable r.dst object
  .sequence (.sequence (.sequence .skip call) (.assign dest (.tempVariable r.tmp object))) rest

/-- Check only those projection premises required for this caller. -/
def Reader.path (r : Reader) (i : Closing.Input) : Prop :=
  match r.field with
  | none => True
  | some f => i.inlineClosure = true ∧
    getField ∉ (i.function.parameters ++ i.function.variables).map Prod.fst ∧
    (f.dst, object) ∈ i.function.parameters ++ i.function.variables

/-- The measure call resolves to the actual contract of this operation. -/
structure Ready (i : Closing.Input) (r : Reader) (k : Kind) : Prop where
  path : r.path i
  absent : r.callee ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  dst : (r.dst, object) ∈ i.function.parameters ++ i.function.variables
  member : (r.callee, .function k.entry.fundef) ∈ i.program.input.definitions

variable {i : Closing.Input} {r : Reader} {k : Kind} {a : k.Source}
  {xs : List Value} {m initial : Memory.State} {src obj : Block}

local notation "rt" => chosenBase i.program MpzGhost.ofExtent

/-- Execute the size call and preserve all other locals, including a
previously projected position. -/
theorem measureFrom {locals latest} {rest : Clight.Statement} {current : Memory.State}
    (ok : Ready i r k) (fits : k.Fits a) (holds : k.Holds a m obj)
    (entry : Laws.Clight1FunctionEntry i.program rt i.function xs m locals latest initial)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (arg : Reads i.program rt locals current r.input (.pointer obj .zero))
    (ts : TempEnvironment (clightModel i.program rt)) :
    ∃ stored after, Memory.ActiveLocals i.program rt locals m stored ∧
      Reads i.program rt locals stored r.dst (.long (taggedWord (k.count a))) ∧
      (∀ {x v}, x ≠ r.dst → Reads i.program rt locals current x v →
        Reads i.program rt locals stored x v) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (r.measure rest) .stop locals ts current) tr
        (.executing i.function rest .stop locals after stored) := by
  let p := i.program
  obtain ⟨_, found, load⟩ := arg
  have passed : EvalExprList (clightModel p rt) locals ts current
      [.variable r.input object] [object] [.pointer obj .zero] :=
    .cons (.lvalue (.local found) load) rfl .nil
  have target := (Laws.globalEnvironment p rt current).resolveFunctionMember
    i.programCertificate.definitionNamesNodup ok.member locals (entry.localAbsent ok.absent)
  have abi : fundefType k.entry.fundef =
      .function [object] object Clight.defaultCallingConvention := by
    cases k with
    | text op => cases op <;> rfl
    | _ => rfl
  let dest := Clight.Expr.variable r.dst object
  let cont : Continuation (clightModel p rt) :=
    .sequence (.assign dest (.tempVariable r.tmp object)) (.sequence rest .stop)
  obtain ⟨_, run⟩ := call (p := p) (preserved holds frame.preserved) fits
    i.function r.tmp locals ts cont
  let w := Value.long (taggedWord (k.count a))
  obtain ⟨block, dst⟩ := entry.localLookup ok.dst
  obtain ⟨stored, assign, last⟩ := frame.store entry dst (.pointer _ _) w
  have cast : CastedValue (clightModel p rt) object w := fun _ => rfl
  have readback := (Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) cast assign
  refine ⟨stored, ts.set r.tmp w, last, ⟨block, dst, readback⟩, ?_, ?_⟩
  · rintro x v different ⟨b, found, load⟩
    refine ⟨b, found, Memory.assign_preserves_other_dereference ?_ assign load⟩
    exact fun same => different
      (Memory.functionEntry_localBlocksInjective p rt entry found dst same.symm)
  exact ⟨_, .cons .sequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.call (argumentTypes := [object]) (resultType := object)
      (convention := Clight.defaultCallingConvention) rfl (abi ▸ target.evaluation ts)
      passed target.findFunction abi) <| run.trans <| .cons .skipSequence <|
    .cons (.assign (.local dst) Tactic.ClightSteps.EvalExpr.temp_set_self rfl assign) <|
    .cons .skipSequence (.refl _)⟩

/-- Execute the optional getter and the borrowed size operation. Both
return to this caller, with only its own fresh locals assigned. -/
theorem read {locals temps} {rest : Clight.Statement}
    (ok : Ready i r k) (fits : k.Fits a)
    (path : Link r.field m src obj) (holds : k.Holds a m obj)
    (entry : Laws.Clight1FunctionEntry i.program rt i.function xs m locals temps initial)
    (arg : Reads i.program rt locals initial r.arg.argument (.pointer src .zero)) :
    ∃ stored ts, Memory.ActiveLocals i.program rt locals m stored ∧
      Reads i.program rt locals stored r.dst (.long (taggedWord (k.count a))) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (r.get (r.measure rest)) .stop locals temps initial) tr
        (.executing i.function rest .stop locals ts stored) := by
  let p := i.program
  have before : ∃ current ts, Memory.ActiveLocals p rt locals m current ∧
      Reads p rt locals current r.input (.pointer obj .zero) ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing i.function (r.get (r.measure rest)) .stop locals temps initial) tr
        (.executing i.function (r.measure rest) .stop locals ts current) := by
    have ready := ok.path
    unfold Reader.path at ready
    unfold Reader.get Reader.input
    cases hs : r.field with
    | none =>
      rw [hs] at path
      have eq : src = obj := path
      subst src
      exact ⟨initial, temps, .ofEntry entry, arg, _, .refl _⟩
    | some f =>
      rw [hs] at ready path
      obtain ⟨inline, getter, dst⟩ := ready
      obtain ⟨live, load⟩ := path
      obtain ⟨_, _, frame, field, _, _, run⟩ := (f.layout r.arg).prepareWord
        (rest := r.measure rest) inline getter dst live load trivial entry (.ofEntry entry) arg temps
      exact ⟨_, _, frame, field, _, run⟩
  obtain ⟨current, latest, frame, objRead, _, start⟩ := before
  obtain ⟨_, _, last, readback, _, _, run⟩ :=
    measureFrom (rest := rest) ok fits holds entry frame objRead latest
  exact ⟨_, _, last, readback, _, start.trans run⟩

end CertiLean.EmitC.ObjectMeasure
