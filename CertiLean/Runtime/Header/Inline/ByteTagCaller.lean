/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ActiveLocals
public import CertiLean.CompCert.V318.Semantics.StepTactic
public import CertiLean.Runtime.Concrete.TaggedWord
public import CertiLean.Runtime.Header.Inline.ObjTagNatDefinitions
public import CertiLean.Runtime.Header.Inline.UnaryCall

/-!
# A byte caller of `lean_box`, a tag function and `lean_dec`

`ByteTagCaller.function layout` is a Clight1 function, over the names of `layout`, with one
`uint8_t` parameter and two `lean_object *` locals in memory, `saved` and `result`: it calls
`box` (`lean_object *(size_t)`) on the parameter and stores the result in `saved`, calls `tag`
(`lean_object *(lean_object *)`) on `saved` and stores the result in `result`, calls `dec`
(`void (lean_object *)`) on `saved`, and returns `result`. `LocalNames layout` says that the
parameter and the two locals are distinct and that no callee has one of their names.

`steps` composes the three calls for any callees: for every byte, in a program whose definitions
have distinct names and under `LocalNames layout`, if `box`, `tag` and `dec` are definitions of
these types that run (`UnaryCall`) from the widened byte to `savedValue`,
from `savedValue` to `resultValue`, and from `savedValue` to an undefined result, in `boxCount`,
`tagCount` and `decCount` silent steps, then the function returns `resultValue` in
`29 + boxCount + tagCount + decCount` silent steps and keeps every existing block.
`ByteTagCaller.original_steps`, in `Original/ByteTag.lean`, instantiates the callees with
`lean_box`, `lean_obj_tag_nat` and `lean_dec`.
-/

@[expose] public section

namespace CertiLean.EmitC.ByteTagCaller

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open ClightSemantics

/-- Source bindings, compiler temporaries, and global names of a byte-to-object caller. -/
structure Layout where
  start : Clight.Ident
  parameter : Clight.Ident
  saved : Clight.Ident
  result : Clight.Ident
  boxTemporary : Clight.Ident
  tagTemporary : Clight.Ident
  box : Clight.Ident
  tag : Clight.Ident
  dec : Clight.Ident
  object : Clight.Ident

/-- Box a byte, transform the saved object, release it, and return the transformed value.
`makeSeq` keeps the administrative skips of `SimplExpr`; the source locals live in memory. -/
def function (ids : Layout) : Clight.Function := Id.run do
  let pointer := UIntHeaderClight.objectPointer ids.object
  let unary (name : Clight.Ident) (domain codomain : Clight.CType) :=
    Clight.Expr.variable name (.function [domain] codomain Clight.defaultCallingConvention)
  let save (name temp : Clight.Ident) (callee arg : Clight.Expr) := Clight.Statement.makeSeq
    [.call (some temp) callee [arg], .assign (.variable name pointer) (.tempVariable temp pointer)]
  let saved := Clight.Expr.variable ids.saved pointer
  let box := save ids.saved ids.boxTemporary (unary ids.box ScalarClight.uint64Type pointer)
    (.variable ids.parameter ScalarClight.uint8Type)
  let tag := save ids.result ids.tagTemporary (unary ids.tag pointer pointer) saved
  let dec := Clight.Statement.makeSeq [.call none (unary ids.dec pointer .void) [saved]]
  let ret := Clight.Statement.sequence .skip (.return (some (.variable ids.result pointer)))
  return { returnType := pointer, callingConvention := Clight.defaultCallingConvention,
           parameters := [(ids.parameter, ScalarClight.uint8Type)],
           variables := [(ids.saved, pointer), (ids.result, pointer)],
           temporaries := [(ids.tagTemporary, pointer), (ids.boxTemporary, pointer)],
           body := .label ids.start (.sequence box (.sequence tag (.sequence dec ret))) }

/-- No parameter or source local shadows a callee, and each has its own block. -/
structure LocalNames (ids : Layout) : Prop where
  distinct : [ids.parameter, ids.saved, ids.result].Nodup
  box : ids.box ∉ [ids.parameter, ids.saved, ids.result]
  tag : ids.tag ∉ [ids.parameter, ids.saved, ids.result]
  dec : ids.dec ∉ [ids.parameter, ids.saved, ids.result]

private theorem readAfterCall {before after : Memory.State} {block : Block} {type : Clight.CType}
    {value : Value} (call : before.PreservesExistingBlocks after) (valid : before.validBlock block)
    (read : Memory.dereference type before block Offset.zero .full value) :
    Memory.dereference type after block Offset.zero .full value := by
  unfold Memory.dereference
  rw [← call.dereferenceLocation valid]
  exact read

/-- Compose the three runs on their actual arguments, even when the two pointer results differ. -/
theorem steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface} (ids : Layout)
    (bindings : LocalNames ids) (names : (program.input.definitions.map Prod.fst).Nodup)
    (byte : UInt8) (savedValue resultValue : UInt64) (boxCount tagCount decCount : Nat)
    (box : UnaryCall program runtime ids.box ScalarClight.uint64Type (UIntHeaderClight.objectPointer ids.object)
      (.long (Concrete.Runtime.Clight1Literal.widenedUInt32 byte.toUInt32)) (.long savedValue) boxCount)
    (tag : UnaryCall program runtime ids.tag (UIntHeaderClight.objectPointer ids.object)
      (UIntHeaderClight.objectPointer ids.object) (.long savedValue) (.long resultValue) tagCount)
    (dec : UnaryCall program runtime ids.dec (UIntHeaderClight.objectPointer ids.object) .void
      (.long savedValue) .undefined decCount) (initial : Memory.State) :
    ∃ final, initial.PreservesExistingBlocks final ∧ ∀ continuation,
      Steps (clightModel program runtime) (FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        (.calling (.internal (function ids)) [.int byte.toUInt32] continuation initial)
        (List.replicate (29 + boxCount + tagCount + decCount) runtime.emptyTrace)
        (.returning (.long resultValue) continuation.callContinuation final) := by
  let pointer := UIntHeaderClight.objectPointer ids.object
  let fn := function ids
  have parameters : fn.parameters = [(ids.parameter, ScalarClight.uint8Type)] := rfl
  have variables : fn.variables = [(ids.saved, pointer), (ids.result, pointer)] := rfl
  have localNames : (fn.parameters ++ fn.variables).map Prod.fst = [ids.parameter, ids.saved, ids.result] := rfl
  obtain ⟨locals, temps, body, entry⟩ := Laws.functionEntry_nonempty program runtime fn
    [.int byte.toUInt32] initial (localNames ▸ bindings.distinct)
    (by simp only [parameters, List.mem_singleton]; rintro _ rfl; exact .int _ _ _) rfl
  have canonical : CastedValue (clightModel program runtime) ScalarClight.uint8Type (.int byte.toUInt32) := by
    intro memory
    change some (Value.int (Word32.cast .i8 .unsigned byte.toUInt32)) = _
    congr 2
    apply UInt32.toBitVec_inj.mp
    simp [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend]
  let readback := Laws.byValueAssignment program runtime
  obtain ⟨_, paramLookup, paramRead⟩ := entry.singletonParameterDereference parameters rfl
    (readback.byValueReadback (.int _ _ _) canonical)
  obtain ⟨savedBlock, savedLookup⟩ := entry.localLookup (show (ids.saved, pointer) ∈ fn.parameters ++ fn.variables
    by simp [parameters, variables])
  obtain ⟨resultBlock, resultLookup⟩ := entry.localLookup (show (ids.result, pointer) ∈ fn.parameters ++ fn.variables
    by simp [parameters, variables])
  have frame := Memory.ActiveLocals.ofEntry entry
  obtain ⟨afterBox, boxFrame, boxStep⟩ := box.statement names (entry.localAbsent (localNames ▸ bindings.box))
    fn (some ids.boxTemporary) (.variable ids.parameter ScalarClight.uint8Type) body
    (fun _ => .cons (.lvalue (.local paramLookup) paramRead) rfl .nil)
  obtain ⟨storedBox, saveBox, savedFrame⟩ := (frame.afterCall boxFrame).store entry savedLookup
    (.pointer _ _) (.long savedValue)
  have savedRead := readback.byValueReadback (type := pointer) (.pointer _ _) (fun _ => rfl) saveBox
  obtain ⟨afterTag, tagFrame, tagStep⟩ := tag.statement names (entry.localAbsent (localNames ▸ bindings.tag))
    fn (some ids.tagTemporary) (.variable ids.saved pointer) storedBox
    (fun _ => .cons (.lvalue (.local savedLookup) savedRead) rfl .nil)
  obtain ⟨storedTag, saveTag, resultFrame⟩ := (savedFrame.afterCall tagFrame).store entry resultLookup
    (.pointer _ _) (.long resultValue)
  have resultRead := readback.byValueReadback (type := pointer) (.pointer _ _) (fun _ => rfl) saveTag
  have distinct : resultBlock ≠ savedBlock := fun equal => (List.nodup_cons.mp
    (List.nodup_cons.mp bindings.distinct).2).1 <| List.mem_singleton.mpr
      ((Memory.functionEntry_localBlocksInjective program runtime entry resultLookup savedLookup equal).symm)
  have retained := (Laws.assignmentSeparation program runtime).preservesOtherDereference distinct saveTag
    (readAfterCall tagFrame (savedFrame.allocated.blockValid savedLookup) savedRead)
  obtain ⟨afterDec, decFrame, decStep⟩ := dec.statement names (entry.localAbsent (localNames ▸ bindings.dec))
    fn none (.variable ids.saved pointer) storedTag
    (fun _ => .cons (.lvalue (.local savedLookup) retained) rfl .nil)
  have lastRead := readAfterCall decFrame (resultFrame.allocated.blockValid resultLookup) resultRead
  obtain ⟨final, free, preserved⟩ := (resultFrame.afterCall decFrame).free entry
  refine ⟨final, preserved, ?_⟩
  intro continuation
  let silent := runtime.emptyTrace
  let callTraces (count : Nat) := silent :: (List.replicate count silent ++ [silent])
  refine CertiLean.Tactic.ClightSteps.Steps.of_traces_eq (traces := List.replicate 6 silent ++
    (callTraces boxCount ++ (List.replicate 7 silent ++ (callTraces tagCount ++
    (List.replicate 6 silent ++ (callTraces decCount ++ List.replicate 4 silent)))))) ?_ ?_
  · refine .cons (.internalFunction entry) <| .cons .label <| .cons .sequence <| .cons .sequence <|
      .cons .sequence <| .cons .skipSequence ?_
    refine Steps.trans (model := clightModel program runtime) (firstTraces := callTraces boxCount) (secondTraces := List.replicate 7 silent ++
      (callTraces tagCount ++ (List.replicate 6 silent ++ (callTraces decCount ++ List.replicate 4 silent))))
      (boxStep _ _) ?_
    refine .cons .skipSequence <| .cons (.assign (.local savedLookup)
      CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self rfl saveBox) <| .cons .skipSequence ?_
    refine .cons .sequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence ?_
    refine Steps.trans (model := clightModel program runtime) (firstTraces := callTraces tagCount) (secondTraces := List.replicate 6 silent ++
      (callTraces decCount ++ List.replicate 4 silent)) (tagStep _ _) ?_
    refine .cons .skipSequence <| .cons (.assign (.local resultLookup)
      CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self rfl saveTag) <| .cons .skipSequence ?_
    refine .cons .sequence <| .cons .sequence <| .cons .skipSequence ?_
    refine Steps.trans (model := clightModel program runtime) (firstTraces := callTraces decCount) (secondTraces := List.replicate 4 silent)
      (decStep _ _) ?_
    exact .cons .skipSequence <| .cons .sequence <| .cons .skipSequence <|
      .single (.returnSome (.lvalue (.local resultLookup) lastRead) rfl free)
  · simp only [callTraces, ← List.replicate_succ', ← List.replicate_succ,
      List.replicate_append_replicate, silent]
    congr 1 <;> omega

end CertiLean.EmitC.ByteTagCaller
