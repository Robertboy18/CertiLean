/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Rebase
public import CertiLean.Runtime.Header.Inline.ByteTagCaller
public import CertiLean.Runtime.Header.Inline.Original.Dec
public import CertiLean.Runtime.Header.Inline.Original.ObjectTagNat

/-!
# The byte caller over the original internal helpers

`ByteTagCaller.OriginalBindings` collects what the byte caller `function caller` needs in one
program: the premises `ObjectTagNatClight.ImmediateSlice` of the internal `lean_is_scalar`,
`lean_unbox`, `lean_obj_tag` and `lean_box` on a 64-bit target, the wrapper `lean_obj_tag_nat` as
the callee `tag`, the Clight1 `lean_dec` as the callee `dec`, `LocalNames caller`, and the
identifier equalities and separations between the caller, the tag slice and the release slice.

`ByteTagCaller.original_steps`: under these bindings, for every byte `byte`, runtime interface
and continuation, the call of the byte caller on `byte` returns `taggedWord byte.toNat` in 71
silent steps and keeps every existing block. It instantiates `ByteTagCaller.steps` with the runs of
`Clight1.InitializationHeader.box_word_steps` (2 steps), `ObjectTagNatClight.immediate_steps`
(31 steps) and `Clight1Execution.RefCount.dec_odd_word_steps` (9 steps); all callees are internal,
so no behavior of an external runtime call is assumed.
-/

@[expose] public section

namespace CertiLean.EmitC.ByteTagCaller

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open ClightSemantics GeneratedMain

/-- The original LP64 definitions reached by the byte caller in one program. -/
structure OriginalBindings (program : CheckedProgram) (context : ToClight.Context) (caller : Layout)
    (header : InlineHeaderClight.Identifiers) (boxing : InitializationHeaderClight.Identifiers)
    (release : CtorReleaseHeaderClight.Identifiers) (scalarParameter parameter tagTemp boxTemp : Clight.Ident)
    extends ObjectTagNatClight.ImmediateSlice program context header boxing scalarParameter where
  locals : LocalNames caller
  object : caller.object = header.projection.objectComposite
  boxSymbol : caller.box = boxing.box
  releaseObject : release.projection.objectComposite = header.projection.objectComposite
  releaseScalar : release.isScalar = header.isScalar
  wrapper : (caller.tag, .function (.internal (ObjectTagNatClight.objectTagNat parameter tagTemp boxTemp
    header.objectTag boxing.box header.projection.objectComposite))) ∈ program.input.definitions
  decrement : (caller.dec, .function (.internal (DataRuntimeHeaderClight.decFunction release))) ∈
    program.input.definitions
  wrapperTag : header.objectTag ≠ parameter
  wrapperBox : boxing.box ≠ parameter
  decTemp : release.projection.callTemporary ≠ release.projection.objectParameter
  decScalar : release.isScalar ≠ release.projection.objectParameter

/-- With the internal release-header callees, the byte caller returns exactly its tagged input.
No behavior of an external runtime call is assumed. -/
theorem original_steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {context caller header boxing release scalarParameter parameter tagTemp boxTemp}
    (bindings : OriginalBindings program context caller header boxing release scalarParameter parameter tagTemp boxTemp)
    (byte : UInt8) (initial : Memory.State) :
    ∃ final, initial.PreservesExistingBlocks final ∧ ∀ continuation,
      Steps (clightModel program runtime) (FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        (.calling (.internal (function caller)) [.int byte.toUInt32] continuation initial)
        (List.replicate 71 runtime.emptyTrace)
        (.returning (.long (Concrete.Runtime.taggedWord byte.toNat)) continuation.callContinuation final) := by
  let word := Concrete.Runtime.taggedWord byte.toNat
  let widened := Concrete.Runtime.Clight1Literal.widenedUInt32 byte.toUInt32
  have bound : byte.toNat < 2 ^ 63 := Nat.lt_trans byte.toNat_lt_size (by decide)
  have exactTag : (UInt32.ofNat byte.toNat).toNat = byte.toNat :=
    UInt32.toNat_ofNat_of_lt' (Nat.lt_trans byte.toNat_lt_size (by decide))
  have exactArg : widened.toNat = byte.toNat := by
    rw [Concrete.Runtime.Clight1Literal.widenedUInt32_toNat]; simp
  apply steps caller bindings.locals bindings.names byte word word 2 31 9 (initial := initial)
  · rw [bindings.boxSymbol, bindings.object]
    refine ⟨_, bindings.boxMember, bindings.toImmediateSlice.boxTypeEq, fun memory => ?_⟩
    obtain ⟨final, frame, run⟩ := Clight1.InitializationHeader.box_word_steps
      (program := program) (runtime := runtime) context bindings.width boxing widened memory
    refine ⟨final, frame, fun continuation call => ?_⟩
    rw [exactArg] at run
    have returned := run continuation
    rw [Continuation.callContinuation_of_isCall call] at returned
    exact returned
  · rw [bindings.object]
    refine ⟨_, bindings.wrapper, rfl, fun memory => ?_⟩
    obtain ⟨final, frame, run⟩ := ObjectTagNatClight.immediate_steps (runtime := runtime)
      bindings.toImmediateSlice parameter tagTemp boxTemp bindings.wrapperTag bindings.wrapperBox
      byte.toNat bound memory
    refine ⟨final, frame, fun continuation call => ?_⟩
    simpa only [exactTag, Continuation.callContinuation_of_isCall call] using run continuation
  · rw [bindings.object, ← bindings.releaseObject]
    refine ⟨_, bindings.decrement, rfl, ?_⟩
    have odd : word.toNat % 2 = 1 := by
      simp only [word, Concrete.Runtime.taggedWord, UInt64.toNat_ofNat']; omega
    apply Clight1Execution.RefCount.dec_odd_word_steps release scalarParameter bindings.decTemp
      bindings.decScalar bindings.names _ word odd
    simpa only [bindings.releaseObject, bindings.releaseScalar] using bindings.scalarMember

end CertiLean.EmitC.ByteTagCaller
