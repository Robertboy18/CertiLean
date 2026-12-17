/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.LinkedByteTag
import CertiLean.ToClight.LP64

namespace CertiLean.EmitC.ByteTagCaller

open CertiLean.CompCert.V318 Concrete ClightSemantics

/-- The seven original helpers use one identifier supply, including the lowered wrapper. -/
def lp64Ids : OriginalImmediateHeader.Identifiers :=
  ((OriginalImmediateHeader.identifiers LP64ClightContext.context).toOption).get (by decide +kernel)

theorem lp64Ids_eq : OriginalImmediateHeader.identifiers LP64ClightContext.context = .ok lp64Ids := rfl

theorem lp64HeaderNames : HeaderNames LP64ClightContext.context lp64Ids :=
  ⟨rfl, rfl, rfl, rfl, by decide +kernel⟩

instance (layout : Layout) : Decidable (LocalNames layout) :=
  let locals := [layout.parameter, layout.saved, layout.result]
  decidable_of_iff (locals.Nodup ∧ layout.box ∉ locals ∧ layout.tag ∉ locals ∧ layout.dec ∉ locals)
    ⟨fun ⟨distinct, box, tag, dec⟩ => ⟨distinct, box, tag, dec⟩,
      fun names => ⟨names.distinct, names.box, names.tag, names.dec⟩⟩

/-- Recover the LP64 layout and reject aliases before checking the full function body. -/
def lp64Layout? (fn : Clight.Function) : Option Layout :=
  (layout? lp64Ids fn).filter fun layout => decide (LocalNames layout)

/-- Run the actual lowered function, not just a reconstruction from its names. -/
theorem lp64_steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface} {fn caller}
    (layout : lp64Layout? fn = some caller) (body : fn = function caller)
    (unique : (program.input.definitions.map Prod.fst).Nodup)
    (present : ∀ entry ∈ required LP64ClightContext.context lp64Ids, entry ∈ program.input.definitions)
    (byte : UInt8) (initial : Memory.State) :
    ∃ final, initial.PreservesExistingBlocks final ∧ ∀ continuation,
      Steps (clightModel program runtime) (FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        (.calling (.internal fn) [.int byte.toUInt32] continuation initial) (List.replicate 71 runtime.emptyTrace)
        (.returning (.long (Concrete.Runtime.taggedWord byte.toNat)) continuation.callContinuation final) := by
  obtain ⟨recovered, locals⟩ := Option.filter_eq_some_iff.mp layout
  rw [body]
  exact original_steps (bindings_of_layout lp64HeaderNames recovered (of_decide_eq_true locals) unique present) byte initial

end CertiLean.EmitC.ByteTagCaller
