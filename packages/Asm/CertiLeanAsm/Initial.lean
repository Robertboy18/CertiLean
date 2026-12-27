/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.EntryCheck

@[expose] public section

/-!
# The initial-state check of a Clight program

`initialCheck`, a Bool that the kernel evaluates: the initial memory of the program exists and its
`main` names a function of type `int(void)`. `initialCheck_sound`, for every checked program and every
runtime interface: if the check holds, the program has an initial state (`InitialState`). The initial
state does not depend on the runtime interface.
-/

namespace CertiLean

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete

/-- The initial-state check of `program`: its initial memory exists, and `main` names a function of
type `int(void)`. -/
def initialCheck (program : CheckedProgram) : Bool :=
  match Global.initialMemory program.input,
      (Global.ofProgram program.input).findSymbol program.input.main with
  | some _, some block =>
    match (Global.ofProgram program.input).findFunctionPointer block with
    | some function => Source.Claim.typeBeq (ClightSemantics.fundefType function)
        (.function [] (.int .i32 .signed Clight.noAttr) Clight.defaultCallingConvention)
    | none => false
  | _, _ => false

/-- **The initial-state check is sound (every program, every runtime interface).** If
`initialCheck program` holds, then `program` has an initial state at `runtime`. -/
theorem initialCheck_sound {program : CheckedProgram} (checked : initialCheck program = true)
    (runtime : Concrete.Runtime.Interface) :
    ∃ state, ClightSemantics.InitialState (clightModel program runtime) program.input state := by
  unfold initialCheck at checked
  split at checked
  next memory block hmemory hsymbol =>
    split at checked
    next function hfunction =>
      have hm : (clightModel program runtime).initialMemory program.input = some memory := hmemory
      have hs : (clightModel program runtime).findSymbol program.input.main = some block := hsymbol
      have hf : (clightModel program runtime).findFunctionPointer block = some function :=
        hfunction
      exact ⟨_, .main hm hs hf (Source.Claim.eq_of_typeBeq checked)⟩
    next => cases checked
  next => cases checked

end CertiLean
