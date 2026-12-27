/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.FrameOwned

/-!
# Code pointers read by the frame of a call

The root of a goal whose value builds a closure allocates it with
`lean_alloc_closure((void*)f, n, k)`: the code pointer is the function designator of a global
function `f`, read at its function type. This module gives the reader of an entry frame that reads
such designators besides the arguments of its parameters, and the `reads` premise of
`computes_of_callsReturnOwned` (`Simulation.Header.Inline.CallSiteOwned`) for it.

* `GlobalRead.function`: a symbol of the global environment read at a function type is the
  pointer to its block, in every memory.
* `withCodePointers codes var`: the reader that reads, at a function type, the pointer to the
  block that `codes` names at the identifier, and at every other type what `var` reads.
* `reads_withCodePointers`: when every identifier of `codes` is no parameter or local variable of
  `function` and names its block in the global environment, a value that
  `withCodePointers codes (declaredParameterValue? function.parameters arguments)` reads is the
  argument of a parameter or a global read.
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- A symbol of the global environment of `clightModel program runtime`, read at a function type,
is the pointer to its block in every memory: a function type is accessed by reference. -/
theorem GlobalRead.function {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {x : Clight.Ident} {block : Concrete.Block}
    (symbol : (clightModel program runtime).findSymbol x = some block)
    (arguments : List Clight.CType) (result : Clight.CType)
    (callingConvention : Clight.CallingConvention) :
    GlobalRead program runtime x (.function arguments result callingConvention)
      (.pointer block Offset.zero) :=
  ⟨block, symbol, fun _ => by
    simp only [clightModel]
    -- `delta`, not `simp [Memory.dereference]`: the equation lemma `Memory.dereference.eq_1` is
    -- realized by `Simulation.Concrete.Reads`, which this module does not import (no second copy).
    delta Memory.dereference
    simp [Memory.dereferenceLocation, accessMode]⟩

/-- The reader `var` with the code pointers `codes`: read at a function type, an identifier that
`codes` names reads the pointer to its block (the first block `codes` names at it); at every other
type, an identifier reads what `var` reads. -/
def withCodePointers (codes : List (Clight.Ident × Concrete.Block))
    (var : Clight.Ident → Clight.CType → Option Concrete.Value) (x : Clight.Ident) :
    Clight.CType → Option Concrete.Value
  | .function .. => (codes.lookup x).map fun block => .pointer block Offset.zero
  | t => var x t

/-- **The reads of a frame with code pointers.** Let every identifier of `codes` be no parameter
or local variable of `function` and name its block in the global environment of
`clightModel program runtime`. A value `u` that
`withCodePointers codes (declaredParameterValue? function.parameters arguments)` reads at `x` and
`t` is the argument of the parameter `x` of type `t` (`ParameterValueMember`), or `x` is no
parameter or local variable and `u` is the global `x` read at `t` (`GlobalRead`): the `reads`
premise of `computes_of_callsReturnOwned`. -/
theorem reads_withCodePointers {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {codes : List (Clight.Ident × Concrete.Block)}
    (codesGlobal : ∀ code ∈ codes,
      code.1 ∉ (function.parameters ++ function.variables).map Prod.fst ∧
        (clightModel program runtime).findSymbol code.1 = some code.2) :
    ∀ {x t u}, withCodePointers codes (declaredParameterValue? function.parameters arguments) x t =
        some u →
      ParameterValueMember x t u function.parameters arguments ∨
        x ∉ (function.parameters ++ function.variables).map Prod.fst ∧
          GlobalRead program runtime x t u := by
  intro x t u read
  unfold withCodePointers at read
  split at read
  · obtain ⟨block, found, rfl⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨before, after, split, _⟩ := List.lookup_eq_some_iff.mp found
    obtain ⟨absent, symbol⟩ := codesGlobal (x, block) (by rw [split]; simp)
    exact .inr ⟨absent, GlobalRead.function symbol _ _ _⟩
  · exact .inl (member_of_declaredParameterValue? read)

end CertiLean.Runtime.Header.Inline
