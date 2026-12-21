/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation.WordRun
import CertiLean.Simulation.Concrete.WordProgramStore

/-! # Storing small natural literals through the word wrapper

For a recording linked with the 64-bit `clight1` configuration whose file demands the word
boundary, at any runtime and for local environments that do not bind the name of
`lean_uint64_to_nat`: `wordCallResolution` resolves the emitted call of that function on a
constant argument, and `smallWordStore` runs the call and the assignment of its result to an
object-pointer local for a value below `2 ^ 63`, from a memory with `LocalAllocationInvariant`,
with empty traces and the effects of `WordProgramBoundary.SmallWordStoreEffect`.
`smallWordAssignment` applies this to the statement emitted and lowered for a let of a natural
literal `value` with `UInt32.size ≤ value < 2 ^ 63` into an object local, in an emitter context
with the LP64 target: the destination holds the tagged word, other valid blocks are unchanged and
`LocalAllocationInvariant` still holds.
-/

namespace CertiLean.EndToEnd.Config.WordLinked

open Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation Concrete.Laws

variable {initializers : List String} {main : Clight.Ident} {e : Evaluation} {r : Recording}

local notation "ctx" => LP64ClightContext.context
local notation "literalCfg" => Config.mk ctx rfl HeaderStage.clight1 initializers main
local notation "objectType" => RuntimeHeaderClight.objectPointerType ctx
local notation "wordBody" => UIntHeaderClight.uint64ToNatFunction LP64ClightContext.sourceIdentifier
local notation "wordName" => LP64ClightContext.sourceIdentifier "lean_uint64_to_nat"

/-- The emitted designator and constant argument resolve at any word, before the wrapper branches. -/
theorem wordCallResolution (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    (locals : ClightSemantics.LocalEnvironment (clightModel linked.program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel linked.program runtime)) (memory : Memory.State)
    (absent : locals wordName = none) (value : Nat) :
    Nonempty (ClightSemantics.CallResolution (clightModel linked.program runtime) locals temps memory
      WordNatural.functionExpression [WordNatural.argument value] [ScalarClight.uint64Type] objectType
      Clight.defaultCallingConvention [.long (UInt64.ofNat value)] (.internal wordBody)) := by
  obtain ⟨boundary⟩ := linked.programBoundary valid needed
  exact boundary.wordCallResolution runtime locals temps memory absent value

/-- Keep the actual store witness so source-state simulation can account for the changed destination. -/
theorem smallWordStore (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    {value : Nat} (small : value < 2 ^ 63) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel linked.program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel linked.program runtime)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime))
    (absent : locals wordName = none)
    (allocated : Memory.LocalAllocationInvariant linked.program.composites locals memory) (temporary : Clight.Ident)
    {identifier : Clight.Ident} {destinationBlock : Block} (lookup : locals identifier = some (destinationBlock, objectType))
    {left : Clight.Expr} (typed : left = .variable identifier objectType) :
    ∃ traces afterCall stored,
      ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
        (.executing caller (.sequence (.sequence .skip (.call (some temporary) WordNatural.functionExpression [WordNatural.argument value]))
          (.assign left (.tempVariable temporary objectType))) continuation locals temps memory) traces
        (.executing caller .skip continuation locals
          (temps.set temporary (.long (Concrete.Runtime.taggedWord value))) stored) ∧
      (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧
      WordProgramBoundary.SmallWordStoreEffect linked.program locals memory destinationBlock value afterCall stored := by
  obtain ⟨boundary⟩ := linked.programBoundary valid needed
  exact boundary.smallWordStore runtime small caller locals temps memory continuation absent allocated temporary lookup
    typed

end CertiLean.EndToEnd.Config.WordLinked
