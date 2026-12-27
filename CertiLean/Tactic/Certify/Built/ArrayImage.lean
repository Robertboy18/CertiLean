/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Built.ArgumentGraph

/-! # Calls from allocated argument graphs on the array route -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Construct a memory before choosing the call, from the source graph
alone. The same memory works for every terminating typed call, every
ghost and every caller frame. The source sees the subheap reachable
from the arguments. Every original caller block is preserved. -/
def ArrayImageRuns (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : MpzGhost → Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (primitives : CertiLean.Runtime.Primitives)
    (function : Clight.Function) (d : Decl .impure) (code : Code .impure) : Prop :=
  ∀ pointers s, ArgumentGraph pointers s → ∀ initial : Memory.State,
  ∃ a memory, initial.PreservesExistingBlocks memory ∧
    AllocationStateRelation ids initial.validBlock a s memory ∧
    ∀ (ghost : MpzGhost) args entry result last,
      ParametersTyped d.params.toList args →
      bindParams (Runtime.model primitives) d.params.toList args
        (Source.Model.enter (s.reachedBy args)) = some entry →
      Exec (Runtime.model primitives) .empty entry code (.returned result last) →
      ∀ values, a.ArgumentsRelation (nonvoidEntries d.params.toList args) values →
      ArgumentsCasted program (runtime ghost) memory (function.parameters.map Prod.snd) values →
      ∀ (caller : Clight.Function)
        (locals : ClightSemantics.LocalEnvironment (clightModel program (runtime ghost)))
        (temps : ClightSemantics.TempEnvironment (clightModel program (runtime ghost)))
        (cont : ClightSemantics.Continuation (clightModel program (runtime ghost)))
        (tmp : Clight.Ident),
      ∃ value finalMemory final traces,
        ClightSemantics.Steps (clightModel program (runtime ghost))
          (Clight1FunctionEntry program (runtime ghost))
          (.calling (.internal function) values (.call (some tmp) caller locals temps cont) memory)
          traces (.executing caller .skip cont locals (temps.set tmp value) finalMemory) ∧
        a.Extends final ∧ memory.PreservesReservedBlocks initial.validBlock finalMemory ∧
        AllocationStateRelation ids initial.validBlock final (Source.Model.leave s last) finalMemory ∧
        good final (Source.Model.leave s last) finalMemory ∧
        final.ValueRelation result value ∧ GeneratedValueType result d.type

/-- Supply every representation, including counts, by allocation in the
caller memory. Keep the original runtime, source model and postcondition. -/
theorem ArgumentsArrayRuns.graph {good program runtime ids primitives function d code}
    (runs : ArgumentsArrayRuns good program runtime ids primitives function d code) :
    ArrayImageRuns good program runtime ids primitives function d code := by
  intro pointers s graph initial
  obtain ⟨a, m, -, kept, held⟩ := graph.place .witness initial
  refine ⟨a, m, kept, held.relation ids, ?_⟩
  intro ghost args entry result last typed bind run values rel casts caller locals temps cont tmp
  exact runs ghost args s entry result last typed bind run initial.validBlock a m values
    caller locals temps cont tmp (held.relation ids) (ArgumentGraph.represented held args)
    held.reservedValid rel casts

end CertiLean.EndToEnd
