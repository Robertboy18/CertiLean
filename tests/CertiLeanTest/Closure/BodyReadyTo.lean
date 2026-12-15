/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.BodyReadyTo

/-!
# Instances of the premises of the closure body simulation to the closure blocks

`ClosureBodyReady.closureCountedRecursiveTo` (`Simulation/Concrete/Closure/BodyReadyTo.lean`)
takes a code map `code` that sends every function `f` with a partial application source function
to the block of its emitted C function (`codePointers`). Every two partial application source
functions of `f` have one identifier (`identifier_eq`), so such a map exists for every direct
context and every symbol lookup (the first example). At the function maps that map no name, the
call premises `refined`, `entries` and `closureRefined` hold for every call relation and every
code map (the other examples).
-/

namespace CertiLeanTest.Closure.BodyReadyTo

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Two partial application source functions of one function have one Clight identifier. -/
theorem identifier_eq {directContext : Direct.Context} {clightContext : ToClight.Context}
    {f : Name} {info info' : Direct.FunctionInfo}
    (source : PartialApplicationSourceFunction directContext clightContext f info)
    (source' : PartialApplicationSourceFunction directContext clightContext f info') :
    source.identifier = source'.identifier := by
  have same := source.requireFunctionEmission.symm.trans source'.requireFunctionEmission
  injection same with infoEq
  subst infoEq
  exact Option.some.inj (source.identifierResolution.symm.trans source'.identifierResolution)

/-- For every direct context and symbol lookup, a code map sends every function with a partial
application source function to the block of its identifier. -/
example (directContext : Direct.Context) (findSymbol : Clight.Ident → Option Block) :
    ∃ code : Name → Value,
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction directContext LP64ClightContext.context f info)
        block, findSymbol source.identifier = some block → code f = .pointer block Offset.zero := by
  classical
  refine
    ⟨fun f =>
      if found :
          ∃ info, ∃ source :
            PartialApplicationSourceFunction directContext LP64ClightContext.context f info,
            ∃ block, findSymbol source.identifier = some block then
        .pointer found.choose_spec.choose_spec.choose Offset.zero
      else .undefined, ?_⟩
  intro f info source block found
  have exists_source :
      ∃ info, ∃ source :
        PartialApplicationSourceFunction directContext LP64ClightContext.context f info,
        ∃ block, findSymbol source.identifier = some block :=
    ⟨info, source, block, found⟩
  have chosen :
      ∀ {other : Block},
        findSymbol exists_source.choose_spec.choose.identifier = some other → other = block := by
    intro other lookup
    rw [identifier_eq _ source, found] at lookup
    exact (Option.some.inj lookup).symm
  dsimp only
  rw [dite_eq_left exists_source, chosen exists_source.choose_spec.choose_spec.choose_spec]

/-- At functions that map no name, the calls refine at the counts and the closure heap relation. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {code : Name → Value}
    {R :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop} :
    CallsRefineAt
      (WithCounts 0 fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds P (fun _ => none) R :=
  fun _ _ _ _ _ _ _ mapped => nomatch mapped

/-- At functions that map no name, the calls of the other declarations refine from their entry
arguments at the counts and the closure heap relation. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {code : Name → Value} {name : Name}
    {R :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop} :
    (∃ d ∈ P, d.name = name) → (∃ d ∈ P, d.name ≠ name) →
      CallsRefineWith
        (fun name =>
          EntriesRun
            (ClightCallRunAt
              (WithCounts 0 fun allocation sourceState memory =>
                EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
              program runtime projectionIds)
            P name)
        P (fun _ => none) R :=
  fun _ _ _ _ _ _ _ _ _ mapped => nomatch mapped

/-- At closures that map no name, the closure calls run to the closure heap relation. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {code : Name → Value}
    {R :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop} :
    ClosureCallsRefineTo program runtime projectionIds P (fun _ => none) code
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      R :=
  fun _ _ _ _ _ _ _ mapped => nomatch mapped

end CertiLeanTest.Closure.BodyReadyTo
