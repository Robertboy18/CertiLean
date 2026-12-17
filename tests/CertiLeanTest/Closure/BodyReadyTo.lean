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
context and every symbol lookup: `sourceCode` (`sourceCode_pointers`), which sends a function whose
source functions have one identifier to its block also when it has none
(`sourceCode_of_identifier`, with `identifier_of_resolved`). At the function maps that map no
name, the call premises `refined`, `entries` and `closureRefined` hold for every call relation and
every code map (the examples).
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

/-- A partial application source function of `f` has the identifier `ident` when the LP64
context names by `ident` the C name of the function facts that the direct context resolves `f` to
(`resolved`). -/
theorem identifier_of_resolved {directContext : Direct.Context} {f : Name}
    {info : Direct.FunctionInfo} {ident : Clight.Ident}
    (resolved :
      (match Direct.requireFunction directContext f with
        | .ok info => LP64ClightContext.context.identifier info.cName
        | .error _ => none) = some ident)
    (source : PartialApplicationSourceFunction directContext LP64ClightContext.context f info) :
    source.identifier = ident := by
  rw [source.requireFunctionEmission] at resolved
  exact Option.some.inj (source.identifierResolution.symm.trans resolved)

open Classical in
/-- The code map that sends every function with a partial application source function in the
direct context `directContext` to the block that `findSymbol` gives its identifier, and every
other name to `fallback`. -/
noncomputable def sourceCode (directContext : Direct.Context)
    (findSymbol : Clight.Ident → Option Block) (fallback : Value) : Name → Value := fun f =>
  if found :
      ∃ info, ∃ source :
        PartialApplicationSourceFunction directContext LP64ClightContext.context f info,
        ∃ block, findSymbol source.identifier = some block then
    .pointer found.choose_spec.choose_spec.choose Offset.zero
  else fallback

/-- For every direct context, symbol lookup and fallback, `sourceCode` sends every function with a
partial application source function to the block of its identifier: every two such source
functions have one identifier (`identifier_eq`). -/
theorem sourceCode_pointers {directContext : Direct.Context}
    {findSymbol : Clight.Ident → Option Block} {fallback : Value} {f : Name}
    {info : Direct.FunctionInfo}
    (source : PartialApplicationSourceFunction directContext LP64ClightContext.context f info)
    (block : Block) (found : findSymbol source.identifier = some block) :
    sourceCode directContext findSymbol fallback f = .pointer block Offset.zero := by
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
  unfold sourceCode
  rw [dite_eq_left exists_source, chosen exists_source.choose_spec.choose_spec.choose_spec]

/-- At a function `f` whose partial application source functions all have the identifier `ident`
(`identifier`), which `findSymbol` sends to `block` (`symbol`), `sourceCode` at the fallback
`block` sends `f` to `block`, whether `f` has such a source function or not. -/
theorem sourceCode_of_identifier {directContext : Direct.Context}
    {findSymbol : Clight.Ident → Option Block} {f : Name} {ident : Clight.Ident} {block : Block}
    (identifier :
      ∀ {info : Direct.FunctionInfo}
        (source : PartialApplicationSourceFunction directContext LP64ClightContext.context f info),
        source.identifier = ident)
    (symbol : findSymbol ident = some block) :
    sourceCode directContext findSymbol (.pointer block Offset.zero) f =
      .pointer block Offset.zero := by
  by_cases found :
      ∃ info, ∃ source :
        PartialApplicationSourceFunction directContext LP64ClightContext.context f info,
        ∃ block, findSymbol source.identifier = some block
  · obtain ⟨_, source, -⟩ := found
    exact sourceCode_pointers source block (by rw [identifier source]; exact symbol)
  · unfold sourceCode
    rw [dite_eq_right_of_eq_false (eq_false found)]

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
