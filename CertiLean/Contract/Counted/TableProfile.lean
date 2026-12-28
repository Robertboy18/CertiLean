/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.TableWitness

/-!
# Profiles at a larger set of calls

Adding a table changes only the call relation. The profile keeps the checks
of all non-call operations and the emitted member targets. The facts saying
every primitive call belongs to an earlier registry must be dropped.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

/-- Changing the primitive calls preserves the data for all of the non-call
nodes and all of the closure operations. -/
def RouteProfile.withCalls {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {p : CertiLean.Runtime.Primitives} (profile : RouteProfile program runtime ids runtimeHeader p)
    (calls : Source.CallRel (CertiLean.Runtime.model p))
    (apply : SourceValue → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop) :
    RouteProfile program runtime ids runtimeHeader { p with call := calls, applyClosure := apply } where
  literal := profile.literal
  boxing := profile.boxing.map fun ⟨steps⟩ => ⟨⟨steps.box, steps.unbox⟩⟩
  littleEndian := profile.littleEndian
  boxHeader := profile.boxHeader
  literalHeader := profile.literalHeader
  scalarBoxHeader := profile.scalarBoxHeader
  setterHeader := profile.setterHeader
  unreachableHeader := profile.unreachableHeader
  scalarBoxingLayer := profile.scalarBoxingLayer
  constructorLayer := profile.constructorLayer
  projectionHeader := profile.projectionHeader
  emittedProgram := profile.emittedProgram
  composites := profile.composites
  applications := profile.applications
  decrement := profile.decrement.map fun ⟨steps⟩ => ⟨⟨steps.decrement, steps.delete⟩⟩
  release := profile.release
  setterLayer := profile.setterLayer
  setters := profile.setters
  counts := profile.counts
  closure := profile.closure
  partialApplications := profile.partialApplications
  exclusive := profile.exclusive
  setTagHeader := profile.setTagHeader
  decrementHeader := profile.decrementHeader
  tableCalls := profile.tableCalls
  mixedDec := profile.mixedDec
  objectTags := profile.objectTags
  deleteHeader := profile.deleteHeader
  getters := profile.getters
  objectUnboxes := profile.objectUnboxes
  words := profile.words
  smallTags := profile.smallTags

/-- Add a table with the existing closure relation. -/
def RouteProfile.withTable {Op : Type} {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {p : CertiLean.Runtime.Primitives} (profile : RouteProfile program runtime ids runtimeHeader p)
    (T : Source.Model.CallTable Op) :
    RouteProfile program runtime ids runtimeHeader (p.withTable T) :=
  profile.withCalls (p.withTable T).call p.applyClosure

end CertiLean.CompCert.V318.Concrete.Runtime
