/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.RenameLocals
public import CertiLean.Simulation.Concrete.Data.Runtime
public import CertiLean.Simulation.Concrete.Layers.ClosureApplication

/-!
# The runtime layers in two programs with the same calls

Three runtime layers speak of the program: the constructors and the scalar setters write a field at a
C type of its composite types, and `lean_apply_n` runs a function of the program. So a layer is the
same at two programs with the same composite types and the same calls
(`CertiLean.CompCert.V318.Concrete.SameCalls`):

* `DataRuntimeIncludes.congr`: a runtime with the data rules of one program has those of the other;
* `ClosureApplicationRuntimeLayer.Call.move`: a call of `lean_apply_n` in one program is one in the
  other, and `ClosureApplicationRuntimeLayer.extend_congr`: the runtime with these calls is one
  runtime for both.

These are facts about the model of the runtime, for all programs. They make no compilation claim.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

variable {first second : CheckedProgram}

/-- The rules of the constructors depend on the composite types of the program only. -/
theorem ConstructorRuntimeLayer.Includes.congr {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} (composites : second.composites = first.composites)
    (includes : ConstructorRuntimeLayer.Includes runtime first ids) :
    ConstructorRuntimeLayer.Includes runtime second ids := by
  refine ⟨fun call => includes.call ?_⟩
  cases call with
  | allocation tagFit objectFieldsFit scalarBytesFit external_eq arguments_eq trace_eq result_eq
      transition =>
      exact .allocation tagFit objectFieldsFit scalarBytesFit external_eq arguments_eq trace_eq
        result_eq transition
  | setter indexFit external_eq arguments_eq trace_eq result_eq assignment =>
      exact .setter indexFit external_eq arguments_eq trace_eq result_eq (composites ▸ assignment)

/-- The rules of the scalar setters depend on the composite types of the program only. -/
theorem ScalarSetRuntimeLayer.Includes.congr {runtime : Runtime.Interface}
    (composites : second.composites = first.composites)
    (includes : ScalarSetRuntimeLayer.Includes runtime first) :
    ScalarSetRuntimeLayer.Includes runtime second := by
  refine ⟨fun call => includes.call ?_⟩
  cases call with
  | scalar type offsetFit external_eq arguments_eq trace_eq result_eq assignment =>
      exact .scalar type offsetFit external_eq arguments_eq trace_eq result_eq
        (composites ▸ assignment)
  | usize indexFit external_eq arguments_eq trace_eq result_eq assignment =>
      exact .usize indexFit external_eq arguments_eq trace_eq result_eq (composites ▸ assignment)
  | setTag tagFit external_eq arguments_eq trace_eq result_eq assignment =>
      exact .setTag tagFit external_eq arguments_eq trace_eq result_eq (composites ▸ assignment)

/-- A runtime with the data rules of a program has those of every program with the same composite
types. -/
theorem DataRuntimeIncludes.congr {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} (composites : second.composites = first.composites)
    (includes : DataRuntimeIncludes runtime first ids) : DataRuntimeIncludes runtime second ids :=
  { includes with
    constructor := includes.constructor.congr composites
    scalarSet := includes.scalarSet.congr composites }

namespace ClosureApplicationRuntimeLayer

/-- **A call of `lean_apply_n` in `first` is one in `second`**, when every function of `first` has at
its pointer a function of `second` with the same calls: the rule takes the function at the code
pointer of the closure and one call of it. -/
theorem Call.move (moves : CallsMove first second) {base : Runtime.Interface}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : Call first base external arguments memory trace result finalMemory) :
    Call second base external arguments memory trace result finalMemory := by
  cases call with
  | exclusive external_eq arguments_eq length_eq call release calleeLookup calleeType run silent
      trace_eq =>
      obtain ⟨_, found, moved⟩ := moves calleeLookup
      exact .exclusive external_eq arguments_eq length_eq call release found
        (moved.type.trans calleeType) (moved.runs _ _ _ _ _ _ run) silent trace_eq
  | shared external_eq arguments_eq length_eq direct countRead notExclusive tagRead arityRead
      fixedCountRead calleeRead loads increments release calleeLookup calleeType run silent
      trace_eq =>
      obtain ⟨_, found, moved⟩ := moves calleeLookup
      exact .shared external_eq arguments_eq length_eq direct countRead notExclusive tagRead
        arityRead fixedCountRead calleeRead loads increments release found
        (moved.type.trans calleeType) (moved.runs _ _ _ _ _ _ run) silent trace_eq

/-- **The runtime with the calls of `lean_apply_n` is one runtime for two programs with the same
calls.** -/
theorem extend_congr (same : SameCalls first second) (base : Runtime.Interface) :
    extend second base = extend first base :=
  congrArg (externalUnion base) <| funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    funext fun _ => funext fun _ => propext ⟨.move same.back, .move same.calls⟩

end ClosureApplicationRuntimeLayer

end CertiLean.CompCert.V318.Concrete.Runtime
