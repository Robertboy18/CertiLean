/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Arguments
public import CertiLean.EndToEnd.Closing.ForwardLayout

/-! # Calling a wrapper with arguments of their types

The claim of a wrapper around a loop (`ClosureWrapperRootsRefines`,
`AccumulatorWrapperRootsRefines`) asks the caller for spine values among the values that it
forwards to the loop (`ParametersSpines` of the loop's spines at the forwarded values). Pulled back
to the wrapper's parameters (`forwardedSpines`), those spines are positions of the wrapper's own
arguments. When the types of the parameters cover them (`TypeTable.SpinesCovered`), arguments that
represent Lean values of their types (the assumption `ArgumentsRepresent`) are spine values there
(`ArgumentsRepresent.spines`), and so are the forwarded values after the scalar writes and the
argument permutation (`forwardedSpines.of_parameters`).

So the claim holds under the premise that the arguments represent values of their types or the
forwarded values are spine values (`ClosureWrapperRootsRefines.assumed`,
`AccumulatorWrapperRootsRefines.assumed`, at the heads `ClosureWrapperRootsUnder` and
`AccumulatorWrapperRootsUnder`), and that claim gives the claim again
(`ClosureWrapperRootsRefines.of_assumed`, `AccumulatorWrapperRootsRefines.of_assumed`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {init : ForwardScalars} {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
    {input member : Closing.Input} {args : Array (Arg .impure)} {code : Name → Value}
    {spines : List (FVarId × List Nat)}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

/-- **The claim of a wrapper under the assumption.** When the parameters of the wrapper have
distinct names, its scalar constructors fit the switch discriminant (`checked`) and the types
`types` of its parameters cover the spines pulled back to them (`covered`), the claim holds when
the arguments represent values of `types` (`ArgumentsRepresent`) or the forwarded values are spine
values. -/
theorem ClosureWrapperRootsRefines.assumed {keep : Param .impure → Bool} {closures : Bool}
    (refines : ClosureWrapperRootsRefines init program runtime ids globals input member args code
      keep spines closures applyClosure)
    (table : TypeTable) (types : List ArgumentType)
    (checked : (decide (input.declaration.params.toList.map fun p => p.fvarId.name).Nodup &&
      init.bounded) = true)
    (covered : table.SpinesCovered
      (forwardedSpines member.declaration.params.toList args.toList spines)
      input.declaration.params.toList types = true) :
    ClosureWrapperRootsUnder init program runtime ids globals input member args code keep closures
      applyClosure fun state arguments forwarded =>
        ArgumentsRepresent table types state arguments ∨
          ParametersSpines spines state member.declaration.params.toList forwarded := by
  intro arguments state entry result body forwarded typed bound evaluated pre ran
  refine refines arguments state entry result body forwarded typed bound evaluated ?_ ran
  rcases pre with represent | spined
  · exact forwardedSpines.of_parameters checked (ArgumentsRepresent.spines covered represent)
      bound evaluated
  · exact spined

/-- **The claim of a wrapper again**, from the claim under the assumption: its premise holds of
forwarded spine values. -/
theorem ClosureWrapperRootsRefines.of_assumed {keep : Param .impure → Bool} {closures : Bool}
    {table : TypeTable} {types : List ArgumentType}
    (assumed : ClosureWrapperRootsUnder init program runtime ids globals input member args code
      keep closures applyClosure fun state arguments forwarded =>
        ArgumentsRepresent table types state arguments ∨
          ParametersSpines spines state member.declaration.params.toList forwarded) :
    ClosureWrapperRootsRefines init program runtime ids globals input member args code keep spines
      closures applyClosure := by
  intro arguments state entry result body forwarded typed bound evaluated spined ran
  exact assumed arguments state entry result body forwarded typed bound evaluated (.inr spined) ran

/-- **The claim of a wrapper around an accumulator loop under the assumption**, at the conditions
of `ClosureWrapperRootsRefines.assumed`. -/
theorem AccumulatorWrapperRootsRefines.assumed {frame : List FVarId}
    (refines : AccumulatorWrapperRootsRefines init program runtime ids globals frame input member
      args code spines applyClosure)
    (table : TypeTable) (types : List ArgumentType)
    (checked : (decide (input.declaration.params.toList.map fun p => p.fvarId.name).Nodup &&
      init.bounded) = true)
    (covered : table.SpinesCovered
      (forwardedSpines member.declaration.params.toList args.toList spines)
      input.declaration.params.toList types = true) :
    AccumulatorWrapperRootsUnder init program runtime ids globals frame input member args code
      applyClosure fun state arguments forwarded =>
        ArgumentsRepresent table types state arguments ∨
          ParametersSpines spines state member.declaration.params.toList forwarded := by
  intro arguments state entry result body forwarded typed bound evaluated pre ran
  refine refines arguments state entry result body forwarded typed bound evaluated ?_ ran
  rcases pre with represent | spined
  · exact forwardedSpines.of_parameters checked (ArgumentsRepresent.spines covered represent)
      bound evaluated
  · exact spined

/-- **The claim of a wrapper around an accumulator loop again**, from the claim under the
assumption. -/
theorem AccumulatorWrapperRootsRefines.of_assumed {frame : List FVarId}
    {table : TypeTable} {types : List ArgumentType}
    (assumed : AccumulatorWrapperRootsUnder init program runtime ids globals frame input member
      args code applyClosure fun state arguments forwarded =>
        ArgumentsRepresent table types state arguments ∨
          ParametersSpines spines state member.declaration.params.toList forwarded) :
    AccumulatorWrapperRootsRefines init program runtime ids globals frame input member args code
      spines applyClosure := by
  intro arguments state entry result body forwarded typed bound evaluated spined ran
  exact assumed arguments state entry result body forwarded typed bound evaluated (.inr spined) ran

end CertiLean.EndToEnd
