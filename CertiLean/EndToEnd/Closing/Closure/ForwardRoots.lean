/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Forward
public import CertiLean.EndToEnd.Closing.Closure.ReachedPaths
public import CertiLean.EndToEnd.Closing.SpineLayout

/-! # Forwarding calls from owned roots

The wrapper may permute or repeat its arguments, and may first bind scalar
constructors. Ownership therefore concerns the values forwarded to the loop.
The original claim remains available for arbitrary caller memories.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- On reached heaps with the kept arguments as roots, under the premise `pre` on the caller's
state, the arguments and the forwarded values. The loop has no tagged or shared selectors. -/
def ClosureWrapperRootsUnder (init : ForwardScalars) (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (input member : Closing.Input) (args : Array (Arg .impure)) (code : Name → Value)
    (keep : Param .impure → Bool) (closures : Bool)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (pre : CertiLean.Runtime.State → List CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      Prop) : Prop :=
  let prim := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
    [member.declaration]
  ∀ arguments state entryState result bodyState forwarded,
    ParametersTyped input.declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model prim) input.declaration.params.toList arguments
      (Source.Model.enter state) = some entryState →
    Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame entryState) args.toList =
      some forwarded →
    pre state arguments forwarded →
    Exec (CertiLean.Runtime.model prim) .empty entryState input.code (.returned result bodyState) →
    ClosureRootsRun program runtime ids code closures input.function
      (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments)
      (keptArguments keep member.declaration.params.toList forwarded) state
      (Source.Model.leave state bodyState) result

/-- On reached heaps with the kept arguments as roots, the caller supplies
the spine facts about the forwarded values. The loop has no tagged or shared selectors. -/
def ClosureWrapperRootsRefines (init : ForwardScalars) (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (input member : Closing.Input) (args : Array (Arg .impure)) (code : Name → Value)
    (keep : Param .impure → Bool) (spines : List (FVarId × List Nat))
    (closures : Bool)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ClosureWrapperRootsUnder init program runtime ids globals input member args code keep closures
    applyClosure fun state _ forwarded =>
      ParametersSpines spines state member.declaration.params.toList forwarded

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
    {input member : Closing.Input} {args : Array (Arg .impure)} {code : Name → Value}
    {keep : Param .impure → Bool} {spines : List (FVarId × List Nat)}
    {room : Nat} {closures : Bool}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

/-- The selector keeps any surplus arguments. Equal lengths rule out that
case, including calls with erased parameters or repeated argument values. -/
private theorem unselected {params : List (Param .impure)} {values : List CertiLean.Runtime.Value}
    (same : values.length = params.length) :
    keptArguments (fun _ => false) params values = [] := by
  induction params generalizing values with
  | nil => simp at same; subst values; rfl
  | cons p ps ih =>
    cases values with
    | nil => rfl
    | cons v vs => exact ih (Nat.succ.inj same)

/-- Derive release readiness from the owned roots and the increment budget
from the reached heap. The wrapper certificate handles the actual execution. -/
theorem ScalarWrapperRefines.roots {init : ForwardScalars}
    (refines : ScalarWrapperRefines init program runtime ids globals input member args code
      keep (fun _ => false) (fun _ => false) spines room closures applyClosure)
    (fits : 1 + room < 2 ^ 31) (arity : args.size = member.declaration.params.size) :
    ClosureWrapperRootsRefines init program runtime ids globals input member args code
      keep spines closures applyClosure := by
  intro arguments state entry result body forwarded typed bound evaluated spine ran
  have sizes : forwarded.length = member.declaration.params.toList.length := by
    rw [(Source.Readback.evalArgs?_sound evaluated).length_eq]
    simpa using arity
  have empty := unselected sizes
  apply ClosureRootsRun.of_ready
  intro ready allocation memory values reached
  exact ClosureReachedRun.of_callRun
    (refines arguments state entry result body forwarded typed bound evaluated
      ⟨ready, reached.countsFit fits, by simp [empty], by simp [empty, CertiLean.Runtime.SharedValues], spine⟩ ran)
    allocation memory values reached

/-- A direct wrapper has an empty scalar prefix. The checked binding fixes
the same frame that forwarding uses to read the callee arguments. -/
theorem ClosureWrapperRefines.roots
    (refines : ClosureWrapperRefines program runtime ids globals input member args code
      keep (fun _ => false) (fun _ => false) spines room closures applyClosure)
    (fits : 1 + room < 2 ^ 31) (arity : args.size = member.declaration.params.size) :
    ClosureWrapperRootsRefines .done program runtime ids globals input member args code
      keep spines closures applyClosure := by
  refine ScalarWrapperRefines.roots (room := room) ?_ fits arity
  intro arguments state entry result body forwarded typed bound evaluated pre ran
  apply refines arguments state entry result body forwarded typed bound _ pre ran
  simp only [forwardedArguments, bound]
  exact evaluated

/-- The original wrapper claim at all reached heaps under its existing
ownership policy. No condition on forwarded values. -/
def ForwardedRuns (init : ForwardScalars) (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (input member : Closing.Input) (args : Array (Arg .impure)) (code : Name → Value)
    (keep : Param .impure → Bool) (closures : Bool)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ClosureWrapperRootsUnder init program runtime ids globals input member args code keep closures
    applyClosure (fun _ _ _ => True)

/-- Supply all forwarded field paths from the reached roots. -/
theorem PathWrapper.roots {init : ForwardScalars}
    (refines : PathWrapper true init program runtime ids globals input member args code
      keep (fun _ => false) (fun _ => false) spines room closures applyClosure)
    (fits : 1 + room < 2 ^ 31) (arity : args.size = member.declaration.params.size)
    (ok : pathsKept keep spines member.declaration.params.toList = true) :
    ForwardedRuns init program runtime ids globals input member args code keep closures applyClosure := by
  intro arguments state entry result body forwarded typed bound evaluated _ ran _ _ roots
  have sizes : forwarded.length = member.declaration.params.toList.length := by
    rw [(Source.Readback.evalArgs?_sound evaluated).length_eq]
    simpa using arity
  have empty := unselected sizes
  intro allocation memory values reached
  exact ClosureReachedRun.of_callRun
    (refines arguments state entry result body forwarded typed bound evaluated
      ⟨roots.argumentsReady, reached.countsFit fits, by simp [empty],
        by simp [empty, CertiLean.Runtime.SharedValues], roots.paths ok⟩ ran)
    allocation memory values reached

end CertiLean.EndToEnd
