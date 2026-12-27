/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Accumulator
public import CertiLean.EndToEnd.Closing.Closure.ForwardRoots
public import CertiLean.EndToEnd.Closing.SpineLayout

/-! # Calling a wrapper with allocated arguments

Follow each spine back across the call to its source local. A scalar
prefix can supply that local itself. No shape condition is imposed on
fields outside the requested spines.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- Scalar constructors used as spine roots must fit the switch discriminant. -/
def ForwardScalars.bounded : ForwardScalars → Bool
  | .done => true
  | .step _ info _ _ _ rest => decide (info.cidx < UInt32.size) && rest.bounded

/-- A scalar assignment either supplies a bounded tag or leaves the requested
local untouched. The same reasoning covers repeated writes. -/
theorem ForwardScalars.localsSpines {init : ForwardScalars}
    {spines : List (FVarId × List Nat)} {state : CertiLean.Runtime.State}
    (fits : init.bounded) (holds : LocalsSpines spines state) :
    LocalsSpines spines (init.frame state) := by
  induction init generalizing state with
  | done => exact holds
  | step d info _ _ _ _ ih =>
    simp only [bounded, Bool.and_eq_true, decide_eq_true_eq] at fits
    exact ih fits.2 (holds.write_of_spines fun _ _ => .tagged _ fits.1)

/-- Pull the callee's spine requirements back to the local variables passed
at the call. Erased arguments always evaluate to the tag zero. -/
def forwardedSpines (params : List (Param .impure)) (args : List (Arg .impure))
    (spines : List (FVarId × List Nat)) : List (FVarId × List Nat) :=
  (params.zip args).flatMap fun (p, a) =>
    match a with
    | .erased => []
    | .fvar x => spines.filterMap fun (y, indices) =>
        if y.name == p.fvarId.name then some (x, indices) else none

/-- The computed requirements suffice for each evaluated argument, including
repeated occurrences of the same local with different projection indices. -/
theorem forwardedSpines.sound {primitives : CertiLean.Runtime.Primitives}
    {params : List (Param .impure)} {args : List (Arg .impure)}
    {spines : List (FVarId × List Nat)} {state : CertiLean.Runtime.State}
    {values : List CertiLean.Runtime.Value}
    (holds : LocalsSpines (forwardedSpines params args spines) state)
    (evaluated : EvalArgs (CertiLean.Runtime.model primitives) state args values) :
    ParametersSpines spines state params values := by
  intro p value pair indices selected
  obtain ⟨arg, zipped, eval⟩ := evaluated.exists_arg_of_mem_zip pair
  cases arg with
  | erased =>
    rw [eval.erased_value]
    exact .tagged 0 (by decide)
  | type _ impure => cases impure
  | fvar x =>
    apply holds x indices _ value eval.fvar_read
    apply List.mem_flatMap.mpr
    refine ⟨(p, .fvar x), zipped, ?_⟩
    exact List.mem_filterMap.mpr ⟨(p.fvarId, indices), selected, by simp⟩

/-- Spine values at the requirements pulled back to the wrapper's parameters supply the callee
spines after the scalar writes and the argument permutation, for either kind of wrapper. -/
theorem forwardedSpines.of_parameters {prim : CertiLean.Runtime.Primitives}
    {init : ForwardScalars} {params targets : List (Param .impure)}
    {args : Array (Arg .impure)} {spines : List (FVarId × List Nat)}
    {state entry : CertiLean.Runtime.State} {arguments forwarded : List CertiLean.Runtime.Value}
    (checked : (decide (params.map fun p => p.fvarId.name).Nodup && init.bounded) = true)
    (spined : ParametersSpines (forwardedSpines targets args.toList spines) state params arguments)
    (bound : bindParams (CertiLean.Runtime.model prim) params arguments
      (Source.Model.enter state) = some entry)
    (evaluated : Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame entry)
      args.toList = some forwarded) :
    ParametersSpines spines state targets forwarded := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨nodup, fits⟩ := checked
  have holds := LocalsSpines.of_bindParams (primitives := prim)
    (start := Source.Model.enter state) nodup (fun _ _ _ _ => rfl) spined rfl bound
  have forwardedHolds := forwardedSpines.sound (ForwardScalars.localsSpines fits holds)
    (Source.Readback.evalArgs?_sound evaluated)
  intro p v pair indices selected
  exact (forwardedHolds p v pair indices selected).of_heap_eq
    (((init.heap_next entry).1.trans (CertiLean.Runtime.State.heap_next_of_bindParams bound).1).symm)

/-- A checked input layout supplies the callee spines after the scalar
writes and the argument permutation, for either kind of wrapper. -/
theorem forwardedSpines.of_layout {prim : CertiLean.Runtime.Primitives}
    {init : ForwardScalars} {params targets : List (Param .impure)}
    {args : Array (Arg .impure)} {spines : List (FVarId × List Nat)}
    {trees : List CertiLean.Runtime.ArgumentTree} {start entry : CertiLean.Runtime.State}
    {forwarded : List CertiLean.Runtime.Value}
    (checked : (decide (params.map fun p => p.fvarId.name).Nodup && init.bounded) = true)
    (shape : ∀ p tree, (p, tree) ∈ params.zip trees →
      ∀ indices, (p.fvarId, indices) ∈ forwardedSpines targets args.toList spines →
        tree.Spine indices)
    (bound : bindParams (CertiLean.Runtime.model prim) params
      (CertiLean.Runtime.ArgumentTree.layoutAll start trees).2
      (Source.Model.enter (CertiLean.Runtime.ArgumentTree.layoutAll start trees).1) = some entry)
    (evaluated : Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame entry)
      args.toList = some forwarded) :
    ParametersSpines spines (CertiLean.Runtime.ArgumentTree.layoutAll start trees).1 targets forwarded :=
  forwardedSpines.of_parameters checked
    (CertiLean.Runtime.ArgumentTree.parametersSpines shape start) bound evaluated

/-- The wrapper accepts shape evidence on the input trees in caller order.
The static map from callee positions to locals allows permutations and repeated
arguments. The scalar prefix can also bind locals absent from the input list. -/
theorem ClosureWrapperRootsRefines.onTrees
    {init : ForwardScalars} {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
    {input member : Closing.Input} {args : Array (Arg .impure)} {code : Name → Value}
    {keep : Param .impure → Bool} {spines : List (FVarId × List Nat)}
    {closures : Bool}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : ClosureWrapperRootsRefines init program runtime ids globals input member
      args code keep spines closures applyClosure)
    (checked : (decide (input.declaration.params.toList.map fun p => p.fvarId.name).Nodup &&
      init.bounded) = true)
    (trees : List CertiLean.Runtime.ArgumentTree)
    (shape : ∀ p tree, (p, tree) ∈ input.declaration.params.toList.zip trees →
      ∀ indices, (p.fvarId, indices) ∈
        forwardedSpines member.declaration.params.toList args.toList spines → tree.Spine indices)
    (start : CertiLean.Runtime.State) :
    let prim := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
      [member.declaration]
    let (state, arguments) := CertiLean.Runtime.ArgumentTree.layoutAll start trees
    ∀ entryState result bodyState forwarded,
      ParametersTyped input.declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model prim) input.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
      Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame entryState)
        args.toList = some forwarded →
      Exec (CertiLean.Runtime.model prim) .empty entryState input.code (.returned result bodyState) →
      ClosureRootsRun program runtime ids code closures input.function
        (GeneratedValueType · input.declaration.type)
        (nonvoidEntries input.declaration.params.toList arguments)
        (keptArguments keep member.declaration.params.toList forwarded) state
        (Source.Model.leave state bodyState) result := by
  intro prim
  dsimp only
  intro entry result body forwarded typed bound evaluated ran
  exact refines _ _ entry result body forwarded typed bound evaluated
    (forwardedSpines.of_layout (prim := prim) (init := init) (args := args)
      (start := start) checked shape bound evaluated) ran

/-- The accumulator version checks the forwarded spines on the original
argument trees. Its reached heap also contains the caller's retained roots. -/
theorem AccumulatorWrapperRootsRefines.onTrees
    {init : ForwardScalars} {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
    {input member : Closing.Input} {args : Array (Arg .impure)} {code : Name → Value}
    {frame : List FVarId} {spines : List (FVarId × List Nat)}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : AccumulatorWrapperRootsRefines init program runtime ids globals frame input member
      args code spines applyClosure)
    (checked : (decide (input.declaration.params.toList.map fun p => p.fvarId.name).Nodup &&
      init.bounded) = true)
    (trees : List CertiLean.Runtime.ArgumentTree)
    (shape : ∀ p tree, (p, tree) ∈ input.declaration.params.toList.zip trees →
      ∀ indices, (p.fvarId, indices) ∈
        forwardedSpines member.declaration.params.toList args.toList spines → tree.Spine indices)
    (start : CertiLean.Runtime.State) :
    let prim := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
      [member.declaration]
    let (state, arguments) := CertiLean.Runtime.ArgumentTree.layoutAll start trees
    ∀ entryState result bodyState (forwarded : List CertiLean.Runtime.Value),
      ParametersTyped input.declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model prim) input.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
      Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame entryState)
        args.toList = some forwarded →
      Exec (CertiLean.Runtime.model prim) .empty entryState input.code (.returned result bodyState) →
      ClosureRootsRun program runtime ids code true input.function
        (GeneratedValueType · input.declaration.type)
        (nonvoidEntries input.declaration.params.toList arguments)
        (forwarded ++ frame.filterMap (init.frame entryState).read) state
        (Source.Model.leave state bodyState) result := by
  intro prim
  dsimp only
  intro entry result body forwarded typed bound evaluated ran
  exact refines _ _ entry result body forwarded typed bound evaluated
    (forwardedSpines.of_layout (prim := prim) (init := init) (args := args)
      (start := start) checked shape bound evaluated) ran

end CertiLean.EndToEnd
