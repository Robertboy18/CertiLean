/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Closing.NestedRuns

/-! # Argument arrays and direct closure calls

The argument-array wrapper of a large boxed declaration has a single
`lean_object **` parameter. A direct application always passes a list of
`lean_object *` values. Even at arity one their Clight types differ.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.ArrayEntry

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- Test the lowered parameter types as well as the arity of the
original declaration. This test does not inspect the name. -/
def check (arity : Nat) (function : Clight.Function) : Bool :=
  decide (RuntimeHeaderClight.closureMaxArgs < arity) &&
    match function.parameters.map Prod.snd with
    | [.pointer (.pointer _ _) _] => true
    | _ => false

/-- No arity, including one, gives the direct calling convention. -/
theorem notDirect {arity : Nat} {function : Clight.Function}
    (array : check arity function = true) (n : Nat) :
    ClightSemantics.functionType function ≠ ClosureApplicationRuntimeLayer.calleeFunctionType n := by
  intro equal
  have types := (Clight.CType.function.inj equal).1
  have signature := (Bool.and_eq_true_iff.mp array).2
  rw [types] at signature
  cases n with
  | zero => exact Bool.false_ne_true signature
  | succ n => cases n <;> exact Bool.false_ne_true signature

/-- A direct closure call cannot execute this wrapper at its actual
code pointer. This holds even for a closure with a malformed arity. -/
theorem noDirectRun {arity : Nat} {function : Clight.Function}
    (array : check arity function = true)
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {good warm name args state finalState result}
    (found : (clightModel program runtime).findFunction (code name) = some (.internal function))
    (entry : BlockAllocation) (memory : Memory.State) :
    ¬ CalleeRunWithin program runtime projectionIds code good warm name args state finalState result := by
  intro run
  obtain ⟨called, lookup, ty, _⟩ := run runtime (fun _ => False) memory (.bvar 0)
    (ClightSemantics.emptyLocalEnvironment _) entry
  cases Option.some.inj (lookup.symm.trans found)
  exact notDirect array _ ty

end CertiLean.EndToEnd.Closing.ArrayEntry
