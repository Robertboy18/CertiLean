/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Claim
import LeanCodegen.Tactic.Header.Row

/-!
# Level 3 for the header functions

`totalCorrect_of_computes` is level (3) at Clight (`Source.Claim.TotalCorrect` over
`Source.Claim.clightSystem`) for a function with a call-free body whose call on `args a`
`Computes` `out (f a)` for every `a`: every execution from a call on `args a` with a call
continuation, from every memory, ends, and it ends with `out (f a)`. It is
`Source.Claim.totalCorrect_of_callFree` applied to the existential form that `Computes` gives.
`totalCorrect_of_computes_values` is the same for inputs and results that relations represent
(for example the `Float` arguments and results of the `double` functions,
`Tactic.Header.LeanFloat`), from `Source.Claim.totalCorrect_of_callFree_values`.

`Row.totalCorrect` applies `totalCorrect_of_computes` to the theorem of a header row
(`Tactic.Header.Row`): it returns the level-(3) statement of the row, with the arguments of the
theorem as the input and the returned `Concrete.Value` as the outcome, and its proof. The proof
that the body is call-free is `rfl`; the kernel checks it when the proof is added to the
environment.
-/

namespace LeanCodegen.Tactic.Header

open Lean Meta
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Source.Claim
open LeanCodegen.Runtime.Header.Inline

/-- **Level 3 for a header function, for inputs and results represented by relations.** When the
body of `function` has no call and no builtin (`Clight.Statement.callFree`) and, for every input `a`
and every argument list `vs` that `InRep` relates to `a`, the call of `function` on `vs` `Computes`
a value that `OutRep` relates to `f a`, every execution of `clightSystem program runtime function`
from a call on such a list with a call continuation, from every memory, ends, and every outcome at
which it ends represents `f a`. -/
theorem totalCorrect_of_computes_values {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {InRep : A → List Concrete.Value → Prop} (covers : ∀ a, ∃ vs, InRep a vs)
    {OutRep : B → Concrete.Value → Prop}
    (distinguishes : ∀ b b' v, OutRep b v → OutRep b' v → b = b') {f : A → B}
    (hbody : function.body.callFree = true)
    (h : ∀ a vs, InRep a vs → ∃ v, OutRep (f a) v ∧ Computes program runtime function vs v) :
    TotalCorrect (clightSystem program runtime function)
      ((clightValueInputs program runtime InRep covers).atCalls fun _ _ h => h)
      (clightValueOutputs program runtime OutRep distinguishes) f :=
  totalCorrect_of_callFree_values (fun _ _ h => h) hbody fun a x hx =>
    let ⟨v, hv, computes⟩ := h a x.arguments hx
    let ⟨finalMemory, _, run⟩ := computes x.memory
    let ⟨traces, steps⟩ := run x.continuation
    ⟨v, ⟨traces, finalMemory, steps⟩, hv⟩

/-- **Level 3 for a header function.** When the body of `function` has no call and no builtin
(`Clight.Statement.callFree`) and the call of `function` on `args a` `Computes` `out (f a)` for
every `a`, every execution of `clightSystem program runtime function` from a call on `args a` with
a call continuation, from every memory, ends, and every outcome at which it ends is `out (f a)`. -/
theorem totalCorrect_of_computes {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {args : A → List Concrete.Value} {out : B → Concrete.Value}
    (inj : ∀ b b', out b = out b' → b = b') {f : A → B}
    (hbody : function.body.callFree = true)
    (h : ∀ a, Computes program runtime function (args a) (out (f a))) :
    TotalCorrect (clightSystem program runtime function) (clightCallInputs program runtime args)
      (clightOutputs program runtime out inj) f :=
  totalCorrect_of_callFree (fun _ _ h => h) hbody
    (returnsCorrectly_of_clight inj fun a initialMemory continuation =>
      let ⟨finalMemory, _, run⟩ := h a initialMemory
      let ⟨traces, steps⟩ := run continuation
      ⟨traces, finalMemory, steps⟩)

/-- `Concrete.Value.long` is injective: `UInt64` results as Clight `long` values. -/
theorem longValue_injective : ∀ b b' : UInt64, Concrete.Value.long b = .long b' → b = b' :=
  fun _ _ h => by injection h

/-- The components of the right-nested tuple `a` of `n` values: `a` itself when `n ≤ 1`, and
otherwise `a.1` followed by the components of `a.2`. -/
def tupleComponents (a : Expr) : Nat → MetaM (Array Expr)
  | 0 | 1 => return #[a]
  | n + 2 => do
    let rest ← tupleComponents (← mkAppM ``Prod.snd #[a]) (n + 1)
    return #[← mkAppM ``Prod.fst #[a]] ++ rest

/-- The level-(3) statement of the header row `row` and its proof by `totalCorrect_of_computes`.
For the theorem `row.computes : ∀ context values, Computes program runtime function arguments v`,
where `values` are the explicit binders that are not proofs, do not occur in `program`, `runtime`
and `function`, and follow the others, the statement is
`∀ context, TotalCorrect (clightSystem program runtime function)
(clightCallInputs program runtime fun a => arguments) (clightOutputs program runtime id _)
fun a => v`, where `a` is the tuple of the values (right-nested pairs, the value itself when there
is one). The input is the tuple of the arguments and the outcome is the returned value. The proof
that the body is call-free is `Eq.refl true`. -/
def Row.totalCorrect (row : Row) : MetaM (Expr × Expr) := do
  let info ← getConstInfo row.computes
  let computes := mkConst row.computes (info.levelParams.map mkLevelParam)
  forallTelescope info.type fun xs body => do
    unless body.isAppOfArity ``Computes 5 do
      throwError "the statement of {row.computes} is not a `Computes` statement"
    let #[program, runtime, function, arguments, v] := body.getAppArgs
      | throwError "the statement of {row.computes} is not a `Computes` statement"
    let mut context := #[]
    let mut values := #[]
    for x in xs do
      let decl ← x.fvarId!.getDecl
      if decl.binderInfo.isExplicit && !(← isProp decl.type) &&
          ![program, runtime, function].any (·.containsFVar x.fvarId!) then
        values := values.push x
      else
        unless values.isEmpty do
          throwError "in {row.computes}, the binder {x} follows an argument value"
        context := context.push x
    if values.isEmpty then
      throwError "{row.computes} has no argument value"
    let types ← values.mapM inferType
    let tuple ← types.pop.foldrM (fun t rest => mkAppM ``Prod #[t, rest]) types.back!
    let valueType := mkConst ``Concrete.Value
    let out ← withLocalDeclD `b valueType fun b => mkLambdaFVars #[b] b
    let inj ← withLocalDeclD `b valueType fun b => withLocalDeclD `b' valueType fun b' => do
      withLocalDeclD `h (← mkEq b b') fun h => mkLambdaFVars #[b, b', h] h
    let hbody ← mkEqRefl (toExpr true)
    withLocalDeclD `a tuple fun a => do
      let parts ← tupleComponents a values.size
      let args ← mkLambdaFVars #[a] (arguments.replaceFVars values parts)
      let f ← mkLambdaFVars #[a] (v.replaceFVars values parts)
      let h ← mkLambdaFVars #[a] (mkAppN computes (context ++ parts))
      let proof ← mkAppOptM ``totalCorrect_of_computes
        #[tuple, valueType, program, runtime, function, args, out, inj, f, hbody, h]
      let proof ← instantiateMVars proof
      let type ← instantiateMVars (← inferType proof)
      return (← mkForallFVars context type, ← mkLambdaFVars context proof)

end LeanCodegen.Tactic.Header
