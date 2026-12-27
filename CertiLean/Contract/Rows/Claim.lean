/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Rows.Row
public import CertiLean.Source.Claim

/-!
# Total correctness for the header functions

`totalCorrect_of_computes` is Lean source → C correctness (`Source.Claim.TotalCorrect` over
`Source.Claim.clightSystem`) for a function with a call-free body whose call on `args a`
`Computes` `out (f a)` for every `a`: every execution from a call on `args a` with a call
continuation, from every memory, ends, and it ends with `out (f a)`. It is
`Source.Claim.totalCorrect_of_callFree` applied to the existential form that `Computes` gives.
`totalCorrect_of_computes_values` is the same for inputs and results that relations represent
(for example the `Float` arguments and results of the `double` functions,
`Tactic.Header.LeanFloat`), from `Source.Claim.totalCorrect_of_callFree_values`.

`Row.totalCorrect` applies `totalCorrect_of_computes` to the theorem of a header row
(`Tactic.Header.Row`): it returns the total correctness statement of the row, with the arguments of the
theorem as the input and the returned `Concrete.Value` as the outcome, and its proof. The proof
that the body is call-free is `rfl`; the kernel checks it when the proof is added to the
environment.

A total correctness header row (`TotalRow`) is for a function whose arguments and result a `Computes` row
cannot encode by one value each, such as the `double` results of `lean_float_add`, which represent
the `Float` that `Float.ofBits` reads from them (several bit patterns for the NaN,
`Tactic.Header.LeanFloat`): the attribute `@[header_total f "symbol"]` on a theorem
`TotalCorrect (clightSystem program runtime function) inputs outputs g` registers it as the
total correctness theorem of the extern function `f` and its C function `symbol`, after checking that `g`
is definitionally `f` applied to the components of its argument (`totalRowStatement`), that `symbol`
is the `@[extern]` name of `f`, and that the theorem is not vacuous (`checkNotVacuous` at
`TotalCorrect`: its hypotheses hold at distinct identifiers). `headerTotalTheorem?` looks one up.
-/

@[expose] public section

namespace CertiLean.Tactic.Header

open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim
open CertiLean.Runtime.Header.Inline

/-- **Total correctness for a header function, for inputs and results represented by relations.** When the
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

/-- **Total correctness for a header function.** When the body of `function` has no call and no builtin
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

/-- The total correctness statement of the header row `row` and its proof by `totalCorrect_of_computes`.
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

/-- A total correctness header row: the extern Lean function `function`, its `lean.h` C function `symbol`,
and the theorem `total`, `Source.Claim.TotalCorrect` of the Clight body of `symbol` at `function`
for arguments and results that relations represent. -/
structure TotalRow where
  function : Name
  symbol : String
  total : Name

/-- The statement of the total correctness row `decl` of type `type` at the function `f`: `type` with the
function `g` of its `TotalCorrect` conclusion replaced by `fun a => f a₁ … aₙ`, where `a₁ … aₙ` are
the components of the tuple `a` (`tupleComponents`), one per explicit argument of `f`. Fails unless
`g` is definitionally that function, so the statement and `type` are definitionally equal. -/
def totalRowStatement (f decl : Name) (type : Expr) : MetaM Expr :=
  forallTelescope type fun xs body => do
    unless body.isAppOf ``TotalCorrect do
      throwError "the conclusion of {decl} is not a `TotalCorrect` statement"
    let g := body.appArg!
    let .forallE _ input _ _ ← whnf (← inferType g)
      | throwError "the function of the conclusion of {decl} is not a function"
    let arity ← forallTelescopeReducing (← getConstInfo f).type fun ys _ =>
      ys.foldlM (init := 0) fun n y => do
        return if (← y.fvarId!.getBinderInfo).isExplicit then n + 1 else n
    let canonical ← withLocalDeclD `a input fun a => do
      mkLambdaFVars #[a] (← mkAppM f (← tupleComponents a arity))
    unless ← isDefEq g canonical do
      throwError "the function of the conclusion of {decl} is not {f} applied to the components \
        of its argument"
    mkForallFVars xs (mkApp body.appFn! canonical)

/-- The total correctness header rows registered by `@[header_total]`, in the order of registration. -/
initialize totalRowExtension : SimplePersistentEnvExtension TotalRow (Array TotalRow) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun rows => rows.foldl (· ++ ·) #[] }

/-- `@[header_total f "symbol"]` on a theorem `TotalCorrect (clightSystem program runtime function)
inputs outputs g` registers it as the total correctness theorem of the extern function `f` and its C
function `symbol`; it rejects a `symbol` that is not the `@[extern]` name of `f`, a `g` that is not
`f` (`totalRowStatement`), and a vacuous theorem (`checkNotVacuous`). -/
syntax (name := headerTotal) "header_total " ident str : attr

initialize registerBuiltinAttribute {
  name := `headerTotal
  descr := "register a theorem as the total correctness theorem of an extern function and its C function"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "`header_total` must be global"
    let `(attr| header_total $f:ident $symbol:str) := stx
      | Elab.throwUnsupportedSyntax
    let function ← Elab.realizeGlobalConstNoOverloadWithInfo f
    let some info := (← getEnv).findConstVal? decl
      | throwError "{decl} is not a declaration"
    let symbol := symbol.getString
    unless getExternNameFor (← getEnv) `c function == some symbol do
      throwError "{function} is not implemented by the C function {symbol}"
    (do
      discard <| totalRowStatement function decl info.type
      checkNotVacuous decl info.type ``TotalCorrect).run'
    modifyEnv fun env => totalRowExtension.addEntry env { function, symbol, total := decl } }

/-- The theorem registered by `@[header_total f "symbol"]` for the extern function `f` and its C
function `symbol`, or `none`. -/
def headerTotalTheorem? [Monad m] [MonadEnv m] (f : Name) (symbol : String) : m (Option Name) := do
  return (totalRowExtension.getState (← getEnv)).find?
    (fun row => row.function == f && row.symbol == symbol) |>.map (·.total)

end CertiLean.Tactic.Header
