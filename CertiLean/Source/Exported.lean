/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean.Compiler.LCNF.Basic

/-!
# Calls of exported Lean functions

Where the body of a function would close an import cycle, core declares `@[extern "s"] opaque f` for
the callers and defines `@[export s] def g` in a later module. The C text of a call of `f` is
`s(…)`, and `s` is the C function that Lean prints for `g`: the call is an ordinary call of `g`.

`redirect to` says so on impure LCNF. It makes every full call of a function `f` with
`to f = some target` the call that `target` describes, and changes nothing else. The linker applies
it to the declarations of a root (`CertiLean.Tactic.Decide.redirectExtern`), and
`Source.exec_redirect` and `Source.exportedCall_redirect` (`Simulation/Concrete/Layers/Forward.lean`)
prove which runs the result has.
-/

public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

/-- The call that a call of an extern becomes. -/
structure ResolvedCall where
  /-- The function that is called. -/
  function : Name
  /-- The arguments that the call leaves out, by position (`true`). It passes every argument beyond
  the list. -/
  dropped : List Bool := []

/-- `xs` without the elements that `dropped` marks. -/
def ResolvedCall.select : (dropped : List Bool) → (xs : List α) → List α
  | true :: dropped, _ :: xs => select dropped xs
  | false :: dropped, x :: xs => x :: select dropped xs
  | _, xs => xs

/-- The arguments of the resolved call: those among `xs`, the arguments of the call of the extern,
that it passes. -/
def ResolvedCall.arguments (target : ResolvedCall) (xs : List α) : List α :=
  select target.dropped xs

/-- `value` with a full call of `f`, `to f = some target`, as the call `target`. A partial
application is left as it is: its C names the boxed wrapper of `f`, not the C name of an extern. -/
def redirectValue (to : Name → Option ResolvedCall) : LetValue .impure → LetValue .impure
  | .fap f arguments h => match to f with
    | some target => .fap target.function (target.arguments arguments.toList).toArray h
    | none => .fap f arguments h
  | value => value

mutual
/-- `code` with every full call of a function `f`, `to f = some target`, as the call `target`. -/
def redirect (to : Name → Option ResolvedCall) : Code .impure → Code .impure
  | .let d k => .let { d with value := redirectValue to d.value } (redirect to k)
  | .fun d k h => .fun d k h
  | .jp d k => .jp (redirectFunDecl to d) (redirect to k)
  | .jmp x args => .jmp x args
  | .cases cs => .cases (redirectCases to cs)
  | .return x => .return x
  | .unreach ty => .unreach ty
  | .oset x i y k h => .oset x i y (redirect to k) h
  | .uset x i y k h => .uset x i y (redirect to k) h
  | .sset x i o y ty k h => .sset x i o y ty (redirect to k) h
  | .setTag x t k h => .setTag x t (redirect to k) h
  | .inc x n c p k h => .inc x n c p (redirect to k) h
  | .dec x n c p o k h => .dec x n c p o (redirect to k) h
  | .del x k h => .del x (redirect to k) h
  termination_by structural c => c

/-- `redirect` on a join point. -/
def redirectFunDecl (to : Name → Option ResolvedCall) : FunDecl .impure → FunDecl .impure
  | .mk x n ps ty b => .mk x n ps ty (redirect to b)
  termination_by structural d => d

/-- `redirect` on the alternatives of a `cases`. -/
def redirectCases (to : Name → Option ResolvedCall) : Cases .impure → Cases .impure
  | .mk tn rty d alts => .mk tn rty d (redirectAlts to alts)
  termination_by structural cs => cs

/-- `redirect` on an array of alternatives. -/
def redirectAlts (to : Name → Option ResolvedCall) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨alts⟩ => ⟨redirectAltList to alts⟩
  termination_by structural alts => alts

/-- `redirect` on a list of alternatives. -/
def redirectAltList (to : Name → Option ResolvedCall) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: alts => redirectAlt to a :: redirectAltList to alts
  termination_by structural alts => alts

/-- `redirect` on one alternative. -/
def redirectAlt (to : Name → Option ResolvedCall) : Alt .impure → Alt .impure
  | .alt n ps k h => .alt n ps k h
  | .ctorAlt info k h => .ctorAlt info (redirect to k) h
  | .default k => .default (redirect to k)
  termination_by structural a => a
end

end CertiLean.Source
