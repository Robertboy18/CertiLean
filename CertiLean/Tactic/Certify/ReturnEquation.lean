/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Total
import CertiLean.Tactic.Certify.Heartbeats

/-!
# The return equations of the call route

In a branch of a body whose truth value the arguments do not compute, the call route
(`Tactic.Certify.Calls`) proves that the Lean term of the returned Clight value is the Lean
function applied to the arguments, `lean = f parts`, by rewriting the body of `f` with the truth
values of the conditions of the splits around the branch (`returnEquation`). The body is rewritten
under the truth values of each split at most once, for all the branches below it (`Rewritten`):
the body of a split is computed when a return equation below it asks for it, from the nearest body
computed above it with the truth values of the splits between in one `Rewritten.assume`, and kept
for the others (`RewrittenCell`); a return equation (`Rewritten.equation`) rewrites only that body
and the returned term, and joins the shared proof by `Eq.trans`. So a body of `n` nested splits is
rewritten at most `n` times, not once in each of its `n + 1` branches with all the truth values of
the splits around it. A branch whose truth values bind the arguments to closed terms asks for no
body when the kernel checks its equation at those terms (`closedEquation?`). So in the chain of
splits `x = v` on the literals of a `match` (`Std.Http.isKnownStatusCode`, a `match` on 63
`UInt16` literals), only the last return asks for a body: the whole `match` rewritten once under
the truth values `x ≠ v` of the splits; `matchStep` tries only the equations whose patterns can
match (`patternsExclude`).
-/

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta

/-- `x`, with its heartbeats counted from its own start (`withFreshHeartbeats`), and `handler` on
every exception of `x`, also those of the runtime (out of `maxHeartbeats`, at the maximal recursion
depth), in the state from before `x`, which a value that `keep` refuses restores too
(`attemptOr`). Whether `x` fits in `maxHeartbeats` then depends on `x` alone, not on
the steps of the command before it. The attempts of the decision whose failure leads to another
statement or proof (the `total` routes, the equation of a returned value in a branch) run under it:
`certilean` elaborates them under `maxHeartbeats` and `lake exe certify` without a limit
(`CertiLeanCertify.Context.run`), so an attempt that fits in `maxHeartbeats` on its own count
gives both the same constants (V, `checkCertificate`). One that does not still fails in the
elaboration only, and certify then rejects the function in V. In a publication retry of certify
(`certified.sharedHeartbeats`) `x` has only what is left of the retry's limit. -/
def _root_.CertiLean.Tactic.Certify.tryFresh {σ : Type} {m : Type → Type} {α : Type} [Monad m]
    [MonadControlT CoreM m] [MonadBacktrack σ m] [MonadEnv m] (x : m α) (handler : Exception → m α)
    (keep : α → Bool := fun _ => true) : m α :=
  attemptOr (withFreshHeartbeats x) handler (keep := keep)

/-- The notation of the arithmetic, bitwise and shift functions of `UInt8`, `UInt16`, `UInt32`,
`UInt64` and `USize` (`HXor.hXor` for `UInt32.xor`), with their numbers of arguments. -/
def notationOf? : Name → Option (Name × Nat)
  | .str (.str .anonymous type) operation =>
    if ["UInt8", "UInt16", "UInt32", "UInt64", "USize"].contains type then
      match operation with
      | "add" => some (``HAdd.hAdd, 2)
      | "sub" => some (``HSub.hSub, 2)
      | "mul" => some (``HMul.hMul, 2)
      | "div" => some (``HDiv.hDiv, 2)
      | "mod" => some (``HMod.hMod, 2)
      | "land" => some (``HAnd.hAnd, 2)
      | "lor" => some (``HOr.hOr, 2)
      | "xor" => some (``HXor.hXor, 2)
      | "shiftLeft" => some (``HShiftLeft.hShiftLeft, 2)
      | "shiftRight" => some (``HShiftRight.hShiftRight, 2)
      | "complement" => some (``Complement.complement, 1)
      | "neg" => some (``Neg.neg, 1)
      | _ => none
    else none
  | _ => none

/-- `e` with each application of a function of `notationOf?` to all its arguments written in the
notation (`x ^^^ y` for `UInt32.xor x y`) when the two are definitionally equal (`isDefEq`), so
that the lemmas of `returnLemmas`, which are stated in the notation, rewrite it. -/
def notationForm (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let .const function _ := e.getAppFn | return .continue
    let some (symbol, arity) := notationOf? function | return .continue
    unless e.getAppNumArgs == arity do return .continue
    let written ← mkAppM symbol e.getAppArgs
    if ← isDefEq written e then return .done written else return .continue)

/-- The equations by which `returnEquation` rewrites: `readbackLemmas`, `decide True = true`,
`decide False = false` and the `Bool` conditionals with a literal branch (`Bool.ite_true_left`,
`Bool.ite_false_left`, `Bool.ite_true_right`, `Bool.ite_false_right`) and `&&` and `||` with a
literal (`Bool.and_true`, `Bool.true_and`, `Bool.and_false`, `Bool.false_and`, `Bool.or_true`,
`Bool.true_or`, `Bool.or_false`, `Bool.false_or`). -/
def returnLemmas : MetaM SimpTheorems := do
  let names := [``decide_true, ``decide_false, ``Bool.ite_true_left, ``Bool.ite_false_left,
    ``Bool.ite_true_right, ``Bool.ite_false_right, ``Bool.and_true, ``Bool.true_and,
    ``Bool.and_false, ``Bool.false_and, ``Bool.or_true, ``Bool.true_or, ``Bool.or_false,
    ``Bool.false_or]
  names.foldlM (init := ← readbackLemmas) fun theorems name => theorems.addConst name

/-- The equations that decide a condition after `simp` rewrites it by its truth value in a branch
(`returnEquation`): `a = a`, `false = true`, `true = false`, `if` and `bif` on a literal, `!` of a
literal, `decide p = b`, `¬ b = true`, `==` and `!=` with `= true` or
`= false`, `a == b` as `decide (a = b)` (`Bool.beq_eq_decide_eq`, for a lawful `BEq` with a
decidable equality, so that the truth values of `a = b` decide it), `!b = true` as `b = false`
(`Bool.not_eq_true'`: Lean 4.37's `String` decoder returns the discriminant
`decide (b &&& 192 = 128)` of `if !b.isUTF8ContinuationByte then false else ..` in its `false`
branch), `≠`, `¬` of `True` and `False`, `&&` and `||` with `= true`, `∧` and `∨` with
`True` or `False`, implications from `False` and to `True` (the overlap premises of the equations
of a `match`), `≥` and `>` as `≤` and `<`, and the order and the equality of `Char`s as those of
their code points (`Char.le_def`, `Char.lt_def`, `Char.ext_iff`), which the simproc `Char.reduceVal`
computes for a literal. -/
def conditionLemmas : List Name :=
  [``eq_self_iff_true, ``Bool.false_eq_true, ``Bool.true_eq_false, ``ite_true, ``ite_false,
    ``dite_true, ``dite_false, ``Bool.cond_true, ``Bool.cond_false, ``Bool.not_true,
    ``Bool.not_false, ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``Bool.not_eq_true,
    ``Bool.not_eq_true',
    ``beq_iff_eq, ``bne_iff_ne, ``beq_eq_false_iff_ne, ``bne_eq_false_iff_eq, ``ne_eq,
    ``Bool.beq_eq_decide_eq,
    ``not_false_eq_true, ``not_true_eq_false, ``Bool.and_eq_true, ``Bool.or_eq_true, ``and_true,
    ``true_and, ``and_false, ``false_and, ``or_true, ``true_or, ``or_false, ``false_or,
    ``false_implies, ``implies_true, ``ge_iff_le, ``gt_iff_lt, ``Char.le_def, ``Char.lt_def,
    ``Char.ext_iff]

/-- The equation `x = Char.ofNat n` of a hypothesis `h : x.val = n` of a `Char` variable `x` and a
numeral `n` that is a code point (`Nat.isValidChar`), by `Char.ext` (the kernel computes the code
point of `Char.ofNat n`), so that `simp` rewrites `x` to the literal, also in the discriminant of
a `match` on `Char` literals. `none` for any other hypothesis. -/
def charLiteralEquation? (h : Expr) : MetaM (Option Expr) := do
  let some (type, left, right) := (← inferType h).eq? | return none
  unless type.isConstOf ``UInt32 && left.isAppOfArity ``Char.val 1 && left.appArg!.isFVar do
    return none
  let some n := (← getNatValue? right) | return none
  unless n < 0xd800 || (0xdfff < n && n < 0x110000) do return none
  let x := left.appArg!
  let literal := mkApp (mkConst ``Char.ofNat) (mkRawNatLit n)
  let hint ← mkExpectedTypeHint h (← mkEq left (mkApp (mkConst ``Char.val) literal))
  unless (Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType h) (← inferType hint)).toOption ==
      some true do return none
  return some (mkApp3 (mkConst ``Char.ext) x literal hint)
where
  /-- The value of a `UInt32` numeral `OfNat.ofNat n`. -/
  getNatValue? (e : Expr) : MetaM (Option Nat) := do
    unless e.isAppOfArity ``OfNat.ofNat 3 do return none
    return (e.getArg! 1).rawNatLit?

/-- The equations of the matcher `matcher` (`Match.getEquationsFor`), or, when Lean does not
retrieve them, those that the home module of `matcher` generated, under its private prefix
(`_private.M.0.matcher.eq_i`). Lean names the equations it generates with the private prefix of the
main module (`Lean.Meta.Match.getEquationsForImpl`); in an environment whose main module is the
home module of `matcher` that is the name of the imported equations, so Lean does not generate
them and does not find them (certify proves the functions of a module in an environment that
imports it under its name, `certifyingEnvironment`: `Std.Http.Internal.Char.quotedPairChar`,
whose module simplifies by the equations of its `match`). Empty when there are neither. -/
def matchEquations (matcher : Name) : MetaM (Array Name) := do
  try return (← Match.getEquationsFor matcher).eqnNames
  catch _ =>
    let env ← getEnv
    let some module := env.getModuleIdxFor? matcher | return #[]
    let base := mkPrivateNameCore env.header.moduleNames[module.toNat]! matcher
    let mut names := #[]
    while env.contains (base ++ .mkSimple s!"eq_{names.size + 1}") do
      names := names.push (base ++ .mkSimple s!"eq_{names.size + 1}")
    return names

/-- Whether the equation `equation` of the matcher of `e` (with the information `info`) cannot
rewrite `e` because of its patterns, read from the type of `equation` without instantiating it: a
discriminant of `e` whose weak head normal form is headed by a local variable without a value
against a closed pattern (a literal, or a constructor without variables), which `isDefEq` does not
unify with it. A `match` on `n` literals and a variable is rewritten by its last equation only, so
`matchStep` does not instantiate the other `n` equations, each with its `n + 1` alternatives, at
each rewriting (`Std.Http.isKnownStatusCode`, 63 `UInt16` literals: `Rewritten.assume` rewrites the
`match` once at each of its 63 splits). -/
def patternsExclude (info : MatcherInfo) (e : Expr) (equation : Name) : MetaM Bool := do
  let some (_, lhs, _) := (← getConstInfo equation).type.getForallBody.eq? | return false
  unless lhs.getAppNumArgs == e.getAppNumArgs do return false
  let first := info.getFirstDiscrPos
  for i in [first:first + info.numDiscrs] do
    let pattern := lhs.getArg! i
    if pattern.hasLooseBVars then continue
    let .fvar x := (← whnfR (e.getArg! i)).getAppFn | continue
    if (← x.getDecl).value?.isNone then return true
  return false

/-- `Simp.simpMatch` with the equations of `matchEquations`: a `match` on a constructor or a literal
is reduced, its discriminants are rewritten, and otherwise it is rewritten by the first of its
equations that applies, of those whose patterns do not exclude it (`patternsExclude`). -/
def matchStep : Simp.Simproc := fun e => do
  unless (← Simp.getConfig).iota do return .continue
  if let some e ← Simp.withSimpMetaConfig <| reduceRecMatcher? e then return .visit { expr := e }
  let .const matcher _ := e.getAppFn | return .continue
  let some info ← getMatcherInfo? matcher | return .continue
  if let some r ← Simp.simpMatchDiscrs? info e then return .visit r
  for equation in ← matchEquations matcher do
    if ← patternsExclude info e equation then continue
    let rfl ← isRflTheorem equation
    let backwardRfl ← isBackwardRflTheorem equation
    let candidate : SimpTheorem :=
      { origin := .decl equation, proof := mkConst equation, rfl, backwardRfl }
    if let some r ← withReducible <| Simp.tryTheorem? e candidate then return .visit r
  return .continue

/-- The `simp` methods of `returnEquation`: those of `simp` (`Simp.mkDefaultMethodsCore`) with
`matchStep` in place of `Simp.simpMatch`. -/
def returnMethods (simprocs : Simp.SimprocsArray) : Simp.Methods :=
  { Simp.mkDefaultMethodsCore simprocs with
    pre := Simp.rewritePre >> matchStep >> Simp.userPreSimprocs simprocs >> Simp.simpUsingDecide }

/-- Whether `returnEquation` unfolds `name` in a body of the module `module`: a definition of that
module (`unfoldsInReadback`), or an `@[inline]` definition of another module outside `Init.Prelude`
and `Init.Core` that is neither a matcher, an instance, a projection nor recursive, which the
compiler inlined into the body (`Char.isDigit` in `Std.Http.Internal.Char.isHexDigit`). The
connectives of `Init.Prelude` and `Init.Core` (`ite`, `or`, `bne`) stay folded: the conditions of
the call route are stated with them. -/
def unfoldsInReturn (env : Environment) (module : Option ModuleIdx) (name : Name) : Bool :=
  unfoldsInReadback env module name ||
    Lean.Compiler.hasInlineAttribute env name &&
      (env.getModuleIdxFor? name).any (fun i =>
        let home := env.header.moduleNames[i.toNat]!
        home != `Init.Prelude && home != `Init.Core) &&
      unfoldsInReadback env (env.getModuleIdxFor? name) name

/-- The body of `application`, `f parts` (or a projection of it, `(f parts).val`), with the
definitions that `returnEquation` unfolds (`unfoldsInReturn`) unfolded by `deltaExpand`, and a proof
of `application = body` when the kernel does not check it by `δ`. For a recursive `f` (structural
or well-founded recursion, `isRecursiveDefinition`), whose unfolded value the kernel does not
reduce to its body, the body is the right side of its unfold equation `f.eq_def` (`getUnfoldEqnFor?`)
at `parts`, in which the recursive calls of `f` stay folded, and the proof is that equation;
otherwise the proof is `none`. -/
def bodyOf (application : Expr) : MetaM (Expr × Option Expr) := do
  let .const f us := application.getAppFn | throwError "{application} is not an application"
  let env ← getEnv
  let g := match env.isProjectionFn f, application.appArg!.getAppFn with
    | true, .const g _ => g
    | _, _ => f
  let unfolds := unfoldsInReturn env (env.getModuleIdxFor? g)
  if ← isRecursiveDefinition f then
    if let some name ← getUnfoldEqnFor? f (nonRec := true) then
      let proof := mkAppN (mkConst name us) application.getAppArgs
      if let some (_, left, right) := (← instantiateForall (← inferType (mkConst name us))
          application.getAppArgs).eq? then
        if left == application then
          return (← deltaExpand right fun n => n != f && unfolds n, some proof)
  return (← deltaExpand application unfolds, none)

/-- The equations by which `returnEquation` closes an equation of `USize` terms that is left after
`simp`, as natural numbers (`USize.toNat_inj`, `USize.toNat_and`, `USize.toNat_or`,
`USize.toNat_xor`), where the simproc `USize.reduceToNat` computes a literal below `2 ^ 32`: no
simproc computes the operations of `USize`, whose width `System.Platform.numBits` is opaque
(`200 ||| 1 = 201`). -/
def usizeLemmas : MetaM SimpTheorems := do
  [``USize.toNat_and, ``USize.toNat_or, ``USize.toNat_xor].foldlM
    (init := ← ({} : SimpTheorems).addConst ``USize.toNat_inj (inv := true))
    fun theorems name => theorems.addConst name

/-- The configuration of `simp` in the return equations: `zeta`, `beta` and `iota`, no `decide`. -/
def returnConfig : Meta.Simp.Config := { zeta := true, beta := true, iota := true, decide := false }

/-- `e` rewritten by `simp` with `theorems`, the default simprocs and `returnMethods`. -/
def returnSimp (theorems : SimpTheorems) (e : Expr) : MetaM Simp.Result := do
  let context ← Meta.Simp.mkContext returnConfig (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← Simp.main e context (methods := returnMethods #[← Meta.Simp.getSimprocs])
  let expr ← instantiateMVars result.expr
  let proof? ← result.proof?.mapM instantiateMVars
  return { result with expr, proof? }

/-- The value of a numeral: a raw literal, `OfNat.ofNat _ n _` and `ofNat n` (`UInt32.ofNat`,
`BitVec.ofNat`, ...) of a raw literal `n`. -/
def numeralOf? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit? else
    match e.getAppFn with
    | .const (.str _ "ofNat") _ | .const (.str _ "ofNatLT") _ =>
      e.getAppArgs.findSome? (·.rawNatLit?)
    | _ => none

/-- A bound on the natural number `n t` of a term `t` of type `Nat` (`n t` is `t`), `UInt8`,
`UInt16`, `UInt32` or `UInt64` (`n t` is `t.toNat`, whose order is the order of these types by
definition, `UInt32.le_iff_toNat_le`): `natTerm` is `n t`, and `proof` proves `value ≤ n t` when
`lower` and `n t ≤ value` otherwise. -/
structure Bound where
  natTerm : Expr
  lower : Bool
  value : Nat
  proof : Expr

/-- The natural number `n e` of a term `e` of type `type` (`Bound`) and the width of `type` in bits
(`none` for `Nat`); `none` for any other type. -/
def natOf? (type e : Expr) : Option (Expr × Option Nat) :=
  match type.consumeMData with
  | .const ``Nat _ => some (e, none)
  | .const ``UInt8 _ => some (mkApp (mkConst ``UInt8.toNat) e, some 8)
  | .const ``UInt16 _ => some (mkApp (mkConst ``UInt16.toNat) e, some 16)
  | .const ``UInt32 _ => some (mkApp (mkConst ``UInt32.toNat) e, some 32)
  | .const ``UInt64 _ => some (mkApp (mkConst ``UInt64.toNat) e, some 64)
  | _ => none

/-- The bound (`Bound`) of a truth value `h` that compares a term `t` with a numeral `k` below
`2 ^ bits` (`numeralOf?`): `k ≤ t`, `t ≤ k`, `k < t`, `t < k` and their negations (by
`Nat.lt_of_not_le` and `Nat.le_of_not_lt`), with `k < n t` as `k + 1 ≤ n t` (by definition) and
`n t < k` as `n t ≤ k - 1` (`Nat.le_of_lt_succ`), and both bounds of `t = k` and `k = t`
(`Nat.le_of_eq`). None for any other truth value. -/
def boundsOf (h : Expr) : MetaM (List Bound) := do
  let prop := (← instantiateMVars (← inferType h)).consumeMData
  let nat := mkConst ``Nat
  let le (x y : Expr) : Expr := mkApp4 (mkConst ``LE.le [0]) nat (mkConst ``instLENat) x y
  let lt (x y : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) nat (mkConst ``instLTNat) x y
  -- `p` at the type `type`, which is its type by definitional unfolding (`mkExpectedTypeHint`).
  let hint (p type : Expr) : Expr := mkApp2 (mkConst ``id [0]) type p
  let (negated, body) := match prop.not? with
    | some p => (true, p.consumeMData)
    | none => (false, prop)
  let some (relation, type, a, b) := (match body.getAppFn, body.getAppNumArgs with
      | .const ``LE.le _, 4 => some (``LE.le, body.getArg! 0, body.getArg! 2, body.getArg! 3)
      | .const ``LT.lt _, 4 => some (``LT.lt, body.getArg! 0, body.getArg! 2, body.getArg! 3)
      | .const ``Eq _, 3 =>
        if negated then none else some (``Eq, body.getArg! 0, body.getArg! 1, body.getArg! 2)
      | _, _ => none : Option (Name × Expr × Expr × Expr)) | return []
  let some (x, bits?) := natOf? type a | return []
  let some (y, _) := natOf? type b | return []
  let numeral (e : Expr) : Option Nat := (numeralOf? e).filter fun k => bits?.all (k < 2 ^ ·)
  -- The bound of `x ≤ y` (`strict`: `x < y`) with its proof `p`, at the side that is no numeral.
  let ofFact (strict : Bool) (x y : Expr) (u v : Expr) (p : Expr) : List Bound :=
    match numeral u, numeral v with
    | some k, none =>
      let k := if strict then k + 1 else k
      [{ natTerm := y, lower := true, value := k, proof := hint p (le (mkNatLit k) y) }]
    | none, some k =>
      if !strict then
        [{ natTerm := x, lower := false, value := k, proof := hint p (le x (mkNatLit k)) }]
      else if k == 0 then [] else
        let below := mkNatLit (k - 1)
        let fact := hint p (lt x (mkApp (mkConst ``Nat.succ) below))
        [{ natTerm := x, lower := false, value := k - 1,
           proof := mkApp3 (mkConst ``Nat.le_of_lt_succ) x below fact }]
    | _, _ => []
  match relation, negated with
  | ``LE.le, false => return ofFact false x y a b h
  | ``LT.lt, false => return ofFact true x y a b h
  | ``LE.le, true =>
    let p := mkApp3 (mkConst ``Nat.lt_of_not_le) x y (hint h (mkNot (le x y)))
    return ofFact true y x b a p
  | ``LT.lt, true =>
    let p := mkApp3 (mkConst ``Nat.le_of_not_lt) x y (hint h (mkNot (lt x y)))
    return ofFact false y x b a p
  | _, _ =>
    let equation ← if bits?.isSome then mkCongrArg x.appFn! h else pure h
    let symm ← mkEqSymm equation
    return ofFact false x y a b (mkApp3 (mkConst ``Nat.le_of_eq) x y equation) ++
      ofFact false y x b a (mkApp3 (mkConst ``Nat.le_of_eq) y x symm)

/-- A proof of `False` from a bound `bound` and one of `bounds` on the same natural number on the
other side whose values leave no number between them: `lower ≤ n t ≤ upper` with `upper < lower`,
by `Nat.le_trans` and `of_decide_eq_false` (the kernel decides `lower ≤ upper` on the two
literals); checked by `Meta.check` (the bounds are proved through definitional unfolding of the
orders). `none` when no bound of `bounds` contradicts `bound`. -/
def Bound.contradiction? (bound : Bound) (bounds : List Bound) : MetaM (Option Expr) := do
  for other in bounds do
    unless other.natTerm == bound.natTerm && other.lower != bound.lower do continue
    let (lower, upper) := if bound.lower then (bound, other) else (other, bound)
    unless upper.value < lower.value do continue
    let nat := mkConst ``Nat
    let low := mkNatLit lower.value
    let high := mkNatLit upper.value
    let le := mkApp4 (mkConst ``LE.le [0]) nat (mkConst ``instLENat) low high
    let trans := mkApp5 (mkConst ``Nat.le_trans) low bound.natTerm high lower.proof upper.proof
    let notLe := mkApp3 (mkConst ``of_decide_eq_false) le (mkApp2 (mkConst ``Nat.decLe) low high)
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))
    let proof := mkApp4 (mkConst ``absurd [0]) le (mkConst ``False) trans notLe
    try
      Meta.check proof
      if ← isDefEq (← inferType proof) (mkConst ``False) then return some proof
    catch _ => pure ()
  return none

/-- The rules of the truth values of the conditions of the splits around a branch, for `simp`:
`theorems` are `returnLemmas`, `conditionLemmas` and the `count` rules of the truth values
(`assume`); `bounds` are their bounds on natural numbers (`boundsOf`); `excluded?` is a proof of
`False` when a truth value rewrites to `False` or its bound contradicts one before it
(`Bound.contradiction?`), in a branch that the truth values exclude. -/
structure Truths where
  theorems : SimpTheorems
  count : Nat := 0
  bounds : List Bound := []
  excluded? : Option Expr := none

/-- No truth value: `theorems` are `returnLemmas` and `conditionLemmas`, and they unfold
`Char.ofUInt8`, so that the code point `(Char.ofUInt8 b).val` of a byte `b` is `b.toUInt32`, the
word that the C file compares. -/
def Truths.start : MetaM Truths := do
  let theorems ← conditionLemmas.foldlM (init := ← returnLemmas) fun theorems name =>
    theorems.addConst name
  return { theorems := ← theorems.addDeclToUnfold ``Char.ofUInt8 }

/-- `truths` with the truth values `hypotheses` as well, outermost first. Each is first rewritten
by `simp` with `theorems`, so also by the rules of the truth values before it (in the notation of
the lemmas, `notationForm`): one that becomes `False` excludes the branch (`excluded?`), as
`x.val = 955` does `¬ 913 ≤ x.val`, and so does one whose bound (`boundsOf`) contradicts a bound
before it (`Bound.contradiction?`), as `969 < x.val` does `x.val ≤ 937`; otherwise its bounds are
added to `bounds`, and the truth value, its rewritten form unless that is `True`, and its `Char`
literal equation (`charLiteralEquation?`) are added to `theorems`. -/
def Truths.assume (truths : Truths) (hypotheses : List Expr) : MetaM Truths := do
  if truths.excluded?.isSome then return truths
  let mut theorems := truths.theorems
  let mut count := truths.count
  let mut bounds := truths.bounds
  for hypothesis in hypotheses do
    let type ← inferType hypothesis
    let written ← notationForm type
    let hypothesis ← if written == type then pure hypothesis
      else mkExpectedTypeHint hypothesis written
    let result ← returnSimp theorems written
    let rewrittenHypothesis ← (match result.proof? with
      | some proof => mkEqMP proof hypothesis
      | none =>
        if result.expr == written then pure hypothesis
        else mkExpectedTypeHint hypothesis result.expr : MetaM Expr)
    if result.expr.isConstOf ``False then
      return { theorems, count, bounds, excluded? := some rewrittenHypothesis }
    for bound in ← boundsOf rewrittenHypothesis do
      if let some excluded ← bound.contradiction? bounds then
        return { theorems, count, bounds, excluded? := some excluded }
      bounds := bound :: bounds
    let literal? ← charLiteralEquation? rewrittenHypothesis
    let rewrittenRule :=
      if rewrittenHypothesis == hypothesis || result.expr.isTrue then [] else [rewrittenHypothesis]
    for rule in [hypothesis] ++ rewrittenRule ++ literal?.toList do
      theorems ← theorems.add (.other (.num `CertiLean.Tactic.Certify.condition count)) #[] rule
      count := count + 1
  return { theorems, count, bounds }

/-- The body of the Lean function of a split context rewritten under the truth values of the
conditions of the splits around it, for the return equations of the branches below them:
`application` is `f parts` (or a projection of it, `(f parts).val`) and `expanded` its body with the
definitions of the module of `f` and the inlined definitions of other modules unfolded
(`unfoldsInReturn`, by `deltaExpand`, which the kernel checks by `δ`); `residual` is `expanded`
rewritten by `simp` with `theorems` (`returnSimp`), with the proof of `expanded = residual.expr`
(`none` when the two are definitionally equal); `lemmas` are `returnLemmas` and `conditionLemmas`;
`theorems` are `returnLemmas` and, once a truth value is `assumed`, `conditionLemmas` and the
`count` rules of the truth values (`assume`); `excluded?` is a proof of `False` when a truth value
rewrites to `False`, in a branch that the truth values exclude. -/
structure Rewritten where
  application : Expr
  expanded : Expr
  residual : Simp.Result
  lemmas : SimpTheorems
  theorems : SimpTheorems
  count : Nat := 0
  assumed : Bool := false
  excluded? : Option Expr := none

namespace Rewritten

/-- The body of `application`, `f parts` (or a projection of it, `(f parts).val`), under no truth
value (`bodyOf`; `expanded` is `application` itself when the body comes with the proof of its
unfold equation). -/
def start (application : Expr) : MetaM Rewritten := do
  -- The body of a recursive function by its unfold equation, the proof of `residual`
  -- (`bodyOf`).
  let (body, proof?) ← bodyOf application
  let expanded := if proof?.isSome then application else body
  let theorems ← returnLemmas
  let lemmas := (← Truths.start).theorems
  return { application, expanded, residual := { expr := body, proof? }, lemmas, theorems }

/-- `rewritten` under the truth values `hypotheses` as well (`Truths.assume`, from `lemmas` at the
first truth value and from `theorems` after it): one that becomes `False` excludes the branch
(`excluded?`); otherwise `residual` is rewritten by `simp` with the rules of `Truths.assume`, its
proof joined to the one before by `Eq.trans`. -/
def assume (rewritten : Rewritten) (hypotheses : List Expr) : MetaM Rewritten := do
  if hypotheses.isEmpty || rewritten.excluded?.isSome then return rewritten
  let theorems := if rewritten.assumed then rewritten.theorems else rewritten.lemmas
  let truths ← Truths.assume { theorems, count := rewritten.count } hypotheses
  if let some excluded := truths.excluded? then
    return { rewritten with assumed := true, excluded? := some excluded }
  let step ← returnSimp truths.theorems rewritten.residual.expr
  let residual ← rewritten.residual.mkEqTrans step
  let { theorems, count, .. } := truths
  return { rewritten with residual, theorems, count, assumed := true }

/-- A proof of `lean = application` in the branch of `rewritten`: the equation of
`notationForm lean` and `residual.expr` (with a `Bool` literal `lean` on the right once a truth
value is assumed, the form of `conditionLemmas`, then `Eq.symm`) is rewritten by `simp` with
`theorems` and what is left is closed by `Eq.refl`, an equation of `USize` terms otherwise by `simp`
with `usizeLemmas`; joined to the proof of `expanded = residual.expr` by `Eq.trans`. By
`False.elim` in a branch that the truth values exclude. -/
def equation (rewritten : Rewritten) (lean : Expr) : MetaM Expr := do
  let written ← notationForm lean
  if let some excluded := rewritten.excluded? then
    return ← mkFalseElim (← mkEq written rewritten.expanded) excluded
  let flip := rewritten.assumed && (lean.isConstOf ``Bool.true || lean.isConstOf ``Bool.false)
  let residual := rewritten.residual.expr
  let goal ← mkFreshExprSyntheticOpaqueMVar
    (← if flip then mkEq residual written else mkEq written residual)
  let target ← instantiateMVars (← goal.mvarId!.getType)
  let result ← returnSimp rewritten.theorems target
  if result.expr.isTrue then
    goal.mvarId!.assign (← match result.proof? with
      | some proof => mkOfEqTrue proof
      | none => pure (mkConst ``True.intro))
  else
    let rest ← applySimpResultToTarget goal.mvarId! target result
    try rest.refl
    catch error =>
      -- An equation of `USize` literals, which no simproc computes: as natural numbers.
      let some (type, _, _) := (← instantiateMVars (← rest.getType)).eq? | throw error
      unless type.isConstOf ``USize do throw error
      let usize ← Meta.Simp.mkContext returnConfig (simpTheorems := #[← usizeLemmas])
        (congrTheorems := ← getSimpCongrTheorems)
      let (rest?, _) ← simpGoal rest usize (simprocs := #[← Meta.Simp.getSimprocs])
      if let some (_, rest) := rest? then rest.refl
  let proof ← instantiateMVars goal
  match rewritten.residual.proof? with
  | none => if flip then mkEqSymm proof else return proof
  | some shared =>
    if flip then mkEqSymm (← mkEqTrans shared proof) else mkEqTrans proof (← mkEqSymm shared)

end Rewritten

/-- Compare the fields of a single-field constructor with the constructor
equality decided by the source. Use the generated injectivity theorem so
neither decision procedure needs to reduce on an open variable. -/
private def constructorDecision? (lean application : Expr) : MetaM (Option Expr) := do
  let lhs := lean.headBeta
  let rhs := application.headBeta
  unless lhs.isAppOfArity ``Decidable.decide 2 && rhs.isAppOfArity ``Decidable.decide 2 do
    return none
  let p := lhs.getArg! 0
  let q := rhs.getArg! 0
  let some (_, a, b) := q.eq? | return none
  let some (_, x, y) := p.eq? | return none
  let .const ctor us := a.getAppFn | return none
  let some (.ctorInfo info) := (← getEnv).find? ctor | return none
  unless info.numFields == 1 && a.isApp && b.isApp && a.appFn! == b.appFn! &&
      a.appArg! == x && b.appArg! == y do return none
  let inj := mkInjectiveEqTheoremNameFor ctor
  unless (← getEnv).contains inj do return none
  let eq := mkApp (mkAppN (mkConst inj us) a.getAppArgs) y
  unless ← isDefEq (← inferType eq) (← mkEq q p) do return none
  let iff := mkApp3 (mkConst ``Iff.of_eq) p q (← mkEqSymm eq)
  let congr := mkApp4 (mkConst ``decide_eq_decide) p q lhs.appArg! rhs.appArg!
  return some (← mkAppM ``Iff.mpr #[congr, iff])

/-- A proof of `lean = application`, where `application` is `f parts` for a function `f` (or a
projection of it, `(f parts).val`), with the truth values `hypotheses` of the conditions in a
branch (`conditionSplit?`, `returnSplit?`): `Rewritten.equation` of the body of `f`
(`Rewritten.start`) under `hypotheses` (`Rewritten.assume`). With no truth value, the equation of
`notationForm lean` and the body of `f` is rewritten by `simp` with `returnLemmas` and the default
simprocs (`zeta`, `iota`, ground literal arithmetic, `if` on decided conditions; no `decide`; a
`match` by `matchStep`, `returnMethods`), and what is left is closed by `Eq.refl`, an equation of
`USize` terms otherwise by `simp` with `usizeLemmas`. -/
def returnEquation (lean application : Expr) (hypotheses : List Expr := []) : MetaM Expr := do
  if let some proof ← constructorDecision? lean application then return proof
  (← (← Rewritten.start application).assume hypotheses).equation lean

/-- The body of the returned application `application` of a split context, rewritten under the
truth values of the splits around it (`Rewritten`) when a return equation below it asks for it
(`get`), and kept in `cell` for the others: `parent` is the cell of the enclosing split (`none` at
the outermost split, which starts from `Rewritten.start application`) and `hypotheses` the truth
values of this branch. `cell` is `none` while the body is not computed and `some none` when the
rewriting failed. -/
structure RewrittenCell where
  application : Expr
  parent : Option RewrittenCell
  hypotheses : List Expr
  cell : IO.Ref (Option (Option Rewritten))

/-- The body from which the body of a cell below `cell` is rewritten, and the truth values to
assume on it: the body of the nearest cell at or above `cell` whose body is computed (`some` of
its `cell`), or `none` above the outermost split (whose body is `Rewritten.start`); with the
truth values of the cells between it and `cell` and of `cell`, outermost first, then `below`. -/
partial def RewrittenCell.pending (cell : RewrittenCell) (below : List Expr) :
    MetaM (Option (Option Rewritten) × List Expr) := do
  if let some rewritten := ← cell.cell.get then return (some rewritten, below)
  match cell.parent with
  | some parent => parent.pending (cell.hypotheses ++ below)
  | none => return (none, cell.hypotheses ++ below)

/-- The body of `cell` (`RewrittenCell`): the nearest body computed above it (`pending`;
`Rewritten.start` at the outermost split) under the truth values of the splits from there to
`cell`, in one `Rewritten.assume`, each step with its heartbeats counted from its own start
(`tryFresh`); computed once and kept. The cells between are not computed, so a chain of `n`
splits whose branches but the last one ask for no body (`closedEquation?`) costs one rewriting.
`none` when a step fails. The implementation of `RewrittenCell.get`. -/
def RewrittenCell.compute (cell : RewrittenCell) : MetaM (Option Rewritten) := do
  if let some rewritten := ← cell.cell.get then return rewritten
  let (base?, hypotheses) ← match cell.parent with
    | some parent => parent.pending cell.hypotheses
    | none => pure (none, cell.hypotheses)
  let base? ← match base? with
    | some base => pure base
    | none => tryFresh (some <$> Rewritten.start cell.application) fun _ => pure none
  let rewritten? ← match base? with
    | some base => tryFresh (some <$> base.assume hypotheses) fun _ => pure none
    | none => pure none
  cell.cell.set (some rewritten?)
  return rewritten?

/-- The body of `cell`: `RewrittenCell.compute`. An opaque constant implemented by it. -/
@[implemented_by RewrittenCell.compute]
opaque RewrittenCell.get (cell : RewrittenCell) : MetaM (Option Rewritten)

/-- Whether `e` has a sum or a product (an application of a constant `add`, `mul`, `hAdd` or
`hMul`, on its last two arguments) of a term with free variables and a numeral of `2 ^ 12` or more
(`numeralOf?`). The kernel unfolds `Nat.add x n` and `Nat.mul x n` for a numeral `n` one
`Nat.succ` at a time, in time linear in `n` (about 85 µs for each unit), when a definitional
equation is not checked by the arguments: for the `4294967264` of `c.val + ('A'.val - 'a'.val)` of
`Char.toUpper`, days. -/
def largeArithmetic (e : Expr) : Bool :=
  let large (n : Expr) : Bool := (numeralOf? n).any (2 ^ 12 ≤ ·)
  (e.find? fun t =>
    match t.getAppFn with
    | .const (.str _ op) _ =>
      if (op == "add" || op == "mul" || op == "hAdd" || op == "hMul") && 2 ≤ t.getAppNumArgs then
        let a := t.getArg! (t.getAppNumArgs - 2)
        let b := t.getArg! (t.getAppNumArgs - 1)
        (large b && a.hasFVar) || (large a && b.hasFVar)
      else false
    | _ => false).isSome

/-- Whether the kernel is not asked whether `a = b` holds by `Eq.refl`: `a` and `b` differ and one
has a sum or a product with a large numeral (`largeArithmetic`), whose unfolding the kernel does not
finish when the equation does not hold. -/
def kernelNotAsked (a b : Expr) : MetaM Bool := do
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  return a != b && (largeArithmetic a || largeArithmetic b)

/-- Whether the kernel does not check `a = b` by `Eq.refl` (`Kernel.isDefEq`), or is not asked
(`kernelNotAsked`), so that an equation is needed. -/
def needsEquation (a b : Expr) : MetaM Bool := do
  if ← kernelNotAsked a b then return true
  return (Kernel.isDefEq (← getEnv) (← getLCtx) a b).toOption == some false

/-- Whether `a = b` holds by `isDefEq` within `20000` thousand heartbeats (a tenth of the default
`maxHeartbeats`), for a value whose check the kernel is not asked (`kernelNotAsked`). -/
def boundedDefEq (a b : Expr) : MetaM Bool :=
  tryFresh
    (withTheReader Core.Context (capHeartbeats 20000000)
      (withNewMCtxDepth (isDefEq a b)))
    fun _ => pure false

/-- The truth values among `hypotheses` that bind a free variable `x` without a value to a closed
term `c`, `x = c` (or `c = x`): `(x, c, h)` with `h : x = c`, the first one of each variable. -/
def boundValues (hypotheses : List Expr) : MetaM (Array (Expr × Expr × Expr)) := do
  let closed (e : Expr) : Bool := !e.hasFVar && !e.hasMVar
  let mut found : Array (Expr × Expr × Expr) := #[]
  for h in hypotheses do
    let some (_, a, b) := (← instantiateMVars (← inferType h)).eq? | continue
    let free (e : Expr) : MetaM Bool := do
      if !e.isFVar || found.any (·.1 == e) then return false
      return (← e.fvarId!.getValue?).isNone
    if (← free a) && closed b then found := found.push (a, b, h)
    else if (← free b) && closed a then found := found.push (b, a, ← mkEqSymm h)
  return found

/-- A proof of `lean = application` in a branch whose truth values `hypotheses` bind free
variables to closed terms (`boundValues`), when the kernel checks the equation by `Eq.refl` with
those terms put in (`Kernel.isDefEq`; when it is asked, `kernelNotAsked`): `Eq.ndrec` of that
`Eq.refl` along each binding. In the branch `x = v` of a split on a `match` on literals, the body
is not rewritten (`returnEquation`). `none` when the terms put in leave a free variable or the
kernel does not check the equation. -/
def closedEquation? (hypotheses : List Expr) (lean application : Expr) : MetaM (Option Expr) := do
  let bound ← boundValues hypotheses
  if bound.isEmpty then return none
  let xs := bound.map (·.1)
  let values := bound.map (·.2.1)
  let lean ← instantiateMVars lean
  let application ← instantiateMVars application
  let closedLean := lean.replaceFVars xs values
  let closedApplication := application.replaceFVars xs values
  if closedLean.hasFVar || closedApplication.hasFVar || closedLean.hasMVar ||
      closedApplication.hasMVar then return none
  if ← kernelNotAsked closedLean closedApplication then return none
  unless (Kernel.isDefEq (← getEnv) (← getLCtx) closedLean closedApplication).toOption ==
      some true do return none
  let mut proof ← mkExpectedTypeHint (← mkEqRefl closedLean)
    (← mkEq closedLean closedApplication)
  -- `proof` is the equation with `x_j := c_j` for `j ≥ i`; the motive puts back `x_i`.
  for i in [0:bound.size] do
    let (x, _, h) := bound[i]!
    let rest := xs.extract (i + 1) xs.size
    let restValues := values.extract (i + 1) values.size
    let equation ← mkEq (lean.replaceFVars rest restValues)
      (application.replaceFVars rest restValues)
    let motive := mkLambda `y .default (← inferType x) (equation.abstract #[x])
    proof ← mkEqNDRec motive proof (← mkEqSymm h)
  return some proof

end CertiLean.Tactic.Certify.Calls
