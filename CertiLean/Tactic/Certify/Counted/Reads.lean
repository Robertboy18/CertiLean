/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Quote.LCNF

public import CertiLean.EndToEnd.Body.Search
public import CertiLean.Quote.LCNF
public import CertiLean.Simulation.Concrete.Body.ShapedValidate

/-!
# The arms of a counted shaped body with field reads

The shaped route (`Tactic.Certify.Shaped`) takes a call-free body with a nonpersistent increment or
decrement that starts with scalar or `size_t` field reads of a parameter, or whose object `cases`
on a parameter has arms that do (`Shaped.Candidate.countedReads`), to the counted validator with
field reads (`BodyModule.validateCountedScalarShaped`); object projections may come between the
reads. This module decides such a body (`countedReadsArm?`) and the arms of such a `cases`
(`armsBeforeCounted`), and gives the witness of `ShapedWitness` of the body
(`countedReadsWitness`): `objectTag` at the `cases`, `value` at each read and projection and
`body w` of the counted search below.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Shaped

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

/-- `some reads` when `code` is a body that the search under `context` leaves without holes
(`reads` false), a `let` of a scalar or `size_t` field read followed by such a body (`reads`
true), or a `let` of an object projection (`oproj`) followed by such a body (`reads` of that body);
`none` otherwise. -/
partial def countedReadsArm? (context : Body.SearchContext) (code : Code .impure) :
    MetaM (Option Bool) := do
  let .ok codeE := Quote.quoteCode code | return none
  let (_, holes) ← (Body.search context codeE).run #[]
  if holes.isEmpty then return some false
  let .let declaration next := code | return none
  match declaration.value with
  | .sproj .. | .uproj .. => return (← countedReadsArm? context next).map fun _ => true
  | .oproj .. => countedReadsArm? context next
  | _ => return none

/-- Whether every arm of `cases` is a body of `countedReadsArm?` under the counted search of
`context` and one of them has a scalar or `size_t` field read. -/
def armsBeforeCounted (context : Body.SearchContext) (cases : Cases .impure) : MetaM Bool := do
  let mut reads := false
  for alternative in cases.alts do
    let some read ← countedReadsArm? { context with counted := true } alternative.getCode
      | return false
    reads := reads || read
  return reads

/-- The witness of `ShapedWitness` of an arm `code` of a candidate with counted field reads
(`Candidate.countedReads`), with its short form: the witness `body w` of the search under `search`
where it leaves no hole, or `value` at a `let` (a scalar or `size_t` field read,
`countedReadsArm?`, or an object projection) above the witness of the rest; `none` when neither
applies. -/
partial def countedReadsArmWitness (search : Body.SearchContext) (code : Expr) :
    MetaM (Option (Expr × Format)) := do
  let (witness, holes) ← (Body.search search code).run #[]
  if holes.isEmpty then
    return some (mkApp (mkConst ``ShapedWitness.body) (← Body.witnessExpr witness),
      "body (" ++ Body.witnessFormat witness ++ ")")
  let head ← Body.kernelWhnf code
  let (``Code.let, #[_, _, next]) := head.getAppFnArgs | return none
  let some (witness, text) ← countedReadsArmWitness search next | return none
  return some (mkApp (mkConst ``ShapedWitness.value) witness, "value (" ++ text ++ ")")

/-- The witness of `ShapedWitness` of the body `code` of a candidate with counted field reads, with
its short form: `objectTag` at its `cases`, whose arms have the witnesses of
`countedReadsArmWitness`, or for a body that is no `cases`, the witness of `countedReadsArmWitness`
of the body; `none` when one of these has none. -/
def countedReadsWitness (search : Body.SearchContext) (code : Expr) :
    MetaM (Option (Expr × Format)) := do
  let head ← Body.kernelWhnf code
  let (``Code.cases, #[_, cases]) := head.getAppFnArgs | countedReadsArmWitness search code
  let cases ← Body.kernelWhnf cases
  let #[_, _, _, _, alternatives] := cases.getAppArgs | return none
  let alternatives ← Body.listElements (← mkAppM ``Array.toList #[alternatives])
  let mut arms := #[]
  let mut texts := #[]
  for alternative in alternatives do
    let armCode ← mkAppM ``Alt.getCode #[alternative]
    let some (witness, text) ← countedReadsArmWitness search armCode | return none
    arms := arms.push witness
    texts := texts.push text
  return some (mkApp (mkConst ``ShapedWitness.objectTag)
      (← mkListLit (mkConst ``ShapedWitness) arms.toList),
    "objectTag [" ++ Format.joinSep texts.toList ", " ++ "]")

end CertiLean.Tactic.Certify.Shaped
