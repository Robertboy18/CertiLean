/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Model

/-!
# The domains of the source steps of the linked externs

The source model (`Source.Model.Prim`) steps some externs only on part of their arguments: a step
of `USize.toNat` exists only on a word `n` with `n.toNat < smallNatBound lean64`
(`Prim.usizeToNat`, the small branch of `lean_usize_to_nat`, lean.h:1708; the large branch calls
the external `lean_big_usize_to_nat`, which the model does not have), and likewise a step of
`UInt64.toNat` (`Prim.uint64ToNat`, the small branch of `lean_uint64_to_nat`, lean.h:1717, whose
large branch calls `lean_big_uint64_to_nat`), and a step of `UInt8.ofNat`, …, `USize.ofNat` exists
only on a tagged `n` with `n < smallNatBound lean64` (`Prim.uintOfNat`, the scalar branch of
`lean_uintN_of_nat`, lean.h:2251-2443, whose large branch calls `lean_uintN_of_big_nat`), and a
step of `Int8.ofInt`, …, `ISize.ofInt` exists only on a small `Int` (`Prim.intOfInt`, the scalar
branch of `lean_intN_of_int`, lean.h:2500-3073, whose large branch calls `lean_intN_of_big_int`),
and a step of `UInt8.ofBitVec`, …, `USize.ofBitVec` exists only on a tagged `n` with
`n < smallNatBound lean64` (`Prim.uintOfBitVec`, the scalar branch of `lean_uintN_of_nat_mk`,
lean.h:2254-2445, whose large branch calls `lean_uintN_of_big_nat` and `lean_dec_ref`).
A claim over source runs of
a function that calls such an extern says nothing about a run with a call outside that domain,
since no source run makes one.

`stepDomains names` reads these domains off the constructors of `Source.Model.Prim`, so that
`certify` prints the domain with the claim of every function that calls an extern whose step has
one: the line `domain:` under the function in the plain report and the field `domains` of its
JSON report. For each name, it takes each constructor whose conclusion is a step of the literal
canonical name of the name (`Source.canonical`, so an alias such as `USize.toBitVec` gets the
domain of `USize.toNat`), and each hypothesis of that constructor over its arguments alone: a
proposition that no later part of the constructor's type depends on and whose variables all occur
in the argument list of the conclusion, printed as its binder name and its statement, with the
abbreviations of `Source.Model` (such as `bound`) unfolded. The hypotheses that also name the
state or the result, such as the representations `NatRep s a va` of the `Nat` externs, relate the
arguments to the state and hold for every number, so they are not domains. A constructor over a
variable name gives none: the narrow conversions (`uintToNat`, whose hypotheses name the word kind
of the conversion and hold for every word of it), the header rows (`row`) and the aliases
(`cAlias`, whose domain is that of the canonical name). The exceptions are `uintOfNat`, a step
over a variable name with the premise `named : kind.ofNatName signed = name`, whose hypotheses are
read for every name whose canonical name is an unsigned or signed `ofNat` extern
(`Source.Model.ofNatNames`), and `intOfInt`, with the premise `named : kind.ofIntName = name`,
whose hypotheses are read for every name whose canonical name is an `ofInt` extern
(`Source.Model.ofIntNames`), and `uintOfBitVec`, with the premise `named : kind.ofBitVecName =
name`, whose hypotheses are read for every name whose canonical name is an `ofBitVec` extern
(`Source.Model.ofBitVecNames`); `named`, which names the kind (and the signedness), is not a
domain.

The text is a report: it proves nothing, and no verdict reads it.
-/

@[expose] public section

namespace CertiLean.Tactic.Header

open Lean Meta

/-- Whether `name` is an abbreviation of the source model: a reducible definition of the
namespace `CertiLean.Source.Model`, such as `bound` (`smallNatBound lean64`). -/
def sourceAbbreviation (env : Environment) (name : Name) : Bool :=
  (`CertiLean.Source.Model).isPrefixOf name &&
    getReducibilityStatusCore env name == .reducible

/-- The domains of the source steps of the externs `names` (`Source.Model.Prim`): for each name,
each constructor of `Prim` whose conclusion is a step of the literal canonical name of the name
(`Source.canonical`), or the constructor `uintOfNat` when that canonical name is an `ofNat` extern
(`Source.Model.ofNatNames`), `intOfInt` when it is an `ofInt` extern (`Source.Model.ofIntNames`)
or `uintOfBitVec` when it is an `ofBitVec` extern (`Source.Model.ofBitVecNames`), and each
hypothesis of that constructor that is a proposition, that no
later part of its type depends on and whose variables all occur in the argument list of the
conclusion,
the text `name: binder: statement (constructor)`, with the abbreviations of the source model
unfolded (`sourceAbbreviation`). -/
def stepDomains (names : Array Name) : MetaM (Array String) := do
  let env ← getEnv
  let some (.inductInfo prim) := env.find? ``Source.Model.Prim | return #[]
  let mut domains := #[]
  for name in names do
    let canonical := Source.canonical name
    for constructor in prim.ctors do
      let some info := env.find? constructor | continue
      let texts ← forallTelescope info.type fun hypotheses conclusion => do
        unless (conclusion.getAppArgs[0]?.bind Expr.name?) == some canonical ||
            (constructor == ``Source.Model.Prim.uintOfNat &&
              Source.Model.ofNatNames.contains canonical) ||
            (constructor == ``Source.Model.Prim.intOfInt &&
              Source.Model.ofIntNames.contains canonical) ||
            (constructor == ``Source.Model.Prim.uintOfBitVec &&
              Source.Model.ofBitVecNames.contains canonical) do return #[]
        let arguments := conclusion.getAppArgs[1]?.getD (mkConst ``Unit)
        let mut texts := #[]
        for h : index in [:hypotheses.size] do
          let hypothesis := hypotheses[index]
          let statement ← inferType hypothesis
          unless ← isProp statement do continue
          let later ← (hypotheses.extract (index + 1) hypotheses.size).mapM inferType
          if (later.push conclusion).any (·.containsFVar hypothesis.fvarId!) then continue
          unless hypotheses.all fun x =>
              !statement.containsFVar x.fvarId! || arguments.containsFVar x.fvarId! do continue
          let shown ← ppExpr (← deltaExpand statement (sourceAbbreviation env))
          texts := texts.push s!"{← hypothesis.fvarId!.getUserName}: {shown}"
        return texts
      for text in texts do
        domains := domains.push s!"{name}: {text} ({constructor})"
  return domains

end CertiLean.Tactic.Header
