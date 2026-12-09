/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Decision
import LeanCodegen.Tactic.Axioms
import LeanCodegen.Tactic.Header.Claim

/-!
# The header route: an `@[extern]` function by the header row of its `lean.h` body

An `@[extern]` function `f` has no C body of its own: the C code of its callers calls its C
function `symbol`, and when `symbol` is a `static inline` function of `lean.h` each compiled caller
links that body. `headerRoute? f` certifies `f` at level (3) from the header row of `f` and
`symbol` (`Header.headerTheorem?`, the rows registered by `@[header_row]` in the modules of
`Tactic.Header`), one lookup over the whole table, the same for every row:

* `f.codegen.computes`: the statement of the row's theorem, proved by it: for every program,
  runtime interface and distinct parameter identifiers, the call of the Clight body of `symbol` on
  the Clight values of the arguments returns the Clight value of `f` applied to them, from every
  memory, to every continuation (`Runtime.Header.Inline.Computes`);
* `f.codegen.total`: `Source.Claim.TotalCorrect` of that body at Clight, from
  `f.codegen.computes` by `Tactic.Header.totalCorrect_of_computes` (`Header.Row.totalCorrect`):
  every execution from a call on the arguments ends, and ends with the Clight value of `f` applied
  to them.

Both quantify over every program and runtime interface; a row under the premise
`System.Platform.numBits = 64` (`Header.isPlatformPremise`) gives theorems under it, for 64-bit
targets only. The certificate kind is `computes` and the fragment `header`. What is trusted beyond
the kernel and the three standard axioms is that the Clight body of the row is the `lean.h` text of
`symbol` (`headerTrusted`). A function whose symbol has no row is rejected in R with the reason
naming the missing row (`noRowReason`); a function with `@[implemented_by]` beside `@[extern]` is
left to the other phases. The route covers every row of the table, not one function.

A function with no `@[header_row]` row but a level-(3) row (`@[header_total]`,
`Tactic.Header.Claim`, `totalRowOf?`), whose arguments and result relations represent (the
`double`s of `lean_float_add`, `Tactic.Header.LeanFloat`), gets `f.codegen.total` alone, the row's
statement at `f` (`totalRowRoute`), with the same fragment and trusted transcription and the
certificate kind `total`: there is no `f.codegen.computes`.
-/

namespace LeanCodegen.Tactic.Codegen

open Lean Meta Elab

/-- The fragment of the header route in the reports. -/
def headerFragment : String := "header"

/-- The reason for an `@[extern]` function `f` with the C function `symbol` and no header row. -/
def noRowReason (f : Name) (symbol : String) : String :=
  s!"extern: implemented by the C function {symbol}; no header row of {f} and {symbol} \
    (`@[header_row {f} \"{symbol}\"]`, `Tactic.Header.headerTheorem?`)"

/-- What the header route trusts for the C function `symbol`: the transcription of its body. -/
def headerTrusted (symbol : String) : String :=
  s!"the Clight body of the row is the transcription of the lean.h text of {symbol} \
    (docs/TRUST.md)"

/-- The row of the `@[extern]` function `f` that `lookup f symbol` finds for its C function
`symbol`, when a module of `Tactic.Header` declares its theorem: the C function and the theorem,
`none` when `f` has no C function or no such row. -/
def rowOf? (lookup : Name → String → CoreM (Option Name)) (f : Name) :
    CoreM (Option (String × Name)) := do
  let env ← getEnv
  let some symbol := getExternNameFor env `c f | return none
  let some row ← lookup f symbol | return none
  let module? := (env.getModuleIdxFor? row).bind (env.header.moduleNames[·.toNat]?)
  return if module?.any (`LeanCodegen.Tactic.Header).isPrefixOf then some (symbol, row) else none

/-- The header row of the `@[extern]` function `f` that a module of `Tactic.Header` registers
(`@[header_row]`): its C function and theorem, `none` when `f` has no C function or no such row. -/
def headerRowOf? (f : Name) : CoreM (Option (String × Name)) :=
  rowOf? Header.headerTheorem? f

/-- The level-(3) header row of the `@[extern]` function `f` that a module of `Tactic.Header`
registers (`@[header_total]`, `Tactic.Header.Claim`): its C function and theorem, `none` when `f`
has no C function or no such row. -/
def totalRowOf? (f : Name) : CoreM (Option (String × Name)) :=
  rowOf? Header.headerTotalTheorem? f

/-- Whether the statement `type` of a row has the premise `System.Platform.numBits = 64`. -/
def hasPlatformPremise (type : Expr) : MetaM Bool :=
  forallTelescope type fun xs _ => xs.anyM fun x => return Header.isPlatformPremise (← inferType x)

/-- The scope of the level-(3) theorem of the row `computes`: every runtime interface, a scalar per
argument value (the explicit binders that are not proofs and do not occur in the program, the
runtime interface and the function of the `Computes` conclusion, as in `Header.Row.totalCorrect`)
and a scalar result. -/
def headerScope (computes : Name) : MetaM TotalScope := do
  forallTelescope (← getConstInfo computes).type fun xs body => do
    let fixed := body.getAppArgs.toList.take 3
    let values ← xs.filterM fun x => do
      let decl ← x.fvarId!.getDecl
      return decl.binderInfo.isExplicit && !(← isProp decl.type) &&
        !fixed.any (·.containsFVar x.fvarId!)
    return { runtime := .every, inputs := values.toList.map fun _ => .scalar, output := .scalar }

/-- The axioms of the certificates `names`, each once, after rejecting in A any outside the
standard three. -/
def auditedAxioms (names : List Name) : DecisionM (Array Name) := do
  let found ← inPhase "A (audit)" (Axioms.offenders names.toArray Axioms.defaultAllowed)
  unless found.isEmpty do
    reject "A (audit)" s!"axioms outside {Axioms.defaultAllowed}: \
      {found.toList.map fun (name, axioms) => s!"{name}: {axioms.toList}"}"
  inPhase "A (audit)" do
    let mut all : Array Name := #[]
    for name in names do
      for axiomName in ← collectAxioms name do
        unless all.contains axiomName do all := all.push axiomName
    return all

/-- The representation of a value of `type` in a level-(3) header row: a `Float` by the bits of a
`double` (the relations of `Tactic.Header.LeanFloat`) and a `Float32` by the bits of a `float`
(those of `Tactic.Header.LeanFloat32`); no other type has such a row. -/
def totalRowRepresentation (type : Expr) : MetaM TotalRepresentation := do
  let type ← whnfR type
  if type.isConstOf ``Float then return .float
  if type.isConstOf ``Float32 then return .float32
  throwError "no level-(3) header row represents a value of {type}"

/-- The scope of the level-(3) theorem of a row of `f`: every runtime interface, and the
representation (`totalRowRepresentation`) of each explicit argument of `f` and of its result. -/
def totalRowScope (f : Name) : MetaM TotalScope := do
  forallTelescopeReducing (← getConstInfo f).type fun xs result => do
    let explicit ← xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isExplicit
    return { runtime := .every,
             inputs := ← explicit.toList.mapM fun x => do totalRowRepresentation (← inferType x),
             output := ← totalRowRepresentation result }

/-- H for a level-(3) header row `row` of `f` and `symbol` (`totalRowOf?`): the certificate
`f.codegen.total`, the statement of `row` with its function written as `f`
(`Header.totalRowStatement`), proved by `row`, after the audit of its axioms. It is the principal
certificate as well (kind `total`): there is no `Computes` statement of one value. -/
def totalRowRoute (f : Name) (symbol : String) (row : Name) : DecisionM (Option Certified) := do
  let total := f ++ `codegen ++ `total
  if (← getEnv).contains total then
    reject "R (record)" s!"{total} exists already; certify_codegen adds it"
  let mark ← Mark.now
  let info ← getConstInfo row
  let type ← inPhase "K (kernel)" (Header.totalRowStatement f row info.type)
  let scope ← inPhase "K (kernel)" (totalRowScope f)
  let platform := if (← inPhase "K (kernel)" (hasPlatformPremise info.type)) then
      " Under `System.Platform.numBits = 64`: for 64-bit targets only." else ""
  let kernel ← inPhase "K (kernel)" do
    addTheorem total type (mkConst row (info.levelParams.map mkLevelParam))
      s!"**Level 3 at Clight** (`Source.Claim.TotalCorrect` over `Source.Claim.clightSystem`) of \
        the Clight body of `{symbol}`, the C function of `{f}`, for arguments and results that \
        the relations of the level-(3) header row `{row}` represent: every execution from a call \
        on Clight values that represent the arguments, from every memory, ends, and ends with a \
        Clight value that represents `{f}` applied to them.{platform} \
        Trusted: {headerTrusted symbol}."
  let cost ← StepCost.since mark "total" [total] kernel
  let axioms ← auditedAxioms [total]
  return some {
    fragment := headerFragment, refines := total, kind := .total, returns? := none,
    total? := some total, totalScope? := some scope, axioms,
    kernelHeartbeats := #[("total", kernel.heartbeats)], costs := #[cost] }

/-- H: the header route for `f` (module docstring): `none` when `f` has no C function or also has
`@[implemented_by]`; a rejection in R naming the missing row when `f` has neither a header row nor
a level-(3) row; at a header row (`headerRowOf?`) the certificate `f.codegen.computes` (kind
`computes`) with `f.codegen.total`, after the audit of their axioms; otherwise, at a level-(3) row
(`totalRowOf?`), the certificate `f.codegen.total` alone (kind `total`, `totalRowRoute`). -/
def headerRoute? (f : Name) : DecisionM (Option Certified) := do
  let env ← getEnv
  let some symbol := getExternNameFor env `c f | return none
  if (Compiler.getImplementedBy? env f).isSome then return none
  let some (_, row) ← inPhase "R (record)" (headerRowOf? f)
    | match ← inPhase "R (record)" (totalRowOf? f) with
      | some (_, row) => totalRowRoute f symbol row
      | none => reject "R (record)" (noRowReason f symbol)
  let ns := f ++ `codegen
  for suffix in [`computes, `total] do
    if env.contains (ns ++ suffix) then
      reject "R (record)" s!"{ns ++ suffix} exists already; certify_codegen adds it"
  let mark ← Mark.now
  let info ← getConstInfo row
  let computes := ns ++ `computes
  let platform := if (← inPhase "K (kernel)" (hasPlatformPremise info.type)) then
      " Under `System.Platform.numBits = 64`: for 64-bit targets only." else ""
  let trusted := s!" Trusted: {headerTrusted symbol}."
  let kernel ← inPhase "K (kernel)" do
    addTheorem computes info.type (mkConst row (info.levelParams.map mkLevelParam))
      s!"The Clight body of the lean.h function `{symbol}`, the C function of `{f}`, computes \
        `{f}`: the statement of its header row `{row}` (`Runtime.Header.Inline.Computes`).\
        {platform}{trusted}"
  let computesCost ← StepCost.since mark "computes" [computes] kernel
  let mark ← Mark.now
  let total := ns ++ `total
  let (type, value) ← inPhase "K (kernel)" (Header.Row.totalCorrect { function := f, symbol, computes })
  let totalKernel ← inPhase "K (kernel)" do
    addTheorem total type value
      s!"**Level 3 at Clight** (`Source.Claim.TotalCorrect` over `Source.Claim.clightSystem`) of \
        the Clight body of `{symbol}`, the C function of `{f}`: every execution from a call on the \
        Clight values of the arguments, from every memory, ends, and ends with the Clight value of \
        `{f}` applied to them. From `{computes}` by `Tactic.Header.totalCorrect_of_computes`.\
        {platform}{trusted}"
  let totalCost ← StepCost.since mark "total" [total] totalKernel
  let axioms ← auditedAxioms [computes, total]
  return some {
    fragment := headerFragment, refines := computes, kind := .computes, returns? := none,
    total? := some total, totalScope? := some (← inPhase "K (kernel)" (headerScope row)), axioms,
    kernelHeartbeats := #[("computes", kernel.heartbeats), ("total", totalKernel.heartbeats)],
    costs := #[computesCost, totalCost] }

end LeanCodegen.Tactic.Codegen
