/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanCertify.Claim.Roles
import CertiLeanTest.Certify.IntArith
import CertiLeanTest.Certify.ReturnClaims

/-!
# When a certificate with linked callees takes the place of the local one

`linkedCellsObstacle?` compares two certificates of one function in two environments. The ones here
are made by hand: a claim behind a false hypothesis is a theorem, and the report names the
hypothesis as a premise, so `certificate` can give `subject` any claims with any premises. In every
test but one the linked principal claim drops the premise `Cold`, so the replacement would be an
improvement. It is refused when it loses a listed claim or its role, or when a claim that it keeps
says less.
-/

namespace CertiLeanTest.Certify.LinkedReplacement

open Lean Meta CertiLeanCertify
open CertiLean.Tactic.Certify (Certified)
open CertiLean.CompCert.V318.Concrete.Runtime (ApplicationsReturnConstructors Interface ModuleCallUnder)
open CertiLean.EndToEnd (CountedReachedRuns)

/-- The certified function. It takes no object, so every memory can hold its argument. -/
def subject (n : UInt8) : UInt8 := n

/-- The premise that the linked claims do without. -/
def Cold : Prop := False

/-- A premise of both. -/
def Never : Prop := False

/-- A premise that only a linked claim has. -/
def Placed : Prop := False

/-- A family of premises that the report states with one text, the name of their head. -/
def Differs (n : Nat) : Prop := n = n + 1

/-- A hypothesis on two variables whose types name two others, over two types of these. -/
def overBool : Prop := ∀ (p : Bool → Type) (a : Bool) (f : p a → Nat) (z : p a), f z = 0 → True
def overUnit : Prop := ∀ (p : Unit → Type) (a : Unit) (f : p a → Nat) (z : p a), f z = 0 → True

/-- A claim at every memory of a caller. -/
def Everywhere : Prop :=
  ∀ program runtime ids primitives P function declaration code pre,
    ModuleCallUnder program runtime ids primitives P function declaration code pre

/-- A claim at the memories reached from the initial memory only. -/
def Reached : Prop :=
  ∀ program (runtime : Interface) ids primitives entries function declaration code pre,
    CountedReachedRuns program (fun _ _ => runtime) ids primitives entries function declaration
      code pre

/-- Two statements that certify does not classify. -/
def Unknown : Prop := ∀ n : Nat, n = n
def Other : Prop := ∀ n : Nat, n = 0

/-- A claim of a certificate: its suffix, its premises, and its statement behind them. -/
abbrev Claim := Name × List Name × Name

/-- The current environment with the theorems `claims` of `subject`, and with what `more` adds. -/
def certificate (claims : List Claim) (more : MetaM Unit := pure ()) : MetaM Environment := withoutModifyingEnv do
  more
  for (suffix, premises, statement) in claims do
    let some claim := (← getConstInfo statement).value? | throwError "{statement} is no definition"
    let type := premises.foldr (init := claim) fun premise rest =>
      .forallE `h (mkConst premise) rest .default
    let value ← forallBoundedTelescope type (some premises.length) fun hypotheses target => do
      mkLambdaFVars hypotheses (← mkFalseElim target hypotheses.back!)
    addDecl <| .thmDecl
      { name := ``subject ++ `certified ++ suffix, levelParams := [], type, value }
  getEnv

/-- The certificate of `subject` with the theorem `returns?` about its result. -/
def certified (returns? : Option Name := none) : Certified := {
  fragment := "counted", refines := ``subject ++ `certified.refines, axioms := #[]
  kernelHeartbeats := #[], returns? := returns?.map (``subject ++ `certified ++ ·) }

/-- Why the linked certificate with the claims `linked` does not take the place of the local one
with the claims `original`, each with the suffix of its return theorem and with the further declarations of its
certification. -/
def replaces (original linked : List Claim) (returns? linkedReturns? : Option Name := none)
    (more linkedMore : MetaM Unit := pure ()) : MetaM (Option String) := do
  let before ← getEnv
  let first ← certificate original more
  let second ← certificate linked linkedMore
  withEnv second <| linkedCellsObstacle? ``subject (certified returns?) (certified linkedReturns?)
    before first {} {}

/-- The claim beside the principal one, which keeps the premise `Cold` in both certificates. -/
def beside (statement : Name := ``Everywhere) (more : List Name := []) : Claim :=
  (`refines_counted, [``Cold, ``Never] ++ more, statement)

/-- The local claims, with the statement `statement` of the one beside the principal claim. -/
def original (statement : Name := ``Everywhere) : List Claim :=
  [(`refines, [``Cold, ``Never], ``Everywhere), beside statement]

/-- The linked principal claim, without the premise `Cold`. -/
def improved : Claim := (`refines, [``Never], ``Everywhere)

/-- The linked certificate of `found` is kept exactly when `kept` says so. -/
def check (test : String) (kept : Bool) (found : MetaM (Option String)) : MetaM Unit := do
  match kept, ← found with
  | true, some why => throwError "{test}: the replacement is refused: {why}"
  | false, none => throwError "{test}: the replacement is kept"
  | _, _ => return

run_meta do
  -- The fixtures are what the tests take them for. They bind the function and its precondition too, which
  -- a certified claim fixes, so the report names these binders in both statements.
  let bound := #[``Cold, ``Never].map (unlistedPremise ++ ·.toString)
  withEnv (← certificate (original ``Reached)) do
    let env ← getEnv
    let everywhere := claimReportWithReached env (``subject ++ `certified.refines)
    let reached := claimReportWithReached env (``subject ++ `certified.refines_counted)
    unless everywhere.1.1.any (·.extract 0 2 == bound) && everywhere.2.isNone do
      throwError "the claim at every memory is read as {everywhere.1}"
    unless reached.1.1.any (·.extract 0 2 == bound) && reached.2.isSome do
      throwError "the reached claim is read as {reached.1}"
  check "one premise less" true <| replaces original [improved, beside]
  check "no premise less" false <| replaces original original
  check "a side claim is gone" false <| replaces original [improved]
  check "a side claim with one more premise" false <|
    replaces original [improved, beside (more := [``Placed])]
  check "a side claim at fewer memories, with the same premises" false <|
    replaces original [improved, beside ``Reached]
  check "a side claim at the same reached memories" true <|
    replaces (original ``Reached) [improved, beside ``Reached]
  check "a side claim that certify does not classify, unchanged" true <|
    replaces (original ``Unknown) [improved, beside ``Unknown]
  check "a side claim that certify does not classify, with another statement" false <|
    replaces (original ``Unknown) [improved, beside ``Other]
  -- The theorem on the result is a claim of the report through the certificate that names it.
  let returns : Claim := (`returns, [``Never], ``Unknown)
  let linked := [improved, beside]
  check "the theorem on the result, kept" true <|
    replaces (returns :: original) (returns :: linked) `returns `returns
  check "the theorem on the result is gone" false <|
    replaces (returns :: original) linked `returns
  check "the certificate does not name its theorem on the result" false <|
    replaces (returns :: original) (returns :: linked) `returns
  -- What the report states of a theorem on the result is the same at all arguments and at one pair of them.
  let result (proof : Expr) : MetaM Unit := do
    let type ← inferType proof
    let report := returnsForm? (isClaimVariable (← getEnv) (``subject ++ `certified.returns)) type
    unless report.any (·.1.isEmpty) do throwError "the report has premises for{indentExpr type}"
    addDecl <| .thmDecl { name := ``subject ++ `certified.returns, levelParams := [], type, value := proof }
  let everywhere := mkConst `Bool.beq.certified.returnsValue
  let one := mkApp everywhere (toExpr (false, false))
  check "the theorem on the result at every argument, kept" true <|
    replaces original linked `returns `returns (result everywhere) (result everywhere)
  check "the theorem on the result at one argument only" false <|
    replaces original linked `returns `returns (result everywhere) (result one)
  -- The same expression says something else when it names a constant that each certification defines for itself: here
  -- the arguments, all of them in the local certificate, and a proposition.
  let selected (value : Expr) : MetaM Unit := do
    let name := ``subject ++ `certified.inputs
    let pairs ← mkAppM ``Prod #[mkConst ``Bool, mkConst ``Bool]
    addDecl <| .defnDecl { name, levelParams := [], type := .forallE `p pairs pairs .default, value
                           hints := .abbrev, safety := .safe }
    let type := (← inferType everywhere).bindingBody!.instantiate1 (mkApp (mkConst name) (.bvar 0))
    addDecl <| .thmDecl { name := ``subject ++ `certified.returns, levelParams := []
                          type := .forallE `p pairs type .default
                          value := .lam `p pairs (mkApp everywhere (mkApp (mkConst name) (.bvar 0))) .default }
  let pairs ← mkAppM ``Prod #[mkConst ``Bool, mkConst ``Bool]
  let identity := Expr.lam `p pairs (.bvar 0) .default
  check "the theorem on the result at the same generated arguments" true <|
    replaces original linked `returns `returns (selected identity) (selected identity)
  check "the theorem on the result at generated arguments that are one pair now" false <|
    replaces original linked `returns `returns (selected identity)
      (selected (.lam `p pairs (toExpr (false, false)) .default))
  let alias (value : Name) : MetaM Unit := do
    let name := ``subject ++ `certified.statement
    addDecl <| .defnDecl { name, levelParams := [], type := .sort .zero, value := mkConst value
                           hints := .abbrev, safety := .safe }
    addDecl <| .thmDecl { name := ``subject ++ `certified.refines_counted, levelParams := []
                          type := .forallE `h (mkConst ``Never) (mkConst name) .default
                          value := mkApp (mkConst ``False.elim [.zero]) (mkConst name) }
  for (value, kept) in [(``Never, true), (``Cold, false)] do
    check s!"a side claim that names a generated proposition, {value} in the linked certificate" kept <|
      replaces (original.take 1) [improved] (more := alias ``Never) (linkedMore := alias value)
  -- The claim with releases of owned objects of any kind is no line of the report, but `--statements` records it.
  let released : Claim := (`released, [``Never], ``Everywhere)
  check "the claim with releases of owned objects, kept" true <|
    replaces (released :: original) (released :: linked)
  check "the claim with releases of owned objects is gone" false <| replaces (released :: original) linked

run_meta do
  -- Two hypotheses with the same head have the same text in the report, so they are compared as they are.
  let env ← getEnv
  let premise (n : Expr) : Expr := mkApp (mkConst ``Differs) n
  let one := premise (mkNatLit 1)
  let two := premise (mkNatLit 2)
  let claim (domain : Expr) : Expr := .forallE `h domain (mkConst ``True) .default
  unless unlistedPremises env ``subject (claim one) == unlistedPremises env ``subject (claim two) do
    throwError "the two hypotheses have different texts"
  let numbers (count : Nat) := Array.replicate count (mkConst ``Nat)
  let within (test : String) (expected : Bool) (count : Nat) (old new : List Expr) : MetaM Unit := do
    unless (hypothesesWithin? (numbers 4) (numbers count) old new).isSome == expected do
      throwError "{test}: expected {expected}"
  within "a hypothesis of both claims" true 0 [one, two] [two]
  within "another hypothesis with the same head" false 0 [one] [two]
  -- Of a variable of the claim: the same at another place, and not at a number or at two variables that are one now.
  within "the same hypothesis on a variable at another place" true 2 [premise (.bvar 3)] [premise (.bvar 0)]
  within "a hypothesis on every number for one on a number" false 1 [one] [premise (.bvar 0)]
  let differ (m n : Nat) : Expr := mkApp3 (mkConst ``Ne [1]) (mkConst ``Nat) (.bvar m) (.bvar n)
  within "two hypotheses on one variable" true 2 [premise (.bvar 0), differ 0 1] [premise (.bvar 1), differ 1 0]
  within "two hypotheses on two variables, on one now" false 1
    [premise (.bvar 0), differ 1 2] [premise (.bvar 0), differ 0 0]
  within "a second choice for the first hypothesis" true 2
    [premise (.bvar 0), premise (.bvar 1), differ 1 0] [premise (.bvar 0), differ 0 1]
  -- A hypothesis that is the same expression, whose variables have types that name variables of other types.
  let read (family : Name) : MetaM (Array Expr × Array Expr) := do
    let some type := (← getConstInfo family).value? | throwError "no definition"
    return claimHypotheses env ``subject type
  let (known, oldTypes) ← read ``overBool
  for (family, expected) in [(``overBool, true), (``overUnit, false)] do
    let (asked, types) ← read family
    unless asked.back? == known.back? && known.size == 2 do throwError "{family} has the hypotheses {asked}"
    for asked in [asked.toList, asked.toList.drop 1] do
      unless (hypothesesWithin? oldTypes types known.toList asked).isSome == expected do
        throwError "{family}: expected {expected}"
  -- The constants in it have the same values in both certificates.
  let generated (value : Name) : MetaM Environment := withoutModifyingEnv do
    addDecl <| .defnDecl { name := `generated, levelParams := [], type := .sort .zero, value := mkConst value
                           hints := .abbrev, safety := .safe }
    getEnv
  let cold ← generated ``Cold
  unless sameConstants env cold (← generated ``Cold) #[`generated] do throwError "the same constant is another one"
  if sameConstants env cold (← generated ``Never) #[`generated] then throwError "another constant is the same one"

/-- The claim of `addOf` with a premise that the report names, at calls that do not exist, behind another one. -/
def named (C : Prop) : Prop :=
  True → ApplicationsReturnConstructors (fun _ _ _ _ _ => False) → C

/-- The same without the other premise, at all calls. -/
def stronger (C : Prop) : Prop := ApplicationsReturnConstructors (fun _ _ _ _ _ => True) → C

/-- The same at the calls of `named`. -/
def fewer (C : Prop) : Prop := ApplicationsReturnConstructors (fun _ _ _ _ _ => False) → C

/-- Two hypotheses that a function on two values can meet, behind another one. -/
def apart (C : Prop) : Prop := True → ∀ (f : Bool → Nat) (x y : Bool), f x = 0 → f y = 1 → C

/-- The same two on a type with one value, where they exclude each other. -/
def together (C : Prop) : Prop := ∀ (f : Unit → Nat) (x y : Unit), f x = 0 → f y = 1 → C

/-- The two hypotheses of `apart`, with the variables in another order. -/
def moved (C : Prop) : Prop := ∀ (y x : Bool) (f : Bool → Nat), f x = 0 → f y = 1 → C

run_meta do
  let addOf := ``CertiLeanTest.Certify.IntArith.addOf.certified.refines
  -- The claim `change` of `addOf`, which puts `binders` binders in front of it.
  let certificate (change : Name) (binders : Nat) : MetaM Environment := withoutModifyingEnv do
    let some value := (← getConstInfo change).value? | throwError "no definition"
    let claim := (← getConstInfo addOf).type
    let type := value.beta #[claim]
    let value ← forallBoundedTelescope type (some binders) fun hypotheses _ =>
      mkLambdaFVars hypotheses (mkConst addOf)
    addDecl <| .thmDecl { name := ``subject ++ `certified.refines, levelParams := [], type, value }
    getEnv
  let before ← getEnv
  -- The report has one text for the premise at all calls and at none, and for all equations.
  let equations := #[unlistedPremise ++ "Eq", unlistedPremise ++ "Eq"]
  for (change, binders, premises, replacements) in
      [(``named, 2, #["ApplicationsReturnConstructors"], [(``fewer, 1, true), (``stronger, 1, false)]),
       (``apart, 6, equations, [(``moved, 5, true), (``together, 5, false)])] do
    let first ← certificate change binders
    for (replacement, binders, kept) in replacements do
      let second ← certificate replacement binders
      let found := claimPremises second (``subject ++ `certified.refines)
      unless found == some premises do throwError "{replacement} has the premises {found}"
      check s!"the premises of {replacement}" kept <| withEnv second <|
        linkedCellsObstacle? ``subject (certified none) (certified none) before first {} {}

/-! ## The comparison of one claim -/

/-- A claim at the reached memories, with one premise, one domain, one initializer that runs by
hypothesis and an assumption on the closures from the arguments. -/
def reading : ClaimReading := {
  premises? := some #["warm"], scope := "from the reached memories"
  memories? := some ⟨"ClosureStaticReached", #["CountsReady entry"]⟩
  domains := #[.reachedNumbers], runs := #[`cell]
  closures? := some {
    hypotheses := #[`Runs], conditions := #["kept"], arguments := true, built? := some #[`g] } }

-- A claim says no less than itself, and one that drops a restriction says no less either.
#guard (reading.loss? reading).isNone
#guard (reading.loss? { reading with premises? := some #[] }).isNone
#guard (reading.loss? { reading with domains := #[] }).isNone
#guard (reading.loss? { reading with runs := #[] }).isNone
#guard (reading.loss? { reading with closures? := none }).isNone
-- Each further restriction counts, and so does a statement that is not classified.
#guard (reading.loss? { reading with premises? := some #["warm", "placed"] }).isSome
#guard (reading.loss? { reading with premises? := none }).isSome
#guard (({ reading with premises? := none } : ClaimReading).loss? reading).isSome
#guard (reading.loss? { reading with scope := "from the initial memory" }).isSome
#guard (reading.loss? { reading with
  memories? := some ⟨"ClosureStaticReached", #["CountsReady entry", "MpzTied caller"]⟩ }).isSome
#guard (reading.loss? { reading with domains := #[.reachedNumbers, .reachedValues] }).isSome
#guard (reading.loss? { reading with runs := #[`cell, `other] }).isSome
#guard (({ reading with closures? := none } : ClaimReading).loss? reading).isSome

/-- `reading` with the assumption on closures changed by `change`. -/
def changed (change : ClosureRuns → ClosureRuns) : ClaimReading :=
  { reading with closures? := reading.closures?.map change }

#guard (reading.loss? (changed ({ · with hypotheses := #[`Runs, `More] }))).isSome
#guard (reading.loss? (changed ({ · with conditions := #["kept", "another"] }))).isSome
#guard (reading.loss? (changed ({ · with built? := some #[`g, `h] }))).isSome
#guard (reading.loss? (changed ({ · with built? := none }))).isSome
#guard ((changed ({ · with arguments := false })).loss? reading).isSome
#guard ((changed ({ · with built? := none })).loss? reading).isNone

end CertiLeanTest.Certify.LinkedReplacement
