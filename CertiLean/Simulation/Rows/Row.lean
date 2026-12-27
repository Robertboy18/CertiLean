/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Dispatcher

/-!
# Header rows

A header row links an extern Lean function `f` and the `lean.h` C function `symbol` of `f` to the
theorem stating that the Clight body of `symbol` computes `f` (`Runtime.Header.Inline.Computes`)
on the concrete model. The attribute `@[header_row f "symbol"]` on that theorem registers the row;
`headerRows` lists the rows of the environment and `headerTheorem?` (`Contract.Rows.Table`) looks
one up.

The attribute checks that `f` is a declaration, that the statement of the theorem mentions `f`
and `Runtime.Header.Inline.Computes`, and that `symbol` is the C function of `f`: its `@[extern]`
name (`getExternNameFor`) or, when `f` has none (a `Prop` such as `Float.lt`, whose decision is
the extern `Float.decLt`), the `@[extern]` name of a constant of the statement.

It also rejects a vacuous row (`checkNotVacuous`). The conclusion must be a `Computes` statement,
which asserts a run of the C function that returns, so the C side of a row returns. The attribute
then exhibits arguments for the whole telescope of the theorem, in order: the distinct identifiers
`1`, `2`, … for its binders of type `Clight.Ident`, `0` for one of type `UInt8`, `UInt16`, `UInt32`,
`UInt64`, `USize`, `Int8`, `Int16`, `Int32`, `Int64`, `ISize`, `Float` or `Float32`, `false` for
one of type `Bool`, the checked program with no composite type, no definition, no public name and
the main identifier `1` for one of type `Concrete.CheckedProgram` and `Runtime.Interface.empty` for
one of type `Concrete.Runtime.Interface`; a hypothesis must mention no binder other than the
identifiers, and its `Decidable` instance must evaluate to `true` there. Any other binder (of type
`Empty`, `Fin 0`, a class, …) is rejected, an instance argument included. The one hypothesis it
takes as stated is the platform premise `System.Platform.numBits = 64` (`isPlatformPremise`), which
the kernel does not decide: a row under it (`lean_uint64_to_usize`, some `USize` rows, most rows at
`ISize`) is a row of 64-bit targets only, and its source row has no result elsewhere.
-/

@[expose] public section

namespace CertiLean.Tactic.Header

open Lean Elab Meta

/-- A header row: the extern Lean function `function`, its `lean.h` C function `symbol`, and the
theorem `computes` stating that the Clight body of `symbol` computes `function`. -/
structure Row where
  function : Name
  symbol : String
  computes : Name

/-- The CompCert identifier `n` (`Clight.Positive`, for `1 ≤ n`), by its binary digits. -/
partial def positiveLiteral (n : Nat) : Expr :=
  if n ≤ 1 then mkConst `CertiLean.CompCert.V318.Clight.Positive.one
  else
    let digit := if n % 2 == 0 then `CertiLean.CompCert.V318.Clight.Positive.bit0
      else `CertiLean.CompCert.V318.Clight.Positive.bit1
    mkApp (mkConst digit) (positiveLiteral (n / 2))

/-- The argument `checkNotVacuous` gives a data binder of type `type` (in weak head normal form at
reducible transparency) other than an identifier: `0` for the integer types (`ISize` included),
`Float` and `Float32`, `false` for `Bool`, the checked program with no composite type, no
definition, no public name and the main identifier `1` (its composite environment
`CompositeEnvironment.empty`, by `rfl`) for `Concrete.CheckedProgram`, and
`Runtime.Interface.empty`; `none` for every other type. -/
def dataWitness? (type : Expr) : MetaM (Option Expr) := do
  let .const name [] := type | return none
  if [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Int8, ``Int16, ``Int32, ``Int64,
      ``ISize, ``Float, ``Float32].contains name then
    return some (← mkNumeral type 0)
  if name == ``Bool then return some (mkConst ``Bool.false)
  if name == ``CertiLean.CompCert.V318.Concrete.CheckedProgram then
    let ident := mkConst ``CertiLean.CompCert.V318.Clight.Ident
    let definition ← mkAppM ``Prod #[ident, mkConst ``CertiLean.CompCert.V318.Clight.GlobDef]
    let input := mkAppN (mkConst ``CertiLean.CompCert.V318.Clight.ProgramInput.mk)
      #[← mkListLit (mkConst ``CertiLean.CompCert.V318.Clight.CompositeDefinition) [],
        ← mkListLit definition [], ← mkListLit ident [],
        mkConst ``CertiLean.CompCert.V318.Clight.Positive.one]
    let composites := mkConst ``CertiLean.CompCert.V318.Concrete.CompositeEnvironment.empty
    let checked ← mkAppOptM ``Except.ok
      #[some (mkConst ``CertiLean.CompCert.V318.Concrete.LayoutError), none, some composites]
    return some (← mkAppM ``CertiLean.CompCert.V318.Concrete.CheckedProgram.mk
      #[input, composites, ← mkEqRefl checked])
  if name == ``CertiLean.CompCert.V318.Concrete.Runtime.Interface then
    return some (mkConst ``CertiLean.CompCert.V318.Concrete.Runtime.Interface.empty)
  return none

/-- Whether `type` is the platform premise `System.Platform.numBits = 64` of the rows of 64-bit
targets. -/
def isPlatformPremise (type : Expr) : Bool :=
  match type.eq? with
  | some (_, lhs, rhs) =>
    lhs.isConstOf ``System.Platform.numBits && (rhs.nat? == some 64 || rhs.rawNatLit? == some 64)
  | none => false

/-- Fails unless the theorem `decl` of statement `type` is a `head` statement (by default
`Computes`; `Source.Claim.TotalCorrect` for the total correctness rows of `Contract.Rows.Claim`) that holds
at the arguments it builds for the whole telescope of `type`, in order: the distinct identifiers `1`, `2`,
… for the binders of type `Clight.Ident` (CompCert's `Positive`), `dataWitness?` for every other
binder whose type is not a proposition, and for a hypothesis (a binder whose type is a proposition,
an instance argument included), which must mention no binder other than the identifiers, the proof
`of_decide_eq_true rfl`, after its `Decidable` instance evaluates to `true` (`whnf` at
transparency `all`). Each argument must have the type of its binder at the arguments before it.
It rejects a binder of any other type (`Empty`, `Fin 0`, an instance of a class, …), a theorem with
unsatisfiable hypotheses, such as `first = second` beside `first ≠ second`, and one with a
hypothesis it does not decide, about an argument. The platform premise
`System.Platform.numBits = 64` (`isPlatformPremise`) is the one hypothesis it does not decide: it
takes it as a local hypothesis, the premise of a row of 64-bit targets only. -/
def checkNotVacuous (decl : Name) (type : Expr)
    (head : Name := `CertiLean.Runtime.Header.Inline.Computes) : MetaM Unit := do
  -- the hypotheses as stated, for the messages
  let statedHypotheses ← forallTelescope type fun binders conclusion => do
    unless conclusion.isAppOf head do
      throwError "the conclusion of {decl} is not a `{head.components.getLast!}` statement"
    let mut identifiers := #[]
    for binder in binders do
      if (← whnfR (← inferType binder)).isConstOf `CertiLean.CompCert.V318.Clight.Positive then
        identifiers := identifiers.push binder
    for binder in binders do
      let hypothesis ← inferType binder
      unless (← isProp hypothesis) do continue
      if hypothesis.hasAnyFVar (fun other => !identifiers.any (·.fvarId! == other)) then
        throwError "the hypothesis {hypothesis} of {decl} mentions a binder that is not an \
          identifier, so `header_row` cannot check that it holds"
    binders.filterMapM fun binder => do
      let hypothesis ← inferType binder
      if ← isProp hypothesis then return some (← ppExpr hypothesis) else return none
  -- the arguments, binder by binder, each checked against its binder at the arguments before it,
  -- the platform premise as the local hypothesis `platform`
  let premise ← mkEq (mkConst ``System.Platform.numBits) (mkNatLit 64)
  withLocalDeclD `platform premise fun platform => do
    let mut rest := type
    let mut count := 0
    let mut hypotheses := 0
    repeat
      let .forallE name binderType body _ := rest | break
      let mut argument := mkConst ``Bool.false
      if isPlatformPremise binderType then
        hypotheses := hypotheses + 1
        argument := platform
      else if ← isProp binderType then
        let stated := statedHypotheses.getD hypotheses (← ppExpr binderType)
        hypotheses := hypotheses + 1
        let decision ← try mkDecide binderType catch _ =>
          throwError "the hypothesis {stated} of {decl} has no `Decidable` instance, so \
            `header_row` cannot check that it holds"
        unless (← withAtLeastTransparency .all (whnf decision)).isConstOf ``Bool.true do
          throwError "the hypothesis {stated} of {decl} is not decided true at the distinct \
            identifiers 1, 2, …, so the row may be vacuous"
        argument := mkApp3 (mkConst ``of_decide_eq_true) binderType decision.appArg!
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
      else
        let head ← whnfR binderType
        if head.isConstOf `CertiLean.CompCert.V318.Clight.Positive then
          count := count + 1
          argument := positiveLiteral count
        else
          let some witness ← dataWitness? head
            | throwError "the binder {name.eraseMacroScopes} : {binderType} of {decl} is not of \
                type `Clight.Ident`, an integer type, `Float`, `Float32`, `Bool`, \
                `Concrete.CheckedProgram` or `Concrete.Runtime.Interface`, so `header_row` gives \
                it no argument and the row may be vacuous"
          argument := witness
      unless ← withAtLeastTransparency .all (isDefEq (← inferType argument) binderType) do
        throwError "the argument {argument} that `header_row` gives the binder \
          {name.eraseMacroScopes} of {decl} is not of type {binderType}"
      rest := body.instantiate1 argument

/-- The header rows registered by `@[header_row]`, in the order of registration. -/
initialize rowExtension : SimplePersistentEnvExtension Row (Array Row) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun rows => rows.foldl (· ++ ·) #[] }

/-- `@[header_row f "symbol"]` on a theorem `Computes program runtime body arguments v` registers
it as the header theorem of the extern function `f` and its C function `symbol`; it rejects a
`symbol` that is not the C function of `f`, and a vacuous theorem (`checkNotVacuous`). -/
syntax (name := headerRow) "header_row " ident str : attr

initialize registerBuiltinAttribute {
  name := `headerRow
  descr := "register a theorem as the header theorem of an extern function and its C function"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "`header_row` must be global"
    let `(attr| header_row $f:ident $symbol:str) := stx
      | throwUnsupportedSyntax
    let function ← realizeGlobalConstNoOverloadWithInfo f
    -- the statement only: `find?` would wait for the proof, which is elaborated in parallel
    let some info := (← getEnv).findConstVal? decl
      | throwError "{decl} is not a declaration"
    let used := info.type.getUsedConstants
    unless used.contains function do
      throwError "the statement of {decl} does not mention {function}"
    unless used.contains `CertiLean.Runtime.Header.Inline.Computes do
      throwError "the statement of {decl} is not a `Computes` statement"
    let env ← getEnv
    let symbol := symbol.getString
    match getExternNameFor env `c function with
    | some name =>
      unless name == symbol do
        throwError "{function} is implemented by the C function {name}, not {symbol}"
    | none =>
      unless used.any fun c => getExternNameFor env `c c == some symbol do
        throwError "{function} has no C function, and no constant of the statement of {decl} is \
          implemented by {symbol}"
    (checkNotVacuous decl info.type).run'
    modifyEnv fun env => rowExtension.addEntry env { function, symbol, computes := decl } }

/-- The header rows of the environment. -/
def headerRows [Monad m] [MonadEnv m] : m (Array Row) := do
  return rowExtension.getState (← getEnv)

end CertiLean.Tactic.Header
