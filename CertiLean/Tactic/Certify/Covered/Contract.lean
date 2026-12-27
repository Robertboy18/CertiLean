/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.CoveredHeader
public import CertiLean.Tactic.Certify.Covered.Route

/-!
# Contract calls before a covered run, in `certilean`

A body that begins with `let`s of full applications of comparisons of the contract registry
(`CallResultType.contractNames`) or of narrow `toNat` conversions, or of constants with the C
function of one of them (`Source.canonical`, such as `Nat.ble`), of `Nat` literals and of
constructors after them, and goes on with nodes of the covered check without calls (`takes`),
with a nonpersistent decrement, is a candidate of the contract route at the inline-closure header
(`candidate`, decided on the evaluation under `Config.lp64`). `certilean` evaluates it
under `Config.lp64InlineClosure` and, in place of the body validator, states the theorem
`f.certified.body_ready` (`bodyReady`): at every entry world and entry heap the body passes
`checkCoveredContract` with the contract call check `BodyModule.contractCall` under
`BodyProfile.headerContract` and `checkCoveredBody` with no call, by one kernel evaluation. Its
claim `f.certified.refines` is `EndToEnd.CoveredContractCallRefines` (`refines`), from
`Closing.Input.CalleeEntryReady.coveredContractCallRefines`, which holds for all programs.
-/

public meta section

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Tactic.Certify.CoveredContract

/-- Whether every literal of a body is a scalar literal (`isScalarLiteral`) or a `Nat` literal
below `UInt32.size`, the literals that `checkCoveredBody` takes. -/
partial def scalarLiterals : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value with
        | .lit (.nat literal) => decide (literal < UInt32.size)
        | .lit literal => isScalarLiteral literal
        | _ => true) && scalarLiterals next
  | .inc _ _ _ _ next | .dec _ _ _ _ _ next => scalarLiterals next
  | .cases cases => cases.alts.all fun alternative => scalarLiterals alternative.getCode
  | _ => true

/-- Whether a body is a covered run without calls that `checkCoveredBody` may take, read without
the types and the owned locals (`CoveredRoute.nodesTaken` with no member, `scalarLiterals`), with a
nonpersistent decrement (`Counted.persistentDecs` fails). -/
def coveredTail (code : Code .impure) : Bool :=
  CoveredRoute.nodesTaken (fun _ => false) code && scalarLiterals code &&
    !Counted.persistentDecs code

/-- Whether a body is one of the route: `let`s of full applications of a comparison of
`CallResultType.contractNames` or a conversion of `Source.Model.narrowToNatNames`, or of a name
whose canonical name (`Source.canonical`) is one of them, as `BodyModule.contractCall` takes, to
arguments, of `Nat` literals below `UInt32.size` and, after an application (`called`), of
constructors with arguments, nonpersistent decrements and `cases` whose alternatives are of the
route or `coveredTail`s with at least one of the route, with at least one application and the last
`let` an application or a constructor, then a `coveredTail`, or after a constructor a covered run
without calls that may have no decrement (`CoveredRoute.nodesTaken`, `scalarLiterals`). -/
partial def takes (called : Bool) : Code .impure → Bool
  | .let declaration next =>
      match declaration.value with
      | .fap name arguments =>
          let names := CallResultType.contractNames ++ Source.Model.narrowToNatNames
          (names.contains name || names.contains (Source.canonical name)) &&
            !arguments.isEmpty && (takes true next || coveredTail next)
      | .lit (.nat literal) => decide (literal < UInt32.size) && takes called next
      | .ctor _ arguments =>
          called && !arguments.isEmpty &&
            (takes true next ||
              CoveredRoute.nodesTaken (fun _ => false) next && scalarLiterals next)
      | _ => false
  | .dec _ _ _ false _ next => takes called next
  | .cases cases =>
      cases.alts.any (fun alternative => takes called alternative.getCode) &&
        cases.alts.all fun alternative =>
          takes called alternative.getCode || coveredTail alternative.getCode
  | _ => false

/-- Whether the body of `f` in the evaluation under `Config.lp64` (`lp64Compiled?`) is a candidate
of the route (`takes`) with a nonpersistent decrement (`Counted.persistentDecs` fails). -/
def candidate (lp64Compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name) : Bool :=
  match lp64Compiled? with
  | some (.ok evaluation) =>
    match evaluation.definitions.find? (·.declaration.name == f) with
    | some definition =>
      match definition.declaration.value with
      | .code code => takes false code && !Counted.persistentDecs code
      | _ => false
    | none => false
  | _ => false

/-- The proof that the input `input` is evaluated with the inline-closure header, by reduction. -/
def inlineE (input : Expr) : MetaM Expr := do
  mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) input) (mkConst ``Bool.true))

/-- The statement and the proof of `f.certified.body_ready` of the route, for the input `input`
with the entry readiness `entryReady`, the facts `calleeBody` of its body and the call table
`module` over `Closing.Input.contractFunctionsTied`, at the fuel and budget of `CoveredRoute` on
the body `code`: the premise `checked` of
`Closing.Input.CalleeEntryReady.coveredContractCallRefines`, proved by `Eq.refl true` at every
entry world and entry heap (one kernel evaluation of `checkCoveredContract`). -/
def bodyReady (input entryReady calleeBody module : Expr) (code : Code .impure) :
    MetaM (Expr × Expr) := do
  let claim ← inferType (mkConst ``Closing.Input.CalleeEntryReady.coveredContractCallRefines)
  let (args, _, _) ← forallMetaTelescope claim
  unless args.size == 13 do
    throwError "coveredContractCallRefines has {args.size} arguments, not 13"
  args[0]!.mvarId!.assign input
  args[1]!.mvarId!.assign (← inlineE input)
  args[2]!.mvarId!.assign entryReady
  args[3]!.mvarId!.assign calleeBody
  unless ← isDefEq args[9]! module do
    throwError "the call table is not over Closing.Input.contractFunctionsTied"
  args[10]!.mvarId!.assign (mkNatLit (CoveredRoute.fuel code))
  args[11]!.mvarId!.assign (mkNatLit (CoveredRoute.budget (fun _ => 0) code))
  let type ← instantiateMVars (← inferType args[12]!)
  if type.hasMVar then throwError "the body check of the route has metavariables"
  let value ← forallTelescope type fun xs equation => do
    mkLambdaFVars xs (← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) equation)
  return (type, value)

/-- The statement and the proof of `f.certified.refines` of the route:
`EndToEnd.CoveredContractCallRefines program function declaration code budget` from
`Closing.Input.CalleeEntryReady.coveredContractCallRefines` at the links `links` with `linked`,
the selection `selection` with its slices `sliced`, the identifiers `intIds`, the call table
`module` and the theorem `bodyReady` of `bodyReady`. -/
def refines (input entryReady calleeBody links linked selection sliced intIds module bodyReady
    program function declaration codeE : Expr) (code : Code .impure) : MetaM (Expr × Expr) := do
  let fuel := mkNatLit (CoveredRoute.fuel code)
  let budget := mkNatLit (CoveredRoute.budget (fun _ => 0) code)
  return (mkAppN (mkConst ``CoveredContractCallRefines) #[program, function, declaration, codeE,
      budget],
    mkAppN (mkConst ``Closing.Input.CalleeEntryReady.coveredContractCallRefines)
      #[input, ← inlineE input, entryReady, calleeBody, links, linked, selection, sliced, intIds,
        module, fuel, budget, bodyReady])

/-- The documentation of `f.certified.body_ready` of the route, for `f` in the namespace `ns`. -/
def bodyReadyDoc (ns f : Name) : String :=
  s!"The body `{ns ++ `code}` of `{f}` begins with calls of comparisons of the contract registry \
    and goes on with a covered run: at every entry world and entry heap it passes \
    `checkCoveredContract` on its owned parameters with the contract call check \
    `BodyModule.contractCall` under the profile `BodyProfile.headerContract` and \
    `checkCoveredBody` with no call (one kernel evaluation)."

/-- The documentation of `f.certified.refines` of the route, for `f` in the namespace `ns`. -/
def refinesDoc (ns f : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of `{f}` (`EndToEnd.CoveredContractCallRefines`, compiler IR → C refinement under the \
    contract scope): every terminating run of the body in the source model from the covered fact \
    of its owned parameters gives a run of the function at the contract runtime \
    `EndToEnd.headerContractRuntime` of every entry world and entry heap, from every caller world \
    whose memory the ghost `MpzGhost.withWord entry entryHeap` ties to the source heap \
    (`Closing.Input.CalleeEntryReady.coveredContractCallRefines`)."

end CertiLean.Tactic.Certify.CoveredContract
