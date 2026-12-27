/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Int.ArithRun
public meta import CertiLean.Simulation.Contract.CountedLine
public meta import CertiLean.Simulation.Contract.RouteLine

public import CertiLean.Contract.Counted.Closing
public import CertiLean.Contract.Header
public import CertiLean.Contract.Rows.Int.ArithClosing
public import CertiLean.Contract.Rows.Int.ArithCounted
public import CertiLean.Contract.Rows.Int.OfNatClosing
public import CertiLean.Contract.Rows.Nat.AbsClosing
public import CertiLean.Contract.Rows.Nat.ArithCounted
public import CertiLean.Tactic.Certify.Module

/-!
# The contract route at the inline-closure header, in `certilean`

A body that projects or unboxes an object (`Module.projects`) and calls a comparison of the
contract registry, `Nat.add` or `Nat.sub` is a candidate of the contract route at the
inline-closure header (`ContractHeader.candidate`, decided on the evaluation under
`Config.lp64`): `certilean`
evaluates it under `Config.lp64InlineClosure`, searches the body under the profile
`BodyProfile.headerContract` at the runtime `EndToEnd.headerContractRuntime`
(`ContractHeader.runtimeProfile`), and states `EndToEnd.HeaderContractCallRefines` from
`Closing.Input.CalleeEntryReady.headerContractCallRefines_linked`. A candidate that the route does
not take is decided again under `Config.lp64`, as a candidate of the shaped route is.

A body of the contract route under `Config.lp64` whose holes call `Nat.add` or `Nat.sub`
(`natArith`) is searched at the runtime `EndToEnd.natArithRuntime` under the profile
`BodyProfile.natArith`, and its claim is `EndToEnd.NatArithCallRefines`, from
`Closing.Input.CalleeEntryReady.natArithCallRefines_linked`. At the inline-closure header, where a
body that projects an object field before it calls `Nat.add` or `Nat.sub` is a candidate too, the
runtime is `EndToEnd.headerNatArithRuntime`, the profile `BodyProfile.headerNatArith` and the
claim `EndToEnd.HeaderNatArithCallRefines`, from
`Closing.Input.CalleeEntryReady.natArithCallRefinesOver_linked` at the base runtime of
`EndToEnd.headerNatArith_isScalar` (`claimBaseArgs`). A body whose holes call `Int.neg`,
`Int.add`, `Int.sub` or `Int.mul` (`intArith`) is taken the same way with the contracts of
`Contract.IntArith.family`: the runtimes `EndToEnd.intArithRuntime` and
`EndToEnd.headerIntArithRuntime`, the profiles `BodyProfile.intArith` and
`BodyProfile.headerIntArith` and the claims `EndToEnd.IntArithCallRefines` and
`EndToEnd.HeaderIntArithCallRefines`.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.ContractHeader

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Whether a body calls a comparison of the contract registry (`CallResultType.contractNames`)
or an operation of a kind of the Nat arithmetic of `lean.h` (`NatArithRun.kindOp`) or of the
`Int` arithmetic that builds its result (`IntArithRun.intOp`, `Kind.builds`: no remainder), or
another constant with its C function (`Source.canonical`), in a `let` of its spine (through count
steps and scalar setters) or of an arm of one of its `cases` blocks. -/
partial def callsContract : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value with
        | .fap name _ => CallResultType.contractNames.contains (Source.canonical name) ||
            EmitC.NatArithClight.Kind.all.any (fun kind =>
              Source.canonical name == (Tactic.Header.NatArithRun.kindOp kind).source) ||
            EmitC.IntArithClight.Kind.all.any fun kind => kind.builds &&
              Source.canonical name == (Tactic.Header.IntArithRun.intOp kind).name
        | _ => false) || callsContract next
  | .cases cases => cases.alts.any fun alternative => callsContract alternative.getCode
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .sset _ _ _ _ _ next _ | .uset _ _ _ next _ =>
      callsContract next
  | _ => false

/-- Whether the body of `f` in the evaluation under `Config.lp64` (`lp64Compiled?`) is a candidate
of the contract route at the inline-closure header: it passes `ContractLine.check`, projects or
unboxes an object (`Module.projects`), whose facts `BodyProfile.contract` lacks, and calls a
comparison of the contract registry or an operation of the Nat or `Int` arithmetic
(`callsContract`).
`ContractLine.check []` excludes no name: the contract route holds at every list of excluded names
(`Closing.Input.CalleeEntryReady.contractCallRefinesTied_linked`). -/
def candidate (lp64Compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name) : Bool :=
  match lp64Compiled? with
  | some (.ok evaluation) =>
    match evaluation.definitions.find? (·.declaration.name == f) with
    | some definition =>
      match definition.declaration.value with
      | .code code =>
        ContractLine.check [] [definition.declaration] code &&
          Module.projects code && callsContract code
      | _ => false
    | none => false
  | _ => false

/-- Whether the body `code` of the declaration `declaration` is a body of the contract route
with count steps: it fails `ContractLine.check []` and passes `ContractLine.checkCounted []`, so
its count steps are increments (`Closing.Input.CalleeEntryReady.countedContractCallRefines_linked`,
which holds at every list of excluded names). -/
def countedLine (declaration : Decl .impure) (code : Code .impure) : Bool :=
  !ContractLine.check [] [declaration] code && ContractLine.checkCounted [] [declaration] code

/-- Whether the node `hole` is an increment, which the search without counts leaves as a hole and
the search of the contract route with count steps takes (`countedLine`). -/
def countStep : Code .impure → Bool
  | .inc .. => true
  | _ => false

/-- The runtime and the profile of the contract route over the input `input`, whose program is
`program`: at the inline-closure header (`header`, for an input evaluated with it),
`EndToEnd.headerContractRuntime program entry entryHeap` and
`BodyProfile.headerContract input rfl globals entry entryHeap`, and with the Nat arithmetic
(`natArith`) `EndToEnd.headerNatArithRuntime program entry entryHeap` and
`BodyProfile.headerNatArith input rfl globals entry entryHeap`; with the Nat arithmetic at the
LP64 header, `EndToEnd.natArithRuntime program entry entryHeap` and
`BodyProfile.natArith program globals entry entryHeap`; with the `Int` arithmetic
(`intArith`) the same with `headerIntArithRuntime`, `BodyProfile.headerIntArith`,
`intArithRuntime` and `BodyProfile.intArith`; with the calls of `Int.natAbs` (`natAbs`, at the
LP64 header) `EndToEnd.natAbsRuntime program entry entryHeap` and
`BodyProfile.natAbs program globals entry entryHeap`; and otherwise
`EndToEnd.contractRuntime program entry entryHeap` and
`BodyProfile.contract program globals entry entryHeap`. -/
def runtimeProfile (header : Bool) (input program globals entry entryHeap : Expr)
    (natArith : Bool := false) (intArith : Bool := false) (natAbs : Bool := false) :
    Expr × Expr :=
  if header then
    let (runtime, profile) := if natArith then
        (``EndToEnd.headerNatArithRuntime, ``BodyProfile.headerNatArith)
      else if intArith then (``EndToEnd.headerIntArithRuntime, ``BodyProfile.headerIntArith)
      else (``EndToEnd.headerContractRuntime, ``BodyProfile.headerContract)
    (mkApp3 (mkConst runtime) program entry entryHeap,
      mkAppN (mkConst profile)
        #[input, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true),
          globals, entry, entryHeap])
  else if natAbs then
    (mkApp3 (mkConst ``EndToEnd.natAbsRuntime) program entry entryHeap,
      mkApp4 (mkConst ``BodyProfile.natAbs) program globals entry entryHeap)
  else if natArith then
    (mkApp3 (mkConst ``EndToEnd.natArithRuntime) program entry entryHeap,
      mkApp4 (mkConst ``BodyProfile.natArith) program globals entry entryHeap)
  else if intArith then
    (mkApp3 (mkConst ``EndToEnd.intArithRuntime) program entry entryHeap,
      mkApp4 (mkConst ``BodyProfile.intArith) program globals entry entryHeap)
  else
    (mkApp3 (mkConst ``EndToEnd.contractRuntime) program entry entryHeap,
      mkApp4 (mkConst ``BodyProfile.contract) program globals entry entryHeap)

/-- `runtimeProfile` at the input `input`: at a `filtered` input (`Closing.Input.filtered`, which
Lean's reduction decides, the input `Closing.Input.ofDefinedChecks` of a unit that defines
`lean_dec`), the profile `BodyProfile.contract` moved to the header without the declarations
that the lowered definitions define (`BodyProfile.withoutDefined` at `Closing.Input.definable`,
the freshness of `Closing.definableHeaderNames` by `decide`; `Module.profileAtInput`), the header
of the program certificate of the input (`Closing.Input.header`); `runtimeProfile` otherwise. The
inline-closure header has no filtered input (`Closing.Input.unfiltered_of_inline`). -/
def runtimeProfileOf (header : Bool) (input program globals entry entryHeap : Expr)
    (natArith : Bool := false) (intArith : Bool := false) (natAbs : Bool := false) :
    MetaM (Expr × Expr) := do
  let (runtime, profile) :=
    runtimeProfile header input program globals entry entryHeap natArith intArith natAbs
  if header then return (runtime, profile)
  return (runtime, ← Module.profileAtInput input profile)

/-- The claim of the contract route and the theorem that states it: at the inline-closure header
(`header`), `EndToEnd.HeaderContractCallRefines` and
`Closing.Input.CalleeEntryReady.headerContractCallRefines_linked`, and with the Nat arithmetic
(`natArith`) `EndToEnd.HeaderNatArithCallRefines` and
`Closing.Input.CalleeEntryReady.natArithCallRefinesOver_linked` (with `claimBaseArgs`); with the
Nat arithmetic at the
LP64 header, `EndToEnd.NatArithCallRefines` and
`Closing.Input.CalleeEntryReady.natArithCallRefines_linked`; with the `Int` arithmetic
(`intArith`) the same with `HeaderIntArithCallRefines`, `intArithCallRefinesOver_linked`,
`IntArithCallRefines` and `intArithCallRefines_linked`; and otherwise
`EndToEnd.ContractCallRefines` and `Closing.Input.CalleeEntryReady.contractCallRefines_linked`;
with count steps (`counted`, at the LP64 header), `EndToEnd.CountedContractCallRefines` and
`Closing.Input.CalleeEntryReady.countedContractCallRefines_linked`, and with the Nat arithmetic
as well `EndToEnd.CountedNatArithCallRefines` and
`Closing.Input.CalleeEntryReady.countedNatArithCallRefines_linked`, and with the `Int` arithmetic
`EndToEnd.CountedIntArithCallRefines` and
`Closing.Input.CalleeEntryReady.countedIntArithCallRefines_linked`, and with the calls of
`Int.natAbs` (`natAbs`) `EndToEnd.CountedNatAbsCallRefines` and
`Closing.Input.CalleeEntryReady.countedNatAbsCallRefines_linked`; with count steps and the calls
of `Int.ofNat` (`natToInt`) the same claims from the theorems `_withInt` in place of `_linked`
(`countedContractCallRefines_withInt`, `countedNatArithCallRefines_withInt`,
`countedIntArithCallRefines_withInt`, `countedNatAbsCallRefines_withInt`). -/
def claimNames (header : Bool) (natArith : Bool := false) (intArith : Bool := false)
    (counted : Bool := false) (natAbs : Bool := false) (natToInt : Bool := false) : Name × Name :=
  if counted then
    let (claim, linked, withInt) :=
      if natAbs then
        (``EndToEnd.CountedNatAbsCallRefines,
          ``Closing.Input.CalleeEntryReady.countedNatAbsCallRefines_linked,
          ``Closing.Input.CalleeEntryReady.countedNatAbsCallRefines_withInt)
      else if natArith then
        (``EndToEnd.CountedNatArithCallRefines,
          ``Closing.Input.CalleeEntryReady.countedNatArithCallRefines_linked,
          ``Closing.Input.CalleeEntryReady.countedNatArithCallRefines_withInt)
      else if intArith then
        (``EndToEnd.CountedIntArithCallRefines,
          ``Closing.Input.CalleeEntryReady.countedIntArithCallRefines_linked,
          ``Closing.Input.CalleeEntryReady.countedIntArithCallRefines_withInt)
      else
        (``EndToEnd.CountedContractCallRefines,
          ``Closing.Input.CalleeEntryReady.countedContractCallRefines_linked,
          ``Closing.Input.CalleeEntryReady.countedContractCallRefines_withInt)
    (claim, if natToInt then withInt else linked)
  else if header && natArith then
    (``EndToEnd.HeaderNatArithCallRefines,
      ``Closing.Input.CalleeEntryReady.natArithCallRefinesOver_linked)
  else if header && intArith then
    (``EndToEnd.HeaderIntArithCallRefines,
      ``Closing.Input.CalleeEntryReady.intArithCallRefinesOver_linked)
  else if header then
    (``EndToEnd.HeaderContractCallRefines,
      ``Closing.Input.CalleeEntryReady.headerContractCallRefines_linked)
  else if natArith then
    (``EndToEnd.NatArithCallRefines, ``Closing.Input.CalleeEntryReady.natArithCallRefines_linked)
  else if intArith then
    (``EndToEnd.IntArithCallRefines, ``Closing.Input.CalleeEntryReady.intArithCallRefines_linked)
  else (``EndToEnd.ContractCallRefines, ``Closing.Input.CalleeEntryReady.contractCallRefines_linked)

/-- The arguments of the theorem of `claimNames header natArith` between `linked` and the
selection, at the program `program`: at the inline-closure header with the Nat arithmetic, the
base runtime, the projection identifiers and the `lean_is_scalar` layer of
`natArithCallRefinesOver_linked`, read off the statement of `EndToEnd.headerNatArith_isScalar`;
the same for `intArithCallRefinesOver_linked` with the `Int` arithmetic (`intArith`), at
the same base runtime; none otherwise. -/
def claimBaseArgs (header natArith : Bool) (program : Expr) (intArith : Bool := false) :
    MetaM (Array Expr) := do
  unless header && (natArith || intArith) do return #[]
  let isScalar := mkApp (mkConst ``EndToEnd.headerNatArith_isScalar) program
  let base := (← inferType isScalar).appArg!
  return #[base, base.appArg!, isScalar]

/-- The name of the runtime of the contract route, at the inline-closure header if `header` and
with the Nat arithmetic if `natArith` and with the `Int` arithmetic if `intArith`, and with the
calls of `Int.natAbs` if `natAbs`. -/
def runtimeText (header : Bool) (natArith : Bool := false) (intArith : Bool := false)
    (natAbs : Bool := false) : String :=
  if header && natArith then "headerNatArithRuntime"
  else if header && intArith then "headerIntArithRuntime"
  else if header then "headerContractRuntime"
  else if natAbs then "natAbsRuntime"
  else if natArith then "natArithRuntime" else if intArith then "intArithRuntime"
  else "contractRuntime"

/-- The text of the contracts of the slow paths of the Nat arithmetic of `lean.h`
(`Contract.NatArith.family`), which the claim of a body with `Nat.add` or `Nat.sub` calls
assumes. -/
def natArithText : String :=
  "the contracts of the slow paths of the Nat arithmetic of `lean.h` (`Contract.NatArith.family`, \
    among them `lean_nat_big_add`, `lean_nat_big_sub` and `lean_big_usize_to_nat`)"

/-- The text of the contracts of the slow paths of the `Int` arithmetic of `lean.h`
(`Contract.IntArith.family`), which the claim of a body with `Int.neg`, `Int.add`, `Int.sub` or
`Int.mul` calls assumes. -/
def intArithText : String :=
  "the contracts of the slow paths of the `Int` arithmetic of `lean.h` \
    (`Contract.IntArith.family`, among them `lean_int_big_neg`, `lean_int_big_add`, \
    `lean_int_big_sub`, `lean_int_big_mul` and `lean_big_int64_to_int`)"

/-- The text of the contract of the slow path of `lean_nat_abs` (`Contract.NatAbs.family`,
`lean_big_int_to_nat`), which the claim of a body with `Int.natAbs` calls assumes. -/
def natAbsText : String :=
  "the contract of the slow path of `lean_nat_abs` (`Contract.NatAbs.family`, \
    `lean_big_int_to_nat`)"

/-- The documentation of the theorem `CalleeBodyReady` of the body of `f` in the namespace `ns` on
the contract route, at the inline-closure header if `header`, with `Int.ofNat` as a call of the
lowered `lean_nat_to_int` if `natToInt`, with `Nat.add` and `Nat.sub` as calls of the lowered
`lean_nat_add` and `lean_nat_sub` if `natArith`, with `Int.neg`, `Int.add`, `Int.sub` and
`Int.mul` as calls of the lowered `lean_int_neg`, `lean_int_add`, `lean_int_sub` and
`lean_int_mul` if `intArith`, with count steps (`CalleeBodyReadyAt … true`) if `counted`, with
`Int.natAbs` as a call of the lowered `lean_nat_abs` if `natAbs`, on the witness `witness`. -/
def bodyReadyDoc (header natToInt : Bool) (ns f : Name) (witness : String)
    (natArith : Bool := false) (intArith : Bool := false) (counted : Bool := false)
    (natAbs : Bool := false) : String :=
  let natToIntText := if natToInt then ", `Int.ofNat` as a call of the Clight1 `lean_nat_to_int`"
    else ""
  let natArithCalls := if natArith then
      s!", {natArithText}, `Nat.add` and `Nat.sub` as calls of the Clight1 `lean_nat_add` and \
        `lean_nat_sub`"
    else if intArith then
      s!", {intArithText}, `Int.neg`, `Int.add`, `Int.sub` and `Int.mul` as calls of the Clight1 \
        `lean_int_neg`, `lean_int_add`, `lean_int_sub` and `lean_int_mul`"
    else ""
  let natAbsCalls := if natAbs then
      s!", {natAbsText}, `Int.natAbs` as a call of the Clight1 `lean_nat_abs`"
    else ""
  let functions := if natAbs then "Closing.Input.contractFunctionsNatAbs"
    else if natArith then "Closing.Input.contractFunctionsNat"
    else if intArith then "Closing.Input.contractFunctionsInt"
    else "Closing.Input.contractFunctionsTied"
  let profile := if header && natArith then "headerNatArith"
    else if header && intArith then "headerIntArith" else if header then "headerContract"
    else if natAbs then "natAbs" else if natArith then "natArith"
    else if intArith then "intArith" else "contract"
  let (readiness, validator) := if counted then
      ("its readiness with counts (`CalleeBodyReadyAt … true`)",
        "`BodyModule.validateAt` at `counted = true`")
    else ("its declaration (`CalleeBodyReady`)", "`BodyModule.validate`")
  s!"The body `{ns ++ `code}` of `{f}` is certified over the generated callee \
    of {readiness} at every entry world and entry heap, \
    for the runtime `EndToEnd.{runtimeText header natArith intArith natAbs} {ns ++ `program}` \
    with the contracts of the registry comparisons{natToIntText}{natArithCalls}{natAbsCalls} and \
    the top-half \
    primitives with the partial applications at the arities of the declaration \
    (`{functions}`): one kernel evaluation of {validator} under the profile \
    `BodyProfile.{profile}` on the witness `{witness}` \
    (`{if counted then "BodyModule.validateAt_sound" else "BodyModule.validate_sound"}`)."

/-- The documentation of the claim of the contract route (`claimNames`) for the declaration
`declaration` of `f` in the namespace `ns`, at the inline-closure header if `header`, with
`Int.ofNat` calls if `natToInt`, `Nat.add` or `Nat.sub` calls if `natArith` and `Int.neg`,
`Int.add`, `Int.sub` or `Int.mul` calls if `intArith`, count steps if `counted` and `Int.natAbs`
calls if `natAbs`. -/
def refinesDoc (header natToInt : Bool) (ns f declaration : Name) (natArith : Bool := false)
    (intArith : Bool := false) (counted : Bool := false) (natAbs : Bool := false) : String :=
  let included := if natToInt then ", `Int.ofNat` included" else ""
  let natIncluded := if natAbs then s!", {intArithText} and {natAbsText}"
    else if natArith then s!" and {natArithText}"
    else if intArith then s!" and {intArithText}" else ""
  let allocates := if natToInt then
      "; the call of `lean_nat_to_int` may allocate an MPZ object (`lean_big_size_t_to_int`)"
    else ""
  let natAllocates := if natAbs then
      "; the slow path of a call of `lean_nat_abs` or of the `Int` arithmetic may allocate an \
        MPZ object, and a remainder may return its first argument with one more reference"
    else if natArith then
      "; the slow path of a call of `lean_nat_add` or `lean_nat_sub` may allocate an MPZ object"
    else if intArith && counted then
      "; the slow path of a call of `lean_int_neg`, `lean_int_add`, `lean_int_sub`, \
        `lean_int_mul` or a division function may allocate an MPZ object, and a remainder may \
        return its first argument with one more reference"
    else if intArith then
      "; the slow path of a call of `lean_int_neg`, `lean_int_add`, `lean_int_sub` or \
        `lean_int_mul` may allocate an MPZ object"
    else ""
  let claim := if counted && natAbs then "CountedNatAbsCallRefines"
    else if counted && natArith then "CountedNatArithCallRefines"
    else if counted && intArith then "CountedIntArithCallRefines"
    else if counted then "CountedContractCallRefines"
    else if header && natArith then "HeaderNatArithCallRefines"
    else if header && intArith then "HeaderIntArithCallRefines"
    else if header then "HeaderContractCallRefines" else if natArith then
      "NatArithCallRefines" else if intArith then "IntArithCallRefines" else "ContractCallRefines"
  let instanceText := if counted then "`ClightCallRunAt` under `WithCounts 0` of the tie"
    else if header && natArith then "`EndToEnd.ContractCallRefinesOver` at \
      `NatArithRun.extend` of the data runtime layers over `EndToEnd.dispatcherBase`"
    else if header && intArith then "`EndToEnd.ContractCallRefinesOver` at \
      `IntArithRun.extend` of the data runtime layers over `EndToEnd.dispatcherBase`"
    else if natArith then "`EndToEnd.ContractCallRefinesOver` at \
      `NatArithRun.extend (EndToEnd.dispatcher program)`"
    else if intArith then "`EndToEnd.ContractCallRefinesOver` at \
      `IntArithRun.extend (EndToEnd.dispatcher program)`"
    else "`EndToEnd.ContractCallRefinesTied`"
  let (premise, countsText) := if counted then
      ("WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)",
        " and holds the count of every heap object in a writable count word (`CountsReady 0`)")
    else ("MpzTied (MpzGhost.withWord entry entryHeap) entry", "")
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
    the impure LCNF body `{ns ++ `code}` of the declaration `{declaration}` of \
    `{f}` with its calls closed under the contracts{included}{natIncluded} \
    (`EndToEnd.{claim}`, an instance of {instanceText}, compiler IR → C refinement under the contract scope): \
    for every entry \
    world `entry` and entry heap `entryHeap`, every terminating run of the body is a \
    `ClightCallRunAt ({premise})` of the function in \
    `clightModel {ns ++ `program} \
    (EndToEnd.{runtimeText header natArith intArith natAbs} {ns ++ `program} entry entryHeap)`: \
    a \
    `ClightCallRun` from every caller world that extends `entry` and whose memory the ghost ties \
    to the source heap of the caller (`MpzTied`){countsText} to such a \
    world{allocates}{natAllocates}. The \
    ghost's word reading is a satisfiability model of the contracts, not the runtime MPZ \
    layout (`MpzGhost.withWord`)."

end CertiLean.Tactic.Certify.ContractHeader
