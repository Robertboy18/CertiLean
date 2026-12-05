/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Runtime.Contract.Header
import LeanCodegen.Tactic.Codegen.Module

/-!
# The contract route at the inline-closure header, in `certify_codegen`

A body that projects or unboxes an object (`Module.projects`) and calls a comparison of the
contract registry is a candidate of the contract route at the inline-closure header
(`ContractHeader.candidate`, decided on the evaluation under `Config.lp64`): `certify_codegen`
evaluates it under `Config.lp64InlineClosure`, searches the body under the profile
`BodyProfile.headerContract` at the runtime `EndToEnd.headerContractRuntime`
(`ContractHeader.runtimeProfile`), and states `EndToEnd.HeaderContractCallRefines` from
`Closing.Input.CalleeEntryReady.headerContractCallRefines_linked`. A candidate that the route does
not take is decided again under `Config.lp64`, as a candidate of the shaped route is.
-/

namespace LeanCodegen.Tactic.Codegen.ContractHeader

open Lean Meta
open Lean.Compiler.LCNF
open LeanCodegen.EndToEnd
open LeanCodegen.CompCert.V318.Concrete.Runtime

/-- Whether a body calls a comparison of the contract registry (`CallResultType.contractNames`),
or another constant with its C function (`Source.canonical`), in a `let` of its spine or of an arm
of one of its `cases` blocks. -/
partial def callsContract : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value with
        | .fap name _ => CallResultType.contractNames.contains (Source.canonical name)
        | _ => false) || callsContract next
  | .cases cases => cases.alts.any fun alternative => callsContract alternative.getCode
  | _ => false

/-- Whether the body of `f` in the evaluation under `Config.lp64` (`lp64Compiled?`) is a candidate
of the contract route at the inline-closure header: it passes `ContractLine.check`, projects or
unboxes an object (`Module.projects`), whose facts `BodyProfile.contract` lacks, and calls a
comparison of the contract registry (`callsContract`). `ContractLine.check []` excludes no name:
the contract route holds at every list of excluded names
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

/-- The runtime and the profile of the contract route over the input `input`, whose program is
`program`: at the inline-closure header (`header`, for an input evaluated with it),
`EndToEnd.headerContractRuntime program entry entryHeap` and
`BodyProfile.headerContract input rfl globals entry entryHeap`, and otherwise
`EndToEnd.contractRuntime program entry entryHeap` and
`BodyProfile.contract program globals entry entryHeap`. -/
def runtimeProfile (header : Bool) (input program globals entry entryHeap : Expr) : Expr × Expr :=
  if header then
    (mkApp3 (mkConst ``EndToEnd.headerContractRuntime) program entry entryHeap,
      mkAppN (mkConst ``BodyProfile.headerContract)
        #[input, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true),
          globals, entry, entryHeap])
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
def runtimeProfileOf (header : Bool) (input program globals entry entryHeap : Expr) :
    MetaM (Expr × Expr) := do
  let (runtime, profile) := runtimeProfile header input program globals entry entryHeap
  if header then return (runtime, profile)
  return (runtime, ← Module.profileAtInput input profile)

/-- The claim of the contract route and the theorem that states it: at the inline-closure header
(`header`), `EndToEnd.HeaderContractCallRefines` and
`Closing.Input.CalleeEntryReady.headerContractCallRefines_linked`, and otherwise
`EndToEnd.ContractCallRefines` and `Closing.Input.CalleeEntryReady.contractCallRefines_linked`. -/
def claimNames (header : Bool) : Name × Name :=
  if header then
    (``EndToEnd.HeaderContractCallRefines,
      ``Closing.Input.CalleeEntryReady.headerContractCallRefines_linked)
  else (``EndToEnd.ContractCallRefines, ``Closing.Input.CalleeEntryReady.contractCallRefines_linked)

/-- The name of the runtime of the contract route, at the inline-closure header if `header`. -/
def runtimeText (header : Bool) : String :=
  if header then "headerContractRuntime" else "contractRuntime"

/-- The documentation of the theorem `CalleeBodyReady` of the body of `f` in the namespace `ns` on
the contract route, at the inline-closure header if `header`, with `Int.ofNat` as a call of the
lowered `lean_nat_to_int` if `natToInt`, on the witness `witness`. -/
def bodyReadyDoc (header natToInt : Bool) (ns f : Name) (witness : String) : String :=
  let natToIntText := if natToInt then ", `Int.ofNat` as a call of the Clight1 `lean_nat_to_int`"
    else ""
  s!"The body `{ns ++ `code}` of `{f}` is certified over the generated callee \
    of its declaration (`CalleeBodyReady`) at every entry world and entry heap, \
    for the runtime `EndToEnd.{runtimeText header} {ns ++ `program}` with the \
    contracts of the registry comparisons{natToIntText} and the top-half primitives with the \
    partial applications at the arities of the declaration \
    (`Closing.Input.contractFunctionsTied`): one kernel evaluation of `BodyModule.validate` \
    under the profile `BodyProfile.{if header then "headerContract" else "contract"}` on the \
    witness `{witness}` (`BodyModule.validate_sound`)."

/-- The documentation of the claim of the contract route (`claimNames`) for the declaration
`declaration` of `f` in the namespace `ns`, at the inline-closure header if `header`, with
`Int.ofNat` calls if `natToInt`. -/
def refinesDoc (header natToInt : Bool) (ns f declaration : Name) : String :=
  let included := if natToInt then ", `Int.ofNat` included" else ""
  let allocates := if natToInt then
      "; the call of `lean_nat_to_int` may allocate an MPZ object (`lean_big_size_t_to_int`)"
    else ""
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines \
    the impure LCNF body `{ns ++ `code}` of the declaration `{declaration}` of \
    `{f}` with its calls closed under the contracts{included} \
    (`EndToEnd.{if header then "Header" else ""}ContractCallRefines`, an instance of \
    `EndToEnd.ContractCallRefinesTied`, level 1 under the contract scope): for every entry \
    world `entry` and entry heap `entryHeap`, every terminating run of the body is a \
    `ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of the function in \
    `clightModel {ns ++ `program} \
    (EndToEnd.{runtimeText header} {ns ++ `program} entry entryHeap)`: a `ClightCallRun` \
    from every caller world that extends `entry` and whose memory the ghost ties to the \
    source heap of the caller (`MpzTied`) to such a world{allocates}. The \
    ghost's word reading is a satisfiability model of the contracts, not the runtime MPZ \
    layout (`MpzGhost.withWord`)."

end LeanCodegen.Tactic.Codegen.ContractHeader
