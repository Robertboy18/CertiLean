/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Marked.Warm
public meta import CertiLean.Tactic.Certify.Nat.ToIntCalls

public import CertiLean.Contract.Marked.Warm
public import CertiLean.EndToEnd.Certify.ArrayClosing
public import CertiLean.EndToEnd.Certify.ReleasedModule
public import CertiLean.Tactic.Certify.Array.Header
public import CertiLean.Tactic.Certify.BoundedHeartbeats
public import CertiLean.Tactic.Certify.Calls.IntArith
public import CertiLean.Tactic.Certify.DropsInitialClaim
public import CertiLean.Tactic.Certify.Nat.AbsCalls
public import CertiLean.Tactic.Certify.Nat.ToIntCalls
public import CertiLean.Tactic.Certify.Once
public import CertiLean.Tactic.Certify.Statics

/-!
# The choice of the claim with releases of owned objects of any kind

The contract module route of `certilean` (`Tactic.Certify.ContractModule`) states a claim with drops
under a premise on the arguments when a body drops, projects or passes a parameter that is no
number. `takes` and `premiseLeft` choose the modules that take
`EndToEnd.ReleasedModuleCallRefinesOver`, whose tie is on the heap and holds at the reached
memories with no premise on the arguments, and `arguments` builds the arguments of its theorem
before `callees`. When the other claims take the module, this one goes beside them (`beside`,
`f.certified.released`), and `f.certified.refines_reached` is its corollary. Nothing is proved here: the kernel checks the theorem at those arguments.
-/

public meta section

namespace CertiLean.Tactic.Certify.ReleasedRoute

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The functions whose contracts the runtime of the claim lacks: `Int.ofNat`, `Int.natAbs`, the
table of the exported `Nat` runtime functions and the object tag. -/
private def otherCalls : List Name :=
  Calls.natToIntNames ++ Calls.natAbsNames ++
    Source.Model.NatCallOp.all.map Source.Model.NatCallOp.name ++ [``getObjTagNat]

/-- Whether the claim may take the module of the declarations `declarations` of `evaluation`: every
declaration has a body that passes `ContractLine.checkCountedWith true [] []`, one of them has a
decrement that is not persistent, and no body reads a closed term or a ground static or calls a
function of `otherCalls` or a kind of the `Int` arithmetic of `lean.h`. -/
def takes (evaluation : Evaluation) (declarations : List (Decl .impure)) : Bool :=
  let names := declarations.map (·.name)
  (declarations.all fun declaration => match declaration.value with
    | .code body =>
      ContractLine.checkCountedWith true [] [] body &&
        !(Module.codeCalls body).any otherCalls.contains &&
        !(EmitC.IntArithClight.Kind.all.any fun kind => Calls.callsIntArith kind body) &&
        (Once.codeReads evaluation.functions body).isEmpty &&
        (Statics.staticReads evaluation.functions body).all fun entry => names.contains entry.1
    | .extern _ => false) &&
  declarations.any fun declaration => match declaration.value with
    | .code body => !ContractLine.checkCounted [] [] body
    | .extern _ => false

/-- Whether the other claims of the route with drops do not take the module of the declarations
`declarations` or leave a premise on the arguments of `f`, the first of them, that values of the
source types of its parameters do not meet. At the
reads of the `Array` table (`arrays`) the module passes the marking `closingMarks` and the premise
is met by `bigArgumentsTypedAt`, otherwise it passes `countedBigLetsModule` with
`bigArgumentsTyped`, or `deepSetsModule` with `deepArgumentsTyped`. -/
def premiseLeft (declarations : List (Decl .impure)) (arrays : Bool) : MetaM Bool := do
  let some first := declarations.head? | return false
  let types := (← DropsInitialClaim.sourceTypes? first.name first.params).getD []
  let bigNames := bigResultNames declarations
  let (taken, met) :=
    if arrays then
      let marks := marksOf (closingMarks declarations)
      (closedMarks declarations marks && declarations.all fun declaration =>
        match declaration.value with
          | .code code =>
            immediateBigLets declarations (countedDecIds code ++ countedCallIdsAt marks code) code
          | .extern _ => true,
        bigArgumentsTypedAt declarations marks first.name types)
    else if countedBigLetsModule declarations bigNames then
      (true, bigArgumentsTyped declarations first.name types)
    else
      let sets := deepSetsOf declarations bigNames
      (deepSetsModule declarations sets bigNames,
        deepArgumentsTyped declarations sets.deep first.name types)
  return !(taken && met)

/-- The claim at the inline-closure header (`header`) or at the LP64 header, and its theorem. -/
def claimNames (header : Bool) : Name × Name :=
  (if header then ``HeaderReleasedModuleCallRefines else ``ReleasedModuleCallRefines,
    ``Closing.Input.CalleeEntryReady.releasedModuleCallRefinesOver_linked)

/-- A proof of the next premise `flag = true → p` of `theoremType` after `arguments`, for the
literal flag `on`: by `proof?` at `p` when it is set, with no proof of `p` otherwise. -/
def conditional (theoremType : Expr) (arguments : Array Expr) (on : Bool)
    (proof? : Expr → TermElabM Expr) : TermElabM Expr := do
  let .forallE _ type _ _ ← Meta.instantiateForall theoremType arguments
    | throwError "unexpected statement {theoremType}"
  let .forallE name flag body info := type | throwError "unexpected premise {type}"
  if on then return .lam name flag (← proof? body) info
  withLocalDecl name info flag fun h => do
    mkLambdaFVars #[h] (mkApp2 (mkConst ``False.elim [.zero]) (body.instantiate1 h)
      (mkApp (mkConst ``Bool.false_ne_true) h))

/-- The arguments of `Closing.Input.CalleeEntryReady.releasedModuleCallRefinesOver_linked` before
`callees`, at `drops = true` and `tails`: the input, its readiness, the members and the links with
their proof (`front`), the base runtime with its `lean_is_scalar` layer and projection identifiers
(`base`, in the order of `ContractModule.baseArgs`), the selections with their slices
(`selections`), the distinct definition names `nodup`, and the premises on the `Array` table, which
are asked at `arrays = true` only: `unlinked`, the externals of the table and the premises that the
kernel decides. -/
def arguments (front base selections : Array Expr) (nodup linksE : Expr) (arrays tails : Bool)
    (externals? : Option (TermElabM Expr)) : TermElabM (Array Expr) := do
  let #[runtime, ids, isScalar] := base | throwError "unexpected base runtime"
  let type ← inferType (mkConst (claimNames false).2)
  let mut arguments := front ++ #[runtime, isScalar, ids] ++ selections ++ #[nodup, toExpr arrays]
  let decided (p : Expr) : TermElabM Expr := mkDecideProof p
  let unlinked (_ : Expr) : TermElabM Expr := do
    let notLinked := mkApp (mkConst ``Closing.Input.notLinked_of_all) linksE
    return mkApp notLinked (← mkDecideProof (← whnf (← inferType notLinked)).bindingDomain!)
  let externals (_ : Expr) : TermElabM Expr := do
    let some build := externals? | throwError "array: no proof of the externals"
    build
  let changes (_ : Expr) : TermElabM Expr :=
    return mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
  for proof in [unlinked, externals, changes, decided] do
    arguments := arguments.push (← conditional type arguments arrays proof)
  let .forallE _ notExtern _ _ ← Meta.instantiateForall type arguments
    | throwError "unexpected statement {type}"
  arguments := arguments.push (← mkDecideProof notExtern)
  arguments := arguments.push (← conditional type arguments arrays decided)
  return arguments ++ #[mkConst ``Bool.true, toExpr tails]

/-- The documentation of the claim of the declaration `declaration` of `f` in the namespace `ns`, at
the inline-closure header if `header` and over the calls of the `Array` table if `arrays`. -/
def refinesDoc (header arrays : Bool) (ns f declaration : Name) : String :=
  let table := if arrays then " with the calls of the `Array` table" else ""
  let reads := if arrays then "; and it has the read tie of the array, string and thunk objects \
    (`ArrayCall.ReadTie`)" else ""
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with the calls of the \
    module of `{f}` and its callees closed, in the source model{table}, under the contracts of the \
    registry comparisons and of the Nat arithmetic of `lean.h` \
    (`{(claimNames header).1.replacePrefix `CertiLean .anonymous}`, an instance of \
    `EndToEnd.ReleasedModuleCallRefinesOver`): every terminating run of the body from arguments of \
    the parameter types is a run of the function at the headed ghost of `MpzGhost.withMalloc`. The \
    bodies release owned objects of any kind: the premise is on the caller's memory, not on the \
    arguments. It has the counts (`WithCounts 0`), the tie of the ghost (`MpzTied`), and \
    {DropsInitialClaim.releasedTieText} (`ReleasedTie`){reads}."

/-- `f.certified.refines` as the claim `f.certified.released`, when the other claims of the route
fail after it: its name with the kernel's heartbeats. -/
def addRefines (hooks : Module.Hooks) (f : Name) : TermElabM (Name × Nat) := do
  let ns := certileanNamespace (← getEnv) f
  let released := ns ++ `released
  let refines := ns ++ `refines
  return (refines, ← hooks.addTheorem refines (← getConstInfo released).type (mkConst released)
    s!"The claim `{released}` of the contract module route with releases of owned objects of any \
      kind: the route has no other claim of `{f}`.")

/-- The claims of the module with the certificates `ns`: those of `released`, the pass with releases
of owned objects of any kind, then those of `others`, the other claims of the route. `others` runs
also after `released`, so no claim of the route is lost; its flag drops its claim at the reached
memories, and is set only when `released` added `ns ++ refines_reached`. `released` gets at most half
of the heartbeats that are left, when there is a limit, so that `others` keeps the rest. When
`released` throws, also at a limit of heartbeats or recursion, the state is that before it
(`attempt?`) and `others` runs alone; an interrupt propagates. When `others` fails after
`released`, also at such a limit, the state is that after `released`, and `refines` adds the claim
`ns ++ refines` from the one of the releases; under a limit, a sixteenth of the heartbeats left
after `released` is kept for it. -/
def beside (ns : Name) (released : TermElabM (Array (Name × Nat)))
    (others : Bool → TermElabM (Except String (Array (Name × Nat))))
    (refines : TermElabM (Name × Nat)) : TermElabM (Except String (Array (Name × Nat))) := do
  let now ← IO.getNumHeartbeats
  let costs? ← attempt? (withTheReader Core.Context (boundedHeartbeats now (· / 2)) released)
    (claimFails (ns ++ `released) ·)
  let some costs := costs? | return ← others false
  let now ← IO.getNumHeartbeats
  let rest := withTheReader Core.Context (boundedHeartbeats now fun left => left - left / 16)
    (others ((← getEnv).contains (ns ++ `refines_reached)))
  match ← attemptOr rest fun error => return .error (← error.toMessageData.toString) with
  | .ok more => return .ok (costs ++ more)
  | .error reason =>
    noteDropped (ns.str "contract module route beside the releases") reason
    return .ok (costs.push (← refines))

/-- Why the route states no total for the claim `refinesName` when its head is one of
`claimNames`; `none` for another claim. -/
def totalReason? (env : Environment) (refinesName : Name) : Option String := do
  let info ← env.find? refinesName
  let head ← info.type.getForallBody.getAppFn.constName?
  guard ([(claimNames true).1, (claimNames false).1].contains head)
  return s!"the contract module route with releases of owned objects states no total; {refinesName} \
    holds under the counts, the contracts of the registry comparisons and of the Nat arithmetic \
    and the tie of the released objects (`{head.replacePrefix `CertiLean .anonymous}`)"

end CertiLean.Tactic.Certify.ReleasedRoute
