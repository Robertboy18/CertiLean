/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Verdict.Routes
public import CertiLean.Tactic.Certify.Verdict.Steps

/-!
# The state of the certification decision between its phases

`certifyRecordedCostingWithRoots` (`Tactic.Certify.Verdict`) runs its phases in order. Each phase reads what
the phases before it settled, one structure for each stage: the request (`Frame`), the kernel evaluation with
the rejections kept before it (`Evaluated`, `Kept`), the selected body (`Selected`) and the constants of
`f.certified` that the claims are about (`Stated`). `Progress` has what a phase may still change: the costs
and the claims stated so far. `Attempts`, `BodyReady` and `Totals` are the results of single phases. It is
meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- The request of the decision and the routes that may take the body. -/
structure Frame where
  /-- The nodes of the body and the costs of the finished steps. -/
  spent : IO.Ref (Nat × Array StepCost)
  /-- The declaration. -/
  f : Name
  /-- The namespace `f.certified`. -/
  ns : Name
  /-- The recording of `f`. -/
  recording : Recording
  /-- The constant `f.certified.record`. -/
  recordE : Expr
  /-- Whether the object-tag route is asked for (one `Option UInt32` parameter). -/
  object : Bool
  /-- Whether the configuration is the one with the inline closure. -/
  inline : Bool
  /-- The name of the configuration. -/
  configName : Name
  /-- The compiled evaluation of the recording. -/
  compiled : Except Evaluation.Error Evaluation
  /-- The routes that may take the body. -/
  flags : RouteFlags
  /-- The candidate of the wrapper route, also in the place of the callee of a wrapper. -/
  wrapperCandidate? : Option Wrapper.Candidate
  /-- The position of `f` when the call route may take it. -/
  candidate? : Evaluation → MetaM (Option Nat)
  /-- The position of `f` when the call route may give its total. -/
  totalCandidate? : Evaluation → MetaM (Option Nat)
  /-- Whether the line route may take the body. -/
  lineAllowed : Evaluation → MetaM Bool
  /-- The tactic that closes residuals. -/
  closeResidual? : Option (MVarId → TermElabM Bool)
  /-- Why `f` has no total, when it can have none. -/
  noTotal? : Option String
  /-- The constructor counts of the source types of the parameters. -/
  counts : List (Option Nat)
  /-- The members that the contract module route must certify too. -/
  memberRoots : List Name
  /-- Whether the last routes for object `cases` run. -/
  runCases : Bool
  /-- Set when one of those routes may take the body and `runCases` does not hold. -/
  runCasesSeen : IO.Ref Bool
  /-- The last pass of the decision, when this is one. -/
  last? : Option Last
  /-- The last passes that may take the body. -/
  seen? : Option Last.Seen
  /-- The rejection of the call route when the line route takes the body after it. -/
  callsFailure : IO.Ref (Option Rejection)

/-- Record the cost of a finished step. -/
def Frame.push (frame : Frame) (cost : StepCost) : DecisionM Unit :=
  frame.spent.modify fun (nodes, costs) => (nodes, costs.push cost)

/-- Whether this is the last pass of the counted route with closure applications. -/
def Frame.applies (frame : Frame) : Bool :=
  frame.last? == some .applied

/-- The rejections before K that the body keeps when the routes after K decline it, one for each route that
may still take it. -/
structure Kept where
  /-- For the once route: the holes that the once reads leave, or the first read. -/
  onceRejection? : Option String
  /-- For the contract module route. -/
  contractModuleRejection? : Option String
  /-- For the call route. -/
  holeRejection? : Option String
  /-- Why the search leaves the holes of the body to the contract or array route. -/
  leftHoleReason? : Option String
  /-- For the joined module route. -/
  joinedRejection? : Option String
  /-- For the warm module route. -/
  warmRejection? : Option String
  /-- For the tagged call route. -/
  taggedRejection? : Option String
  /-- The selection that the warm or joined module route tries after the call route. -/
  warmSelection? : Option BodySelection
  /-- The rejection of the call route that the body then keeps. -/
  warmFailure : IO.Ref (Option Rejection)

/-- After K: the evaluation with the constants of `f.certified` about it. -/
structure Evaluated extends Frame, Kept where
  /-- The evaluation. -/
  evaluation : Evaluation
  /-- Whether the header is taken without the declarations that the unit defines. -/
  filtered : Bool
  /-- The evaluation with its identifiers given by their digits. -/
  evaluationBits : Expr
  /-- `evaluationE = evaluationBits`. -/
  evaluationBits_eq : Expr
  /-- The constant `evaluation`. -/
  evaluationE : Expr
  /-- The name of the theorem `valid`. -/
  validName : Name
  /-- The name of the theorem `checks`. -/
  checksName : Name

/-- After S: the selected body, with its input and readiness. -/
structure Selected extends Evaluated, BodySelection where
  /-- The impure LCNF declaration of `f`. -/
  declaration : Decl .impure
  /-- The parameters of the declaration. -/
  parameters : List (Param .impure)
  /-- The join route without steps. -/
  joins : Bool
  /-- The join route with steps. -/
  joinSteps : Bool
  /-- The join route with call `let`s. -/
  joinCalls : Bool
  /-- The join route with object `cases` on parameters. -/
  joinShaped : Bool
  /-- That route with calls. -/
  joinShapedCalls : Bool
  /-- The constant `input`. -/
  inputE : Expr
  /-- The name of the theorem `ready`. -/
  readyName : Name
  /-- The scalar fragment as an expression. -/
  fragmentE : Expr
  /-- The object fragment as an expression. -/
  objectFragmentE : Expr

/-- After I: the constants that the claims are about, and the header targets of the body. -/
structure Stated extends Selected where
  /-- The constant `program`. -/
  programE : Expr
  /-- The constant `function`. -/
  functionE : Expr
  /-- The constant `declaration`, or `params` on the scalar and object fragments. -/
  paramsE : Expr
  /-- The constant `code`. -/
  codeE : Expr
  /-- The parameters as a projection of the input. -/
  params : Expr
  /-- The body as a projection of the input. -/
  body : Expr
  /-- The functions of `lean.h` with a header row that the body calls. -/
  headers : List Calls.HeaderNode
  /-- The name of their links. -/
  linksName : Name
  /-- The links as a literal. -/
  linksE : Expr
  /-- The proof that each link is one of its row. -/
  linkedE : Expr
  /-- The names of the header targets. -/
  headerNames : Array (Option Name)
  /-- The header targets over a program, a function map and the distinct definition names. -/
  headerTargets : Expr → Expr → Expr → List Expr
  /-- The links with their proof, when there are any. -/
  links? : Option (Expr × Expr)
  /-- The name of the claim `refines`. -/
  refinesName : Name
  /-- The name of the claim `returns`. -/
  returnsName : Name
  /-- The name of the claim `total`. -/
  totalName : Name

/-- The hooks of the module routes. -/
def hooks : Module.Hooks :=
  ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩

/-- The context of the module routes at the members `members`, with the header targets and the links of the
C file. -/
def Stated.moduleContext (stated : Stated) (members : List Nat) : Module.Context :=
  { f := stated.f, evaluation := stated.evaluation, members, recordE := stated.recordE
    sectionContext? := some stated.sectionContext
    evaluationE := stated.evaluationE, validE := mkConst stated.validName
    checksE := mkConst stated.checksName, evaluationBits := stated.evaluationBits
    evaluationBitsEq := stated.evaluationBits_eq, headerNames := stated.headerNames
    headerTargets := stated.headerTargets, links? := stated.links? }

/-- What the phases after K change: the costs, and the claims stated so far. -/
structure Progress where
  /-- The heartbeats of the kernel for each theorem. -/
  kernelHeartbeats : Array (String × Nat)
  /-- The start of the running step. -/
  mark : Mark
  /-- Whether `refines` is a claim under the contract scope. -/
  contractRoute : Bool := false
  /-- Whether `refines` is a claim with calls of a runtime table. -/
  arrayRoute : Bool := false
  /-- The ground statics of the ground route. -/
  groundStatics? : Option (Expr × Array (Name × String) × Option Statics.HeaderCalls) := none
  /-- The closed terms that the once route reads, the kernel cost of its claim, the outcome of its cold claim,
  its ground statics with whether one has a scalar type, and whether the claim is counted. -/
  onceRead? : Option (List Name × KernelCost × Once.ColdOutcome × Option (Name × Bool) × Bool) := none
  /-- The claim `returns`. -/
  returns? : Option Name := none
  /-- Why a claim about the returned value is missing. -/
  returnsReason? : Option String := none
  /-- The kernel cost of `returns`. -/
  returnsKernel : KernelCost := {}
  /-- The claim `total`. -/
  total? : Option Name := none
  /-- Why there is no total. -/
  totalReason? : Option String := none
  /-- The scope of the total. -/
  totalScope? : Option TotalScope := none
  /-- The kernel cost of the total. -/
  totalKernel : KernelCost := {}
  /-- The claim selected in addition to `refines`: the typed claim of the contract shaped
  or object join route, or the ground claim after caller allocations. -/
  routeTyped? : Option Name := none
  /-- Why the ground route states no claim at the initial memory. -/
  groundFallback? : Option String := none
  /-- Whether the joined module route states `refines`. -/
  joinedTaken : Bool := false

/-- The routes with a claim of their own that take the body. -/
structure Attempts where
  /-- The theorems of the module, self tail, warm or counted read route. -/
  moduleCosts? : Option (Array (Name × Nat))
  /-- The theorems of the contract module route, or why it fails. -/
  contractModuleAttempt? : Option (Except String (Array (Name × Nat)))
  /-- The counted route. -/
  counted? : Option Counted.Outcome
  /-- The run-check or tagged call route. -/
  run? : Option RunCheck.Outcome
  /-- The covered routes. -/
  covered? : Option CoveredRoute.Outcome
  /-- The shaped or wrapper route. -/
  shaped? : Option Shaped.Outcome
  /-- The array module route: its theorems, whether it is counted, a note, and whether it reads statics. -/
  arrayModuleCosts? : Option (Array (Name × Nat) × Bool × String × Bool)

/-- The certificate of a body of the callee or line route, with the choices of the route that gave it. -/
structure BodyReady where
  /-- The kernel cost of the certificate. -/
  kernel : KernelCost
  /-- The readiness at the entry of the function. -/
  entryReadyE : Expr
  /-- The generated callee body. -/
  calleeBodyE : Expr
  /-- The proof that the definition names of the program are distinct. -/
  namesNodupE : Expr
  /-- The links and the selection of the contract route. -/
  contractSlices? : Option (Expr × Array Expr)
  /-- Whether the contract route calls `lean_nat_to_int`. -/
  contractNatToInt : Bool
  /-- Whether it calls the `Nat` arithmetic of `lean.h`. -/
  contractNatArith : Bool
  /-- Whether it calls the `Int` arithmetic of `lean.h`. -/
  contractIntArith : Bool
  /-- Whether it takes the body with count steps. -/
  contractCounted : Bool
  /-- Whether it calls `lean_nat_abs`. -/
  contractNatAbs : Bool
  /-- Whether it takes the body with its own body check. -/
  contractCovered : Bool
  /-- The once cells of the contract route and the closed terms read. -/
  contractCells? : Option (Expr × List Once.Read)
  /-- Why a shaped body of the contract route has no total. -/
  contractWarmReason? : Option String
  /-- The externals of the array route. -/
  arrayExternals? : Option Expr
  /-- The runtime table of the body with its checked definitions. -/
  tableProof? : Option (TableRoute × Expr)
  /-- Whether the claim of the array route is counted. -/
  arrayCounted : Bool
  /-- The links, selection and externals of the contract route with the `Array` table. -/
  contractArray? : Option (Expr × Array Expr × Expr)

/-- The claims about the returned value that follow the total. -/
structure Totals where
  /-- The theorems of the call route. -/
  callTheorems : Array Name
  /-- The claim `returnsValue`. -/
  returnsValue? : Option Name
  /-- The claim `returnsAtCalls`. -/
  returnsAtCalls? : Option Name

end CertiLean.Tactic.Certify.Verdict
