/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Closing.ShapedModule

/-!
# The module route of `certify_codegen`

A body of the line route (`Closing.Input.LineCalleeReady`) that calls other functions of the C file
is certified with those functions as one module. Its members are the definition of `f` and the
definitions it reaches by the full applications of their impure bodies (`members?`). For each member `g` other than `f` the route
adds its input `f.codegen.callee.g.input` and its readiness `f.codegen.callee.g.ready` for the line
route. Each member's body, `f`'s included, is then certified by one kernel evaluation of
`BodyModule.validate` (`BodyModule.validate_sound`). This uses the module's declarations, its
function map `Closing.moduleFunctions`, a call table with one target per member, and the member's
generated callee: `f.codegen.body_ready` for `f`, and `f.codegen.callee.g.body_ready` for `g`.
`f.codegen.refines`, stated as `ModuleCallRefines` over the module's declarations, then comes from
`Closing.moduleCallRefines`, with the members' `ReadyCallee`s from
`Closing.Input.LineCalleeReady.readyCallee`. When the bodies call functions of `lean.h` with rows
of the header table (`Calls.lineHeaders`), the function map is `Closing.moduleLinkedFunctions` over
their links `f.codegen.links`, the call table has one target per link after the members', and
`f.codegen.refines` comes from `Closing.moduleCallRefines_linked`. For a body of the shaped route
with calls (`Tactic.Codegen.Shaped`), `shapedMembers` adds the members other than `f`, evaluated
with the inline-closure header, with their bodies certified under the profile
`BodyProfile.header`, for `Closing.Input.shapedModuleCallRefines_of_validateShaped`.
-/

namespace LeanCodegen.Tactic.Codegen.Module

open Lean Meta Elab
open Lean.Compiler.LCNF
open LeanCodegen.EndToEnd
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete.Runtime

/-- The names of the declarations that the full applications (`fap`) with arguments of an impure
LCNF body call, in order, with repetitions. A full application with no arguments reads a
constant, whose global the C file initializes, and calls no function. -/
partial def codeCalls : Code .impure → List Name
  | .let declaration next =>
      (match declaration.value with
        | .fap name arguments => if arguments.isEmpty then [] else [name]
        | _ => []) ++ codeCalls next
  | .fun declaration next _ | .jp declaration next => codeCalls declaration.value ++ codeCalls next
  | .cases cases => cases.alts.toList.flatMap fun alternative => codeCalls alternative.getCode
  | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _ | .setTag _ _ next _
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .del _ next _ => codeCalls next
  | .jmp .. | .return _ | .unreach _ => []

/-- The `let`s of the partial applications (`pap`) of an impure LCNF body, in order
(`Counted.certify?` states its claims with the partial applications at the arities of their
functions, and `Counted.papRejection?` says why it does not take one). -/
partial def codePartialApplications : Code .impure → List (LetDecl .impure)
  | .let declaration next =>
      (match declaration.value with
        | .pap .. => [declaration]
        | _ => []) ++ codePartialApplications next
  | .fun declaration next _ | .jp declaration next =>
      codePartialApplications declaration.value ++ codePartialApplications next
  | .cases cases =>
      cases.alts.toList.flatMap fun alternative => codePartialApplications alternative.getCode
  | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _ | .setTag _ _ next _
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .del _ next _ => codePartialApplications next
  | .jmp .. | .return _ | .unreach _ => []

/-- The positions in `evaluation` of the definitions other than `index` that the body of the
definition `index` partially applies (`codePartialApplications`), in order, without repetitions.
Partial applications of names that are not definitions of the evaluation give none. -/
def papTargets (evaluation : Evaluation) (index : Nat) : List Nat :=
  let names := evaluation.definitions.map (·.declaration.name)
  match evaluation.definitions[index]? with
  | some definition => match definition.declaration.value with
    | .code code =>
        ((codePartialApplications code).filterMap fun declaration => match declaration.value with
          | .pap name _ => names.findIdx? (· == name)
          | _ => none).eraseDups |>.filter (· != index)
    | .extern _ => []
  | none => []

/-- The positions in `evaluation` of the definitions that the bodies of the members `members`
partially apply (`papTargets`) and that are not members, in order, without repetitions: the
functions whose arities the counted route on the module route adds to those of the members. -/
def memberPapTargets (evaluation : Evaluation) (members : List Nat) : List Nat :=
  (members.flatMap (papTargets evaluation)).eraseDups.filter (!members.contains ·)

/-- The positions in `evaluation` of the members of the module route for its definition `index`:
`index` first, then the other definitions it reaches by the full applications of the impure
bodies (`codeCalls`), in the order of a breadth-first search. Calls of names that are not
definitions of the evaluation are not followed. `none` when `index` reaches no other definition,
unless `alone` holds: then `[index]`, the module of the definition alone (the counted route at the
inline-closure header, `Counted.takesCalls`). -/
def members? (evaluation : Evaluation) (index : Nat) (alone : Bool := false) :
    Option (List Nat) := Id.run do
  let names := evaluation.definitions.map (·.declaration.name)
  let mut reached : Array Nat := #[index]
  let mut pending : List Nat := [index]
  for _ in [0:evaluation.definitions.length] do
    let i :: rest := pending | break
    pending := rest
    let some definition := evaluation.definitions[i]? | continue
    let .code code := definition.declaration.value | continue
    for name in codeCalls code do
      if let some j := names.findIdx? (· == name) then
        unless reached.contains j do
          reached := reached.push j
          pending := pending ++ [j]
  if reached.size ≤ 1 && !alone then none else some reached.toList

/-- The call targets and bodies of the module route for the definition `index` of `evaluation`:
the names of its members (`members?`), in their order, and the impure bodies of its members other
than `index`; `none` when `index` reaches no other definition, unless `alone` holds (`members?`).
-/
def memberBodies? (evaluation : Evaluation) (index : Nat) (alone : Bool := false) :
    Option (Array (Option Name) × List (Code .impure)) :=
  (members? evaluation index alone).map fun members =>
    let definitions := members.filterMap (evaluation.definitions[·]?)
    (definitions.toArray.map (some ·.declaration.name),
      members.tail.filterMap fun i => match evaluation.definitions[i]? with
        | some definition => match definition.declaration.value with
          | .code code => some code
          | .extern _ => none
        | none => none)

/-- Whether the witness search of the body validator without node checks (`Body.search` with
`checkNodes := false`) at `counted`, with the call targets `targetNames`, leaves no hole in any of
the impure bodies `bodies`. At `counted = true` a partial application is a `pap` node, not a hole
(`BodyProfile.checkPap` holds at `counted = true` only): the counted route's search
(`Counted.takesCalls`). -/
def holeFreeAt (counted : Bool) (targetNames : Array (Option Name)) (bodies : List (Code .impure)) :
    MetaM Bool :=
  let unused := mkConst ``Unit.unit
  let context : Body.SearchContext :=
    { profile := unused, module := unused, P := unused, callee := unused, targetNames,
      checkNodes := false, counted }
  bodies.allM fun code => do
    let .ok codeE := Quote.quoteCode code | return false
    let (witness, _) ← (Body.search context codeE).run #[]
    return (witness.holes code).isEmpty

/-- Whether the witness search of the body validator without node checks (`Body.search` with
`checkNodes := false`), with the call targets `targetNames`, leaves no hole in any of the impure
bodies `bodies`: `holeFreeAt false`. -/
def holeFree (targetNames : Array (Option Name)) (bodies : List (Code .impure)) : MetaM Bool :=
  holeFreeAt false targetNames bodies

/-- Whether every increment and decrement of an impure LCNF body is persistent (`inc x n c true`,
`dec x n c true k`): the body validator certifies no other. -/
partial def persistentCounts : Code .impure → Bool
  | .let _ next | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _
  | .setTag _ _ next _ | .del _ next _ => persistentCounts next
  | .fun declaration next _ | .jp declaration next =>
      persistentCounts declaration.value && persistentCounts next
  | .cases cases => cases.alts.all fun alternative => persistentCounts alternative.getCode
  | .inc _ _ _ persistent next _ | .dec _ _ _ persistent _ next _ =>
      persistent && persistentCounts next
  | .jmp .. | .return _ | .unreach _ => true

/-- Whether an impure LCNF body has a `let` of an object projection (`oproj`) or of an unboxing
(`unbox`), through its `let`, `oset`, `uset`, `sset`, `setTag`, `del`, `inc`, `dec`, `fun`, `jp`
and `cases` nodes: the check of these values asks the facts of the generated-main projection
helpers (`BodyProfile.checkValue`), which `BodyProfile.header` has and `BodyProfile.dispatcher`
lacks. -/
partial def projects : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value with
        | .oproj .. | .unbox .. => true
        | _ => false) || projects next
  | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _ | .setTag _ _ next _
  | .del _ next _ | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => projects next
  | .fun declaration next _ | .jp declaration next => projects declaration.value || projects next
  | .cases cases => cases.alts.any fun alternative => projects alternative.getCode
  | .jmp .. | .return _ | .unreach _ => false

/-- Whether the module route may take the calls of the impure body `code` of the definition `index`
of `evaluation`: `index` reaches another definition (`memberBodies?`), every increment and
decrement of `code` and of the bodies of the other members is persistent (`persistentCounts`), and
the search of `holeFree` with one call target per member and the call targets `headerNames` after
them leaves no hole in these bodies. -/
def takesCalls (evaluation : Evaluation) (index : Nat) (code : Code .impure)
    (headerNames : Array (Option Name) := #[]) : MetaM Bool := do
  let some (targetNames, bodies) := memberBodies? evaluation index | return false
  if !(code :: bodies).all persistentCounts then return false
  holeFree (targetNames ++ headerNames) (code :: bodies)

/-- How the route adds declarations: a definition, and a theorem with the kernel's heartbeats for
it, in thousands. -/
structure Hooks where
  /-- Add the definition `name : type := value` with a docstring. -/
  addDefinition : Name → Expr → Expr → String → TermElabM Unit
  /-- Add the theorem `name : type := value` with a docstring; the kernel's heartbeats. -/
  addTheorem : Name → Expr → Expr → String → TermElabM Nat

/-- The data of the route for `f`. The constants `input`, `ready`, `program`, `function`,
`declaration` and `code` under `f.codegen` exist, and `ready` is the `LineCalleeReady` of
`input`. -/
structure Context where
  /-- The declaration. -/
  f : Name
  /-- The evaluation of the recording of `f`. -/
  evaluation : Evaluation
  /-- The members, `f`'s definition first (`members?`). -/
  members : List Nat
  /-- The recording. -/
  recordE : Expr
  /-- The evaluation. -/
  evaluationE : Expr
  /-- The facts of the evaluation. -/
  validE : Expr
  /-- The checks of the evaluation. -/
  checksE : Expr
  /-- The evaluation with its identifiers folded from character lists. -/
  evaluationBits : Expr
  /-- `evaluationE = evaluationBits`. -/
  evaluationBitsEq : Expr
  /-- The names of the header-table call targets after the members' (`Calls.lineHeaders`). -/
  headerNames : Array (Option Name) := #[]
  /-- Their `CallTarget`s over a program, a function map and the distinct definition names of the
  program. -/
  headerTargets : Expr → Expr → Expr → List Expr := fun _ _ _ => []
  /-- With header targets, the links of `Closing.moduleLinkedFunctions`, a
  `List (Name × Clight.Function)`, and the proof of `∀ link ∈ links, Header.ExternLink link.1
  link.2` (`Calls.externLinked`) that `Closing.moduleCallRefines_linked` and, on the counted
  route, `Closing.moduleEntryCountedRefines_linked` take. -/
  links? : Option (Expr × Expr) := none

/-- A member of the module: its declaration name, its input and its readiness. -/
structure Member where
  name : Name
  input : Expr
  ready : Expr
  /-- The constant under which its `CalleeBodyReady` is added. -/
  bodyReady : Name
  deriving Inhabited

/-- `∀ x, x ∈ list → p x`, for `x` of the type `type`. -/
def forallMemType (type p list : Expr) : MetaM Expr :=
  withLocalDeclD `x type fun x => do
    let mem ← mkAppM ``Membership.mem #[list, x]
    withLocalDeclD `mem mem fun memFVar => mkForallFVars #[x, memFVar] (mkApp p x).headBeta

/-- A proof of `∀ x ∈ elements, p x` from a proof of `p x` for each element, in order
(`List.forall_mem_cons`). -/
def forallMem (type p : Expr) (elements : List (Expr × Expr)) : MetaM Expr := do
  let mut list ← mkListLit type []
  let mut proof := mkApp2 (mkConst ``List.forall_mem_nil [0]) type p
  for (element, elementProof) in elements.reverse do
    let rest ← forallMemType type p list
    let cons := mkApp3 (mkConst ``List.cons [0]) type element list
    let head := (mkApp p element).headBeta
    proof := mkAppN (mkConst ``Iff.mpr)
      #[← forallMemType type p cons, mkApp2 (mkConst ``And) head rest,
        mkApp4 (mkConst ``List.forall_mem_cons [0]) type p element list,
        mkApp4 (mkConst ``And.intro) head rest elementProof proof]
    list := cons
  return proof

/-- The input `f.codegen.callee.g.input` of the member `g` at the index `j` of the evaluation of the
recording of `f`, evaluated with the inline-closure header when `inline` holds: the name `g`, the
namespace `f.codegen.callee.g` and the input. -/
def addMemberInput (hooks : Hooks) (context : Context) (inline : Bool) (j : Nat) :
    TermElabM (Name × Name × Expr) := do
  let definitions := mkApp (mkConst ``Evaluation.definitions) context.evaluationE
  let some definition := context.evaluation.definitions[j]?
    | throwError "no definition {j} in the evaluation"
  let name := definition.declaration.name
  let calleeNs := context.f ++ `codegen ++ `callee ++ name
  let indexLt ← mkDecideProof (← mkLt (mkRawNatLit j) (← mkAppM ``List.length #[definitions]))
  hooks.addDefinition (calleeNs ++ `input) (mkConst ``Closing.Input)
    (mkAppN (mkConst ``Closing.Input.ofChecks)
      #[context.recordE, context.evaluationE,
        mkConst (if inline then ``Bool.true else ``Bool.false), context.validE, context.checksE,
        mkRawNatLit j, indexLt])
    s!"The C definition of `{name}`, a member of the module of `{context.f}`, in the \
      evaluation of the recording of `{context.f}`."
  return (name, calleeNs, mkConst (calleeNs ++ `input))

/-- The theorem `readyName` that the member `name` of the module of `f` with the input `inputE` is
ready for the line route of the validator (`Closing.Input.LineCalleeReady`), from the kernel's
reduction of `Closing.Input.lineCalleeCheck` to `true`, with the kernel's heartbeats. -/
def addLineReady (hooks : Hooks) (context : Context) (name readyName : Name) (inputE : Expr) :
    TermElabM Nat :=
  hooks.addTheorem readyName (mkApp (mkConst ``Closing.Input.LineCalleeReady) inputE)
    (mkAppN (mkConst ``Closing.Input.of_lineCalleeCheck_of_evaluation_eq)
      #[inputE, context.evaluationBits, context.evaluationBitsEq,
        mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])
    s!"The body of `{name}`, a member of the module of `{context.f}`, is ready for the line \
      route of the validator (`Closing.Input.LineCalleeReady`), from the kernel's \
      reduction of `Closing.Input.lineCalleeCheck` to `true`."

/-- The inputs `f.codegen.callee.g.input` of the members `g` of the module of `f` other than `f`,
in the order of `members?`, evaluated with the inline-closure header when `inline` holds
(`addMemberInput`), and their readiness theorems `f.codegen.callee.g.ready` for the line route
(`Closing.Input.LineCalleeReady`, `addLineReady`), with the kernel's heartbeats of each. It throws
when a member is not of the line route. -/
def addMembers (hooks : Hooks) (context : Context) (inline : Bool) :
    TermElabM (Array Member × Array (Name × Nat)) := do
  let mut costs : Array (Name × Nat) := #[]
  let mut members : Array Member := #[]
  for j in context.members.tail do
    let (name, calleeNs, inputE) ← addMemberInput hooks context inline j
    let readyName := calleeNs ++ `ready
    let heartbeats ← try addLineReady hooks context name readyName inputE
      catch _ => throwError "the member {name} is not of the line route"
    costs := costs.push (readyName, heartbeats)
    members := members.push
      { name, input := inputE, ready := mkConst readyName, bodyReady := calleeNs ++ `body_ready }
  return (members, costs)

/-- `functions member.name = some member.function`, by `rfl`, for a function map of the module. -/
def lookupOf (member : Member) : Expr :=
  let functionType := mkConst ``Clight.Function
  mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) functionType)
    (mkApp2 (mkConst ``Option.some [0]) functionType
      (mkApp (mkConst ``Closing.Input.function) member.input))

/-- The call targets of the members over a program: one `CallTarget` per member, in order, over the
function map `functionsE` and the proof `namesNodupE` that the definition names of the program are
distinct. -/
def memberTargets (members : Array Member) (functionsE namesNodupE : Expr) :
    MetaM (Expr → List Expr) := do
  let memberProofs ← members.mapM fun member => do
    let memberType ← inferType (mkApp (mkConst ``Closing.Input.function_mem) member.input)
    let .forallE _ lookupType _ _ ← whnfR memberType
      | throwError "unexpected statement {memberType}"
    let some (_, _, lookupRight) := lookupType.eq?
      | throwError "unexpected statement {memberType}"
    return mkApp2 (mkConst ``Closing.Input.function_mem) member.input (← mkEqRefl lookupRight)
  return fun program => (members.zip memberProofs).toList.map fun (member, memberProof) =>
    mkAppN (mkConst ``CallTarget.mk)
      #[program, functionsE, toExpr member.name,
        mkApp (mkConst ``Closing.Input.identifier) member.input,
        mkApp (mkConst ``Closing.Input.function) member.input, lookupOf member, memberProof,
        namesNodupE]

/-- The instance `Closing.Input.SameInput program input.program` of the generated callees of the
input `inputE` over the program `programE`: the one that instance synthesis finds, else
`SameInput.refl`, which the kernel checks by unfolding a definition `programE` of `input.program`.
-/
def sameInputE (inputE programE : Expr) : MetaM Expr := do
  let type := mkApp2 (mkConst ``Closing.Input.SameInput) programE
    (mkApp (mkConst ``Closing.Input.program) inputE)
  if let .some same ← trySynthInstance type then return same
  return mkApp (mkConst ``Closing.Input.SameInput.refl) programE

/-- The generated callee of the input `inputE` with the readiness `readyE` over the program
`programE` and the runtime interface `runtimeE`: `Closing.Input.LineCalleeReady.callee` on the line
route (`line`), at every program; else `Closing.Input.CalleeReady.callee`, at the instance
`sameInputE` of a program with the input of `inputE`. -/
def generatedCalleeE (line : Bool) (inputE readyE programE runtimeE : Expr) : MetaM Expr := do
  if line then
    return mkAppN (mkConst ``Closing.Input.LineCalleeReady.callee)
      #[inputE, readyE, programE, runtimeE]
  return mkAppN (mkConst ``Closing.Input.CalleeReady.callee)
    #[inputE, readyE, programE, runtimeE, ← sameInputE inputE programE]

/-- Whether the input `inputE` is filtered (`Closing.Input.filtered`, which Lean's reduction
decides): the decision of `profileAtInput`, with which the docstrings of the routes' theorems of a
body name the profile actually selected (`profileDoc`). -/
def inputFiltered (inputE : Expr) : MetaM Bool := do
  return (← whnfD (mkApp (mkConst ``Closing.Input.filtered) inputE)).isConstOf ``Bool.true

/-- The profile `profileE`, stated at the header of `Config.lp64Facts`, at the header of the program
certificate of the input `inputE` (`Closing.Input.header`): at a `filtered` input
(`Closing.Input.filtered`, which Lean's reduction decides: the input `Closing.Input.ofDefinedChecks`
of a unit whose lowered definitions define `lean_dec`, such as the internal `lean_dec` of the
ofBitVec lowering), `BodyProfile.withoutDefined profileE` at `Closing.Input.definable`, with the
freshness of `Closing.definableHeaderNames` by `decide`, with its type stated at
`Closing.Input.header inputE` itself (an expected-type hint, which the kernel checks);
`profileE` itself otherwise, where the header of the certificate is that of `Config.lp64Facts`.
`BodyModule.validate_sound` states the profile and the certificate at one header: a profile at the
header of `Config.lp64Facts` against the certificate of a filtered input leaves the elaborator's
`isDefEq` to unfold `Closing.Input.header` and `HeaderBoundary.withoutDefined` and compute the
filter at the LP64 identifiers of the header names, past the maximum recursion depth (a runtime
exception, which the routes' `try` does not catch); the hint keeps the two headers one term. -/
def profileAtInput (inputE profileE : Expr) : MetaM Expr := do
  unless ← inputFiltered inputE do return profileE
  let names := mkConst ``Closing.definableHeaderNames
  let headerNames := mkConst ``BodyProfile.headerNames
  let freshType ← withLocalDeclD `name (mkConst ``String) fun name => do
    mkForallFVars #[name] (← mkArrow (← mkAppM ``Membership.mem #[names, name])
      (mkNot (← mkAppM ``Membership.mem #[headerNames, name])))
  let fresh ← mkDecideProof freshType
  let moved ← mkAppM ``BodyProfile.withoutDefined
    #[profileE, mkApp (mkConst ``Closing.Input.definable) inputE, fresh]
  let type ← instantiateMVars (← inferType moved)
  unless type.isAppOfArity ``BodyProfile 5 do
    throwError "profileAtInput: unexpected type of BodyProfile.withoutDefined{indentExpr type}"
  let arguments := type.getAppArgs
  mkExpectedTypeHint moved (mkAppN type.getAppFn
    #[arguments[0]!, arguments[1]!, arguments[2]!, mkApp (mkConst ``Closing.Input.header) inputE,
      arguments[4]!])

/-- The sentence that the docstring of a route's theorem of a body ends with at a `filtered` input
(`Closing.Input.filtered`), where `profileAtInput` states the route's profile `profile` as
`BodyProfile.withoutDefined` around it at `Closing.Input.definable`; the empty string otherwise,
where the profile is `profile` itself. -/
def profileDoc (filtered : Bool) (profile : String) : String :=
  if filtered then
    s!" The input is filtered (`Closing.Input.filtered`), so the profile actually selected is \
      `BodyProfile.withoutDefined` around `{profile}` at `Closing.Input.definable`, the header of \
      the input's certificate (`Closing.Input.header`; `Module.profileAtInput`)."
  else ""

/-- The `CalleeBodyReady` theorem `member.bodyReady` of the body of `member` over its generated
callee `Closing.Input.LineCalleeReady.callee` at the program `programE` and the runtime interface
`runtimeE`, from one kernel evaluation of `BodyModule.validate` under the profile `profileE` and
the call table `moduleE` on the witness of `Body.search` with the call targets `targetNames`
(`BodyModule.validate_sound`), with its docstring `doc` of the short form of the witness; and the
member's `ReadyCallee` (`Closing.Input.LineCalleeReady.readyCallee`) with the kernel's heartbeats.
It throws when the search leaves a hole. -/
def memberBodyReady (hooks : Hooks) (member : Member)
    (certificateE programE runtimeE idsE profileE moduleE declarationsE primitivesE
      functionsE : Expr)
    (targetNames : Array (Option Name)) (doc : Format → String) : TermElabM (Expr × Nat) := do
  let calleeE ← generatedCalleeE true member.input member.ready programE runtimeE
  let codeE := mkApp (mkConst ``Closing.Input.code) member.input
  let searchContext : Body.SearchContext :=
    { profile := profileE, module := moduleE, P := declarationsE, callee := calleeE,
      targetNames, checkNodes := false }
  let (witness, holes) ← (Body.search searchContext codeE).run #[]
  unless holes.isEmpty do
    throwError "the witness {Body.witnessFormat witness} of the member {member.name} has holes"
  let witnessE ← Body.witnessExpr witness
  let valid ← mkAppM ``BodyModule.validate
    #[profileE, moduleE, declarationsE, calleeE, witnessE, codeE]
  let type ← mkAppM ``CalleeBodyReady
    #[certificateE, programE, runtimeE, idsE, declarationsE, primitivesE, functionsE, calleeE,
      codeE]
  let goal ← mkFreshExprMVar type
  Body.applyWith goal.mvarId! ``BodyModule.validate_sound
    #[← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (← mkEq valid (mkConst ``Bool.true))]
  let value ← instantiateMVars goal
  let heartbeats ← hooks.addTheorem member.bodyReady type value
    (doc (Body.witnessFormat witness))
  let readyCallee := mkAppN (mkConst ``Closing.Input.LineCalleeReady.readyCallee)
    #[member.input, member.ready, programE, runtimeE, idsE, declarationsE, primitivesE,
      functionsE, lookupOf member, mkConst member.bodyReady]
  return (readyCallee, heartbeats)

/--
The module route for `f` (see the module docstring). It adds the inputs, readiness theorems and
`CalleeBodyReady` theorems of the members and `f.codegen.refines`, and returns the names of the
theorems with the kernel's heartbeats. It throws when a member is not of the line route or when
the body validator does not certify a member's body.
-/
def certify (hooks : Hooks) (context : Context) : TermElabM (Array (Name × Nat)) := do
  let ns := context.f ++ `codegen
  let inputType := mkConst ``Closing.Input
  let programE := mkConst (ns ++ `program)
  let (callees, calleeCosts) ← addMembers hooks context false
  let mut costs : Array (Name × Nat) := calleeCosts
  let members : Array Member :=
    #[{ name := context.f, input := mkConst (ns ++ `input), ready := mkConst (ns ++ `ready),
        bodyReady := ns ++ `body_ready }] ++ callees
  let membersE ← mkListLit inputType (members.toList.map (·.input))
  let declarationsE ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersE]
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
  let primitivesE := mkApp2 (mkConst ``LeanCodegen.Runtime.Primitives.withPartialApply)
    (mkConst ``LeanCodegen.Source.Model.prims) globalsE
  let functionsE := match context.links? with
    | some (links, _) => mkApp2 (mkConst ``Closing.moduleLinkedFunctions) membersE links
    | none => mkApp (mkConst ``Closing.moduleFunctions) membersE
  let functionsText := if context.links?.isSome then "Closing.moduleLinkedFunctions"
    else "Closing.moduleFunctions"
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) (members[0]!.input)
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  -- The call table over `program`: one target per member, then the header targets.
  let memberTargetsOf ← memberTargets members functionsE namesNodupE
  let targets (program : Expr) : List Expr :=
    memberTargetsOf program ++ context.headerTargets program functionsE namesNodupE
  let targetNames := members.map (fun member => some member.name) ++ context.headerNames
  let mut readyCallees : List (Expr × Expr) := []
  for member in members do
    -- The member's program, runtime and certificate: those of `f` up to unfolding.
    let programE := mkApp (mkConst ``Closing.Input.program) member.input
    let runtimeE := mkApp (mkConst ``EndToEnd.dispatcher) programE
    let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) member.input
    let profileE ← profileAtInput member.input
      (mkApp2 (mkConst ``BodyProfile.dispatcher) programE globalsE)
    let filteredText := profileDoc (← inputFiltered member.input) "BodyProfile.dispatcher"
    let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
    let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
      (← mkListLit targetType (targets programE))
    let (readyCallee, heartbeats) ← memberBodyReady hooks member certificateE programE runtimeE
      (mkConst ``EndToEnd.dispatcherIds) profileE moduleE declarationsE primitivesE functionsE
      targetNames fun witness =>
        s!"The body of `{member.name}`, a member of the module of `{context.f}`, is certified \
          over its generated callee (`CalleeBodyReady`) in the module of the declarations \
          `{ns ++ `callee}`s with `{context.f}` and the function map `{functionsText}`: \
          one kernel evaluation of `BodyModule.validate` under the profile \
          `BodyProfile.dispatcher` on the witness `{witness}` \
          (`BodyModule.validate_sound`).{filteredText}"
    costs := costs.push (member.bodyReady, heartbeats)
    readyCallees := readyCallees ++ [(member.input, readyCallee)]
  -- `fun member => Nonempty (ReadyCallee ... member.declaration)` over the program of `f`.
  let first := members[0]!
  let readyCalleeType (declaration : Expr) : MetaM Expr :=
    let program := mkApp (mkConst ``Closing.Input.program) first.input
    mkAppM ``ReadyCallee
      #[certificateE, program, mkApp (mkConst ``EndToEnd.dispatcher) program,
        mkConst ``EndToEnd.dispatcherIds, declarationsE, primitivesE, functionsE, declaration]
  let p ← withLocalDeclD `member inputType fun member => do
    mkLambdaFVars #[member] (mkApp (mkConst ``Nonempty [1])
      (← readyCalleeType (mkApp (mkConst ``Closing.Input.declaration) member)))
  let callees ← forallMem inputType p (← readyCallees.mapM fun (input, readyCallee) => do
    let type ← readyCalleeType (mkApp (mkConst ``Closing.Input.declaration) input)
    return (input, mkApp2 (mkConst ``Nonempty.intro [1]) type readyCallee))
  -- `notExtern`, decided by the kernel, at the statement of `Closing.moduleCallRefines` or, with
  -- links, `Closing.moduleCallRefines_linked`.
  let (refinesConst, linkArguments) := match context.links? with
    | some (links, linked) => (``Closing.moduleCallRefines_linked, #[links, linked])
    | none => (``Closing.moduleCallRefines, #[])
  let refinesType ← Meta.instantiateForall (← inferType (mkConst refinesConst))
    (#[first.input, membersE] ++ linkArguments)
  let .forallE _ _ (.forallE _ notExternType _ _) _ := refinesType
    | throwError "unexpected statement {refinesType}"
  let notExtern ← mkDecideProof notExternType
  let tail ← mkListLit inputType (members.toList.tail.map (·.input))
  let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) inputType first.input tail
  let codeE := mkConst (ns ++ `code)
  let valueE := mkApp2 (mkConst ``DeclValue.code) (mkConst ``Purity.impure) codeE
  let value := mkApp2 (mkConst ``Eq.refl [1]) (← inferType valueE) valueE
  let refinesName := ns ++ `refines
  let type := mkAppN (mkConst ``ModuleCallRefines)
    #[programE, declarationsE, mkConst (ns ++ `function), mkConst (ns ++ `declaration), codeE]
  let proof := mkAppN (mkConst refinesConst) (#[first.input, membersE] ++ linkArguments ++
    #[callees, notExtern, first.input, mem, value, lookupOf first])
  let heartbeats ← hooks.addTheorem refinesName type proof
    s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the \
      impure LCNF body `{ns ++ `code}` of the declaration of `{context.f}` with the calls of \
      the module of `{context.f}` and its callees closed (`EndToEnd.ModuleCallRefines`): in the \
      model of the top-half primitives whose calls of a member run its body, every terminating \
      run of the body entered with arguments of the parameter types is a `ClightCallRun` of the \
      function in `clightModel {ns ++ `program} (EndToEnd.dispatcher {ns ++ `program})` whose \
      result has the generated type of the declaration's result type (claim level 1)."
  costs := costs.push (refinesName, heartbeats)
  return costs

/-- The callees of a body of the shaped route on the module route
(`Closing.Input.shapedModuleCallRefines_of_validateShaped`): the members of the module of `f`
other than `f`, and the arguments of that theorem from them. -/
structure ShapedMembers where
  /-- `Closing.Input.shapedModuleCallRefines_of_validateShaped` applied to the input of `f`, its
  inline-closure proof, the members, `callees` and `notExtern`. -/
  refines : Expr
  /-- The call table over `Closing.moduleFunctions` of the members: one target per member. -/
  table : Expr
  /-- The names of the call targets, in order. -/
  targetNames : Array (Option Name)
  /-- The theorems added and the kernel's heartbeats of each. -/
  theorems : Array (Name × Nat)

/--
The callees of `f` on the shaped route (see the module docstring of `Tactic.Codegen.Shaped`): for
`inputE`, the input of `f` evaluated with the inline-closure header, and `inlineE`, its proof
`inputE.inlineClosure = true`, the route adds the inputs `f.codegen.callee.g.input` of the members
`g` of the module other than `f`, evaluated with that header, their readiness theorems
`f.codegen.callee.g.ready`, and `f.codegen.callee.g.body_ready`: the body of `g` is certified over
its generated callee at `Closing.Input.headerProgram` and `Closing.Input.headerRuntime` in the
module of the members (`f` is not a member), by one kernel evaluation of `BodyModule.validate`
under the profile `BodyProfile.header`. The members' `ReadyCallee`s come from
`Closing.Input.LineCalleeReady.readyCallee`, and `notExtern` is decided by the kernel. It throws
when `f` reaches no other definition, when a member is not of the line route or when the search
leaves a hole in the body of a member (as when it calls `f`).
-/
def shapedMembers (hooks : Hooks) (context : Context) (inputE inlineE : Expr) :
    TermElabM ShapedMembers := do
  let ns := context.f ++ `codegen
  let inputType := mkConst ``Closing.Input
  let (members, memberCosts) ← addMembers hooks context true
  if members.isEmpty then throwError "shaped: {context.f} reaches no other definition"
  let mut costs := memberCosts
  let membersE ← mkListLit inputType (members.toList.map (·.input))
  let refinesE := mkAppN (mkConst ``Closing.Input.shapedModuleCallRefines_of_validateShaped)
    #[inputE, inlineE, membersE]
  -- The arguments of `ReadyCallee` in `callees`, the profile of `BodyModule.validateShaped` in
  -- `checked` and the statement of `notExtern`; none depends on the other premises.
  let (readyArguments, profileE, notExternType) ←
    forallBoundedTelescope (← inferType refinesE) (some 11) fun binders _ => do
      let #[callees, notExtern, _, _, _, _, _, _, _, _, checked] := binders
        | throwError "shaped: unexpected statement of the module route's closing theorem"
      let readyType ← forallTelescope (← inferType callees) fun _ nonempty =>
        pure nonempty.appArg!
      let some (_, lhs, _) := (← inferType checked).eq?
        | throwError "shaped: the premise of the module route's closing theorem is not an equation"
      let checkedArguments := lhs.getAppArgs
      unless checkedArguments.size ≥ 9 do
        throwError "shaped: unexpected premise of the module route's closing theorem"
      pure (readyType.getAppArgs, checkedArguments[checkedArguments.size - 9]!,
        ← inferType notExtern)
  let count := readyArguments.size
  unless count ≥ 8 do throwError "shaped: unexpected premise of the module route's closing theorem"
  let certificateE := readyArguments[count - 8]!
  let programE := readyArguments[count - 7]!
  let runtimeE := readyArguments[count - 6]!
  let idsE := readyArguments[count - 5]!
  let declarationsE := readyArguments[count - 4]!
  let primitivesE := readyArguments[count - 3]!
  let functionsE := readyArguments[count - 2]!
  if (#[certificateE, programE, runtimeE, idsE, declarationsE, primitivesE, functionsE,
      profileE, notExternType]).any (·.hasFVar) then
    throwError "shaped: the premises of the module route's closing theorem depend on each other"
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
  let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
    (← mkListLit targetType ((← memberTargets members functionsE namesNodupE) programE))
  let targetNames := members.map fun member => some member.name
  let mut readyCallees : List (Expr × Expr) := []
  for member in members do
    let (readyCallee, heartbeats) ← memberBodyReady hooks member certificateE programE runtimeE
      idsE profileE moduleE declarationsE primitivesE functionsE targetNames fun witness =>
        s!"The body of `{member.name}`, a callee of `{context.f}` on the shaped route, is \
          certified over its generated callee at the program and the runtime interface of the \
          inline-closure header (`CalleeBodyReady`) in the module of the declarations \
          `{ns ++ `callee}`s and the function map `Closing.moduleFunctions`: one kernel \
          evaluation of `BodyModule.validate` under the profile `BodyProfile.header` on the \
          witness `{witness}` (`BodyModule.validate_sound`)."
    costs := costs.push (member.bodyReady, heartbeats)
    readyCallees := readyCallees ++ [(member.input, readyCallee)]
  let readyCalleeType (declaration : Expr) : MetaM Expr :=
    mkAppM ``ReadyCallee
      #[certificateE, programE, runtimeE, idsE, declarationsE, primitivesE, functionsE,
        declaration]
  let p ← withLocalDeclD `member inputType fun member => do
    mkLambdaFVars #[member] (mkApp (mkConst ``Nonempty [1])
      (← readyCalleeType (mkApp (mkConst ``Closing.Input.declaration) member)))
  let callees ← forallMem inputType p (← readyCallees.mapM fun (input, readyCallee) => do
    let type ← readyCalleeType (mkApp (mkConst ``Closing.Input.declaration) input)
    return (input, mkApp2 (mkConst ``Nonempty.intro [1]) type readyCallee))
  let notExtern ← mkDecideProof notExternType
  let shapedMembers : ShapedMembers :=
    { refines := mkApp2 refinesE callees notExtern, table := moduleE, targetNames,
      theorems := costs }
  return shapedMembers

end LeanCodegen.Tactic.Codegen.Module
