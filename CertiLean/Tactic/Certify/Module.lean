/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Dropped
public import CertiLean.Contract.FilteredInput
public import CertiLean.EndToEnd.Certify.CodeName
public import CertiLean.EndToEnd.Closing.Counted.ModuleMembers
public import CertiLean.EndToEnd.Closing.HeaderModule
public import CertiLean.EndToEnd.Closing.Route.Names
public import CertiLean.EndToEnd.Closing.Shaped.Self
public import CertiLean.EndToEnd.Closing.Words
public import CertiLean.Tactic.Certify.Place

/-!
# The module route of `certilean`

A body of the line route (`Closing.Input.LineCalleeReady`) that calls other functions of the C file
is certified with those functions as one module. Its members are the definition of `f` and the
definitions it reaches by the full applications of their impure bodies (`members?`). For each member `g` other than `f` the route
adds its input `f.certified.callee.g.input` and its readiness `f.certified.callee.g.ready` for the line
route. Each member's body, `f`'s included, is then certified by one kernel evaluation of
`BodyModule.validate` (`BodyModule.validate_sound`). This uses the module's declarations, its
function map `Closing.moduleFunctions`, a call table with one target per member, and the member's
generated callee: `f.certified.body_ready` for `f`, and `f.certified.callee.g.body_ready` for `g`.
`f.certified.refines`, stated as `ModuleCallRefines` over the module's declarations, then comes from
`Closing.moduleCallRefines`, with the members' `ReadyCallee`s from
`Closing.Input.LineCalleeReady.readyCallee`. When the bodies call functions of `lean.h` with rows
of the header table (`Calls.lineHeaders`), the function map is `Closing.moduleLinkedFunctions` over
their links `f.certified.links`, the call table has one target per link after the members', and
`f.certified.refines` comes from `Closing.moduleCallRefines_linked`. For a body of the shaped route
with calls (`Tactic.Certify.Shaped`), `shapedMembers` takes the members other than `f`, evaluated
with the inline-closure header (`addMembers`, or those of the counted route), and certifies their
bodies under the profile `BodyProfile.header`, for
`Closing.Input.shapedModuleCallRefines_of_validateShaped`. A member whose body has an object `cases`
on a parameter (`ShapedMember`) is certified instead by one kernel evaluation of
`BodyModule.validateShaped` at its shape context in the signature `f.certified.signature`, for
`Closing.Input.shapedModuleCallRefines_of_members`.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta CertiLean.EndToEnd

/-- The input of the definition `j` of the evaluation `evaluationE` of the recording `recordE`
under `Config.lp64` (under `Config.lp64InlineClosure` when `inline`), with the facts `validE` and
the checks `checksE`: `Closing.Input.ofChecks` when `checksE` proves `Evaluation.Checks …`,
otherwise, for a filtered evaluation (a unit that defines the internal `lean_dec`, phase K of
`certifyRecordedCostingWithRoots`), whose `checksE` proves `Evaluation.DefinedChecks … ∧
definable`, `Closing.Input.ofDefinedChecks` with its two parts, as phase K builds
`f.certified.input`. -/
def callsInputOf (recordE evaluationE validE checksE : Expr) (j : Nat) (inline : Bool := false) :
    MetaM Expr := do
  let definitions := mkApp (mkConst ``Evaluation.definitions) evaluationE
  let indexLt ← mkDecideProof (← mkLt (mkRawNatLit j) (← mkAppM ``List.length #[definitions]))
  let checksType ← instantiateMVars (← inferType checksE)
  if checksType.isAppOf ``Evaluation.Checks then
    return mkAppN (mkConst ``Closing.Input.ofChecks)
      #[recordE, evaluationE, mkConst (if inline then ``Bool.true else ``Bool.false), validE,
        checksE, mkRawNatLit j, indexLt]
  let checksType ← whnfR checksType
  unless checksType.isAppOfArity ``And 2 do
    throwError "callsInputOf: unexpected type of the checks{indentExpr checksType}"
  let (checksProp, definableProp) := (checksType.getArg! 0, checksType.getArg! 1)
  return mkAppN (mkConst ``Closing.Input.ofDefinedChecks)
    #[recordE, evaluationE, validE, mkApp3 (mkConst ``And.left) checksProp definableProp checksE,
      mkApp3 (mkConst ``And.right) checksProp definableProp checksE, mkRawNatLit j, indexLt]

end CertiLean.Tactic.Certify

namespace CertiLean.Tactic.Certify.Module

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
  (ShapeContext ShapeSignature ObjectShape ConstructorLayout)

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
inline-closure header, `Counted.takesCalls`, and a body that calls itself, `callsItself`). -/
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

/-- The actual members selected by the primary definition and explicit code roots, followed by
breadth-first traversal of their real full applications. Every explicit seed must name exactly
one emitted definition with an impure body. The primary definition stays first. No call is added
to a body; the explicit roots are independent members of the same evaluated program. With no
extra roots this is exactly `members?`. -/
def membersWithRoots? (evaluation : Evaluation) (index : Nat)
    (memberRoots : List Name := []) (alone : Bool := false) : Option (List Nat) := do
  if memberRoots.isEmpty then return ← members? evaluation index alone
  let some primary := evaluation.definitions[index]? | none
  let .code _ := primary.declaration.value | none
  let names := evaluation.definitions.map (·.declaration.name)
  let mut reached : Array Nat := #[index]
  for name in memberRoots do
    guard ((names.filter (· == name)).length == 1)
    let some j := names.findIdx? (· == name) | none
    let some definition := evaluation.definitions[j]? | none
    let .code _ := definition.declaration.value | none
    unless reached.contains j do reached := reached.push j
  let mut pending := reached.toList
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

/-- Whether the impure body of the definition `index` of `evaluation` has a full application with
arguments of its own declaration (`codeCalls`): the module route takes such a body with the
module of the definition alone when it reaches no other definition (`members?` with `alone`), a
call target for its own declaration. -/
def callsItself (evaluation : Evaluation) (index : Nat) : Bool :=
  match evaluation.definitions[index]? with
  | some definition => match definition.declaration.value with
    | .code code => (codeCalls code).contains definition.declaration.name
    | .extern _ => false
  | none => false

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

/-- The names and other bodies of `membersWithRoots?`, in that same order. -/
def memberBodiesWithRoots? (evaluation : Evaluation) (index : Nat)
    (memberRoots : List Name := []) (alone : Bool := false) :
    Option (Array (Option Name) × List (Code .impure)) :=
  (membersWithRoots? evaluation index memberRoots alone).map fun members =>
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
(`BodyProfile.checkPap` holds at `counted = true` only), and with `applies` a closure application is
an `apply` node: the counted route's search (`Counted.takesCalls`). -/
def holeFreeAt (counted : Bool) (targetNames : Array (Option Name)) (bodies : List (Code .impure))
    (applies : Bool := false) : MetaM Bool :=
  let unused := mkConst ``Unit.unit
  let context : Body.SearchContext :=
    { profile := unused, module := unused, P := unused, callee := unused, targetNames,
      checkNodes := false, counted, applies }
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
`declaration` and `code` under `f.certified` exist, and `ready` is the `LineCalleeReady` of
`input`. -/
structure Context where
  /-- The emitter context from body selection, when available for screening the callees. -/
  sectionContext? : Option EmitC.Direct.Context := none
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
  /-- The evaluation with its identifiers given by their digits. -/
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
  /-- The proof of `Closing.wordsCheck` at the evaluation, when a body has a natural literal that is
  a call of `lean_uint64_to_nat` (`wordLiteral`): the inputs of the counted route are then in the
  program with this function (`Context.routeInput`). -/
  words? : Option Expr := none

/-- Whether the literal `value` is a call of `lean_uint64_to_nat` that returns a tagged word: it is
`n` with `2 ^ 32 ≤ n < 2 ^ 63`. -/
def wordLiteral (value : Nat) : Bool :=
  UInt32.size ≤ value && value < 2 ^ 63

/-- The input of the definition `j` for the counted route: `callsInputOf` at the inline-closure
header, in the program of the C file and `lean_uint64_to_nat` when a body needs this function
(`Closing.Input.withWords`). -/
def Context.routeInput (context : Context) (j : Nat) : MetaM Expr := do
  let input ← callsInputOf context.recordE context.evaluationE context.validE context.checksE j true
  let some checked := context.words? | return input
  return mkApp3 (mkConst ``Closing.Input.withWords) input (← mkEqRefl (mkConst ``Bool.true)) checked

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

/-- The predicate `p` of a premise `∀ x ∈ list, p x` whose body does not read the membership. -/
def memPredicate (type : Expr) : MetaM Expr := do
  let .forallE name xType (.forallE _ _ body _) _ := type
    | throwError "unexpected premise{indentExpr type}"
  if body.hasLooseBVar 0 then throwError "unexpected premise{indentExpr type}"
  return mkLambda name .default xType (body.lowerLooseBVars 1 1)

/-- The entry facts `CalleeEntryReady` in a proof `ready` of a structure that is it or extends it. -/
def entryReady (ready : Expr) : MetaM Expr := do
  let type ← whnfR (← inferType ready)
  let some path := type.getAppFn.constName?.bind
      (getPathToBaseStructure? (← getEnv) ``Closing.Input.CalleeEntryReady ·)
    | throwError "no entry facts in{indentExpr type}"
  path.foldlM (fun proof projection => mkAppM projection #[proof]) ready

/-- The proof that the declaration of `input` has no name of a modeled extern, from the readiness `ready` of
`input` (`CalleeEntryReady.notExtern`). The entry check has decided it. -/
def notExtern (input ready : Expr) : MetaM Expr :=
  return mkApp2 (mkConst ``Closing.Input.CalleeEntryReady.notExtern) input (← entryReady ready)

/-- The proof of `premise`, which is `∀ member ∈ members, member.declaration.name ∉ Source.primNames`, from the
input and the readiness of each member (`notExtern`). -/
def notExterns (premise : Expr) (members : List (Expr × Expr)) : MetaM Expr := do
  forallMem (mkConst ``Closing.Input) (← memPredicate premise)
    (← members.mapM fun (input, ready) => return (input, ← notExtern input ready))

/-- The proof of `x ∈ list` for the element `x` of the list literal `list` at `position`
(`List.mem_cons_self`, `List.mem_cons_of_mem`). The lists in it are the tails of `list`, so that the proofs
for all elements of a list share them. A new literal at each step would give these proofs `n ^ 3` nodes
together for `n` elements, all of which the kernel and the audit visit. -/
def memOf (list : Expr) (position : Nat) : MetaM Expr := do
  let rec go (list : Expr) (position : Nat) : Option (Expr × Expr) := do
    let .app (.app (.app (.const ``List.cons levels) type) head) tail := list | none
    match position with
    | 0 => return (head, mkApp3 (mkConst ``List.mem_cons_self levels) type head tail)
    | position + 1 =>
      let (element, proof) ← go tail position
      return (element, mkApp5 (mkConst ``List.mem_cons_of_mem levels) type head element tail proof)
  let some (_, proof) := go list position | throwError "no element {position} in{indentExpr list}"
  return proof

/-- The proof of `elements[k] ∈ elements` for the list literal `elements` of the type `type` (`memOf`). -/
def memAt (type : Expr) (elements : List Expr) (k : Nat) : MetaM Expr := do
  memOf (← mkListLit type elements) k

/-- The proof of `distinct → goal`, where `distinct` is
`∀ f ∈ tails, name ≠ f.callee.declaration.name` over the list literal `tails` of the type `type`
and `name` is the declaration name of `tails[t]`: `distinct` at `tails[t]` (`memAt`) and `rfl`
give `False`. -/
def tailAbsurd (distinct goal type : Expr) (tails : List Expr) (t : Nat) : MetaM Expr :=
  withLocalDeclD `distinct distinct fun h => do
    let some tailE := tails[t]? | throwError "tailAbsurd: no element {t}"
    let tailMem ← memAt type tails t
    let named ← Meta.instantiateForall distinct #[tailE, tailMem]
    let some (_, name, _) := named.ne? | throwError "unexpected premise{indentExpr named}"
    mkLambdaFVars #[h] (← mkFalseElim goal (mkApp (mkApp2 h tailE tailMem) (← mkEqRefl name)))

/-- The input `f.certified.callee.g.input` of the member `g` at the index `j` of the evaluation of the
recording of `f`, evaluated with the inline-closure header when `inline` holds: the name `g`, the
namespace and the input. Explicit roots use their specification names for the namespace suffix; for
them it throws when two members have the same suffix or the name of the input is that of another
declaration. -/
def addMemberInputWithRoots (memberRoots : List Name) (hooks : Hooks) (context : Context)
    (inline : Bool) (j : Nat) : TermElabM (Name × Name × Expr) := do
  let some definition := context.evaluation.definitions[j]?
    | throwError "no definition {j} in the evaluation"
  let name := definition.declaration.name
  let env ← getEnv
  let publicNameOf := fun raw =>
    if memberRoots.contains raw then specName env raw else raw
  let publicName := publicNameOf name
  unless memberRoots.isEmpty do
    for k in context.members do
      let some other := context.evaluation.definitions[k]?
        | throwError "no member definition {k} in the evaluation"
      if k != j && publicNameOf other.declaration.name == publicName then
        throwError "the member certificate name {publicName} is ambiguous"
  let calleeNs := certileanNamespace env context.f ++ `callee ++ publicName
  -- Members must use the same filtered header as the caller when a lowered
  -- definition supplies a header function, such as the internal lean_dec.
  let value ← callsInputOf context.recordE context.evaluationE context.validE context.checksE j
    inline
  -- Another pass of the route over the same module may have added this very input.
  if !memberRoots.isEmpty then
    if let some info := env.find? (calleeNs ++ `input) then
      unless info.type == mkConst ``Closing.Input && info.value? == some value do
        throwError "the member certificate {calleeNs ++ `input} exists already"
  hooks.addDefinition (calleeNs ++ `input) (mkConst ``Closing.Input) value
    s!"The C definition of `{name}`, a member of the module of `{context.f}`, in the \
      evaluation of the recording of `{context.f}`."
  return (name, calleeNs, mkConst (calleeNs ++ `input))

/-- Use the emitted declaration name as the member certificate suffix, without explicit roots. -/
def addMemberInput (hooks : Hooks) (context : Context) (inline : Bool) (j : Nat) :
    TermElabM (Name × Name × Expr) :=
  addMemberInputWithRoots [] hooks context inline j

/-- Check just one line body using the recording and evaluation already carried
by its input. The indexed test is equivalent to the ordinary name checks,
including for repeated identifiers. This avoids expanding every identifier in
a large recording again for each reader, initializer and module member.
A caller that already carries an equivalent evaluation may supply its equality. -/
def lineReadyProof (input : Expr) (evaluated : Option (Expr × Expr) := none) : Expr :=
  let same (type : Name) (value : Expr) :=
    mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst type) value
  let (evaluation, equality) := evaluated.getD <|
    let own := mkApp (mkConst ``Closing.Input.evaluation) input
    (own, same ``Evaluation own)
  mkAppN (mkConst ``Closing.Input.of_indexedLineChecks)
    #[input, input, same ``Recording (mkApp (mkConst ``Closing.Input.recording) input),
      evaluation, equality, same ``Bool (mkConst ``Bool.true)]

/-- The theorem `readyName` that the member `name` of the module of `f` with the input `inputE` is
ready for the line route of the validator (`Closing.Input.LineCalleeReady`), from the kernel's
reduction of `Closing.Input.lineCalleeCheck` to `true`, with the kernel's heartbeats. -/
def addLineReady (hooks : Hooks) (context : Context) (name readyName : Name) (inputE : Expr) :
    TermElabM Nat :=
  hooks.addTheorem readyName (mkApp (mkConst ``Closing.Input.LineCalleeReady) inputE)
    (lineReadyProof inputE)
    s!"The body of `{name}`, a member of the module of `{context.f}`, is ready for the line \
      route of the validator (`Closing.Input.LineCalleeReady`), from the kernel's \
      reduction of `Closing.Input.lineCalleeCheck` to `true`."

/-- The inputs `f.certified.callee.g.input` of the members `g` of the module of `f` other than `f`,
in the order of `context.members`, evaluated with the inline-closure header when `inline` holds
(`addMemberInputWithRoots`), and their readiness theorems `f.certified.callee.g.ready` for the line route
(`Closing.Input.LineCalleeReady`, `addLineReady`), with the kernel's heartbeats of each. It throws
when a member is not of the line route. -/
def addMembersWithRoots (memberRoots : List Name) (hooks : Hooks) (context : Context) (inline : Bool) :
    TermElabM (Array Member × Array (Name × Nat)) := do
  let mut costs : Array (Name × Nat) := #[]
  let mut members : Array Member := #[]
  for j in context.members.tail do
    let (name, calleeNs, inputE) ← addMemberInputWithRoots memberRoots hooks context inline j
    let readyName := calleeNs ++ `ready
    let heartbeats ← try addLineReady hooks context name readyName inputE
      catch error =>
        stepFails readyName error
        throwError "the member {name} is not of the line route"
    costs := costs.push (readyName, heartbeats)
    members := members.push
      { name, input := inputE, ready := mkConst readyName, bodyReady := calleeNs ++ `body_ready }
  return (members, costs)

/-- Add the ordinary members and their readiness theorems without explicit roots. -/
def addMembers (hooks : Hooks) (context : Context) (inline : Bool) :
    TermElabM (Array Member × Array (Name × Nat)) :=
  addMembersWithRoots [] hooks context inline

/-- `functions member.name = some member.function`, by `rfl`, for a function map of the module. -/
def lookupInput (input : Expr) : Expr :=
  let functionType := mkConst ``Clight.Function
  mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) functionType)
    (mkApp2 (mkConst ``Option.some [0]) functionType
      (mkApp (mkConst ``Closing.Input.function) input))

/-- The lookup of an already checked module member. -/
def lookupOf (member : Member) : Expr := lookupInput member.input

/-- A proof of the premise `type` (`∃ callee, callee.declaration = … ∧ callee.baseContext = … ∧
functions … = some callee.lowered.function ∧ …`) of a member: the callee of the body check `ready`
(its argument of type `GeneratedCallee`, also where the check takes it as a `JoinedCallee`, or
`JoinedCallee`), its declaration and base context by `rfl`, the lookup `lookup` and `ready`. -/
def existsCallee (type lookup ready : Expr) : TermElabM Expr := do
  let some callee ← (← instantiateMVars (← inferType ready)).getAppArgs.findSomeM? fun argument => do
      let callee := if argument.isAppOfArity ``GeneratedCallee.toJoinedCallee 3 then argument.appArg!
        else argument
      let type ← inferType callee
      return if type.isAppOf ``GeneratedCallee || type.isAppOf ``JoinedCallee then some callee
        else none
    | throwError "no callee in the body check {ready}"
  let proof ← Term.elabTermEnsuringType (← `(⟨$(← Term.exprToSyntax callee), rfl, rfl,
    $(← Term.exprToSyntax lookup), $(← Term.exprToSyntax ready)⟩)) type
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars proof

/-- Construct the call table from the recorded inputs alone. A caller can be
validated against these function signatures before checking the member bodies. -/
def inputTargets (members : Array (Name × Expr)) (functionsE namesNodupE : Expr) :
    MetaM (Expr → List Expr) := do
  let memberProofs ← members.mapM fun (_, input) => do
    let nameE ← Body.kernelWhnf (mkApp (mkConst ``EmitC.Surface.FunctionDefinition.name)
      (mkApp (mkConst ``Closing.Input.definition) input))
    let name := match nameE with
      | .lit (.strVal name) => name
      | _ => ""
    return mkApp2 (mkConst ``Closing.Input.function_mem) input <| ← Place.lookupE input name
      (mkApp (mkConst ``Closing.Input.identifier) input)
      (mkApp (mkConst ``Clight.GlobDef.function) (mkApp (mkConst ``Clight.Fundef.internal)
        (mkApp (mkConst ``Closing.Input.function) input)))
  return fun program => (members.zip memberProofs).toList.map fun (member, memberProof) =>
    mkAppN (mkConst ``CallTarget.mk)
      #[program, functionsE, toExpr member.1,
        mkApp (mkConst ``Closing.Input.identifier) member.2,
        mkApp (mkConst ``Closing.Input.function) member.2, lookupInput member.2, memberProof,
        namesNodupE]

/-- The call targets of the members over a program: one `CallTarget` per member, in order, over the
function map `functionsE` and the proof `namesNodupE` that the definition names of the program are
distinct. -/
def memberTargets (members : Array Member) (functionsE namesNodupE : Expr) :
    MetaM (Expr → List Expr) :=
  inputTargets (members.map fun m => (m.name, m.input)) functionsE namesNodupE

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

/-- The `SelfTailCallee` over the program `programE` and the runtime interface `runtimeE` of the
member `member` with a self call in tail position: its generated callee of the line route
(`generatedCalleeE`), with distinct parameter names and a name that is no modeled extern, each
decided by the kernel. -/
def selfTailCalleeE (member : Member) (programE runtimeE : Expr) : MetaM Expr := do
  let calleeE ← generatedCalleeE true member.input member.ready programE runtimeE
  let fieldsType ← Meta.instantiateForall
    (← inferType (mkConst ``SelfTailCallee.mk)) #[programE, runtimeE, calleeE]
  let .forallE _ namesType (.forallE _ notPrimitiveType _ _) _ := fieldsType
    | throwError "unexpected structure{indentExpr fieldsType}"
  return mkAppN (mkConst ``SelfTailCallee.mk)
    #[programE, runtimeE, calleeE, ← mkDecideProof namesType, ← mkDecideProof notPrimitiveType]

/-- The proof that the located body of the `SelfTailCallee` `tailE` over the program `programE`
and the runtime interface `runtimeE` holds on shaped entries (`SelfTailCallee.ShapedModuleBody`)
at the projection identifiers `idsE`, the module `declarationsE`, the signature `signatureE`, the
primitives `primitivesE` and the function map `functionsE`:
`SelfTailCallee.shapedModuleBody_of_ready` on the theorem `bodyReady` that its body is certified at
`tails = true` under the certificate `certificateE`, with its equations of the program input and
the base context by `rfl`. -/
def shapedModuleBodyE (tailE certificateE programE runtimeE idsE declarationsE signatureE
    primitivesE functionsE : Expr) (bodyReady : Name) : MetaM Expr := do
  let #[moduleName, declarationNames, output, resolved, runtimeBoundary, _, runtimeHeader,
      mainId] := (← whnfR (← inferType certificateE)).getAppArgs
    | throwError "unexpected certificate{indentExpr certificateE}"
  let arguments := #[programE, runtimeE, moduleName, declarationNames, output, resolved,
    runtimeBoundary, runtimeHeader, mainId, certificateE, tailE, idsE, declarationsE, signatureE,
    primitivesE, functionsE]
  let ofReady := mkConst ``SelfTailCallee.shapedModuleBody_of_ready
  let .forallE _ inputEq (.forallE _ baseContextEq _ _) _ ←
      Meta.instantiateForall (← inferType ofReady) arguments
    | throwError "unexpected statement of SelfTailCallee.shapedModuleBody_of_ready"
  let reflAt (type : Expr) : MetaM Expr := do
    let some (_, lhs, _) := type.eq? | throwError "unexpected premise{indentExpr type}"
    mkExpectedTypeHint (← mkEqRefl lhs) type
  return mkAppN ofReady
    (arguments ++ #[← reflAt inputEq, ← reflAt baseContextEq, mkConst bodyReady])

/-- Whether the input `inputE` is filtered (`Closing.Input.filtered`, which Lean's reduction
decides): the decision of `profileAtInput`, with which the docstrings of the routes' theorems of a
body name the profile actually selected (`profileDoc`). -/
def inputFiltered (inputE : Expr) : MetaM Bool := do
  return (← whnfD (mkApp (mkConst ``Closing.Input.filtered) inputE)).isConstOf ``Bool.true

/-- Whether the input `inputE` is evaluated with the inline-closure header
(`Closing.Input.inlineClosure`, which Lean's reduction decides). -/
def inputInline (inputE : Expr) : MetaM Bool := do
  return (← whnfD (mkApp (mkConst ``Closing.Input.inlineClosure) inputE)).isConstOf ``Bool.true

/-- The profile `profileE`, stated at the header of `Config.lp64Facts`, at the header of the program
certificate of the input `inputE` (`Closing.Input.header`): at a `filtered` input
(`Closing.Input.filtered`, which Lean's reduction decides: the input `Closing.Input.ofDefinedChecks`
of a unit whose lowered definitions define `lean_dec`), `BodyProfile.withoutDefined profileE` at `Closing.Input.definable`, with the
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

/-- The claim `refinesName` for `f`, the first of `members`, whose bodies the validator takes without counts and shapes:
the theorem `CalleeBodyReady` of each member (`memberBodyReady`) and the module theorem, with the kernel's heartbeats.
The claim is `ModuleCallRefines` over the dispatcher. With a proof `inline?` that the input of `f` is evaluated with the
inline-closure header, it is `ModuleCallRefinesAt` over the program and the runtime of that header, and `context.links?`
must be there. It throws when the validator does not take a body. -/
def certifyMembers (hooks : Hooks) (context : Context) (members : Array Member) (refinesName : Name)
    (inline? : Option Expr := none) : TermElabM (Array (Name × Nat)) := do
  let ns := certileanNamespace (← getEnv) context.f
  let inputType := mkConst ``Closing.Input
  let some first := members[0]? | throwError "the module of {context.f} has no member"
  let membersE ← mkListLit inputType (members.toList.map (·.input))
  let (closing, arguments) ← match inline?, context.links? with
    | some inline, some (links, linked) =>
      pure (``Closing.Input.moduleCallRefines_header, #[first.input, inline, membersE, links, linked])
    | some _, none => throwError "the module of {context.f} has no links"
    | none, some (links, linked) => pure (``Closing.moduleCallRefines_linked, #[first.input, membersE, links, linked])
    | none, none => pure (``Closing.moduleCallRefines, #[first.input, membersE])
  let .forallE _ calleesType (.forallE _ notExternType _ _) _ ←
      Meta.instantiateForall (← inferType (mkConst closing)) arguments
    | throwError "unexpected statement of {closing}"
  -- `fun member => Nonempty (ReadyCallee ... member.declaration)` over the program of `f`.
  let p ← memPredicate calleesType
  let calleeType := p.bindingBody!.appArg!
  let #[_, _, _, _, _, _, _, certificateE, programE, runtimeE, idsE, declarationsE, primitivesE, functionsE, _] :=
      calleeType.getAppArgs
    | throwError "unexpected callees{indentExpr calleesType}"
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
  let functionsText := if context.links?.isSome then "Closing.moduleLinkedFunctions"
    else "Closing.moduleFunctions"
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  -- The call table over `program`: one target per member, then the header targets.
  let memberTargetsOf ← memberTargets members functionsE namesNodupE
  let targets (program : Expr) : List Expr :=
    memberTargetsOf program ++ context.headerTargets program functionsE namesNodupE
  let targetNames := members.map (fun member => some member.name) ++ context.headerNames
  let mut costs : Array (Name × Nat) := #[]
  let mut callees : List (Expr × Expr) := []
  for member in members do
    let (certificateE, programE, runtimeE, profileE, profileText) ← match inline? with
      | some inline =>
        let profileE ← mkAppM ``BodyProfile.header #[certificateE, mkApp (mkConst ``List.nil [0]) (mkConst ``String),
          mkApp2 (mkConst ``Closing.Input.inlineHeader_build_eq) first.input inline, globalsE]
        pure (certificateE, programE, runtimeE, profileE, "BodyProfile.header")
      | none =>
        -- The member's program, runtime and certificate: those of `f` up to unfolding.
        let programE := mkApp (mkConst ``Closing.Input.program) member.input
        let profileE ← profileAtInput member.input
          (mkApp2 (mkConst ``BodyProfile.dispatcher) programE globalsE)
        pure (mkApp (mkConst ``Closing.Input.programCertificate) member.input, programE,
          mkApp (mkConst ``EndToEnd.dispatcher) programE, profileE, "BodyProfile.dispatcher")
    let filteredText ← if inline?.isSome then pure ""
      else pure (profileDoc (← inputFiltered member.input) profileText)
    let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
    let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
      (← mkListLit targetType (targets programE))
    let (readyCallee, heartbeats) ← memberBodyReady hooks member certificateE programE runtimeE
      idsE profileE moduleE declarationsE primitivesE functionsE targetNames fun witness =>
        s!"The body of `{member.name}`, a member of the module of `{context.f}`, is certified \
          over its generated callee (`CalleeBodyReady`) in the module of the declarations \
          `{ns ++ `callee}`s with `{context.f}` and the function map `{functionsText}`: \
          one kernel evaluation of `BodyModule.validate` under the profile \
          `{profileText}` on the witness `{witness}` \
          (`BodyModule.validate_sound`).{filteredText}"
    costs := costs.push (member.bodyReady, heartbeats)
    callees := callees ++ [(member.input,
      mkApp2 (mkConst ``Nonempty.intro [1]) (calleeType.instantiate1 member.input) readyCallee)]
  let calleesE ← forallMem inputType p callees
  -- `notExtern`, decided by the kernel, at the statement of the module theorem.
  let notExtern ← mkDecideProof notExternType
  let tail ← mkListLit inputType (members.toList.tail.map (·.input))
  let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) inputType first.input tail
  let codeE := mkConst (ns ++ `code)
  let valueE := mkApp2 (mkConst ``DeclValue.code) (mkConst ``Purity.impure) codeE
  let value := mkApp2 (mkConst ``Eq.refl [1]) (← inferType valueE) valueE
  let claimed := #[declarationsE, mkConst (ns ++ `function), mkConst (ns ++ `declaration), codeE]
  let (type, claimText, runtimeText) := match inline? with
    | some _ => (mkAppN (mkConst ``ModuleCallRefinesAt) (#[programE, runtimeE, idsE] ++ claimed),
        "EndToEnd.ModuleCallRefinesAt", "the program and the runtime of the inline-closure header, from every memory")
    | none => (mkAppN (mkConst ``ModuleCallRefines) (#[mkConst (ns ++ `program)] ++ claimed),
        "EndToEnd.ModuleCallRefines", s!"`clightModel {ns ++ `program} (EndToEnd.dispatcher {ns ++ `program})`")
  let proof := mkAppN (mkConst closing) (arguments ++
    #[calleesE, notExtern, first.input, mem, value, lookupOf first])
  let heartbeats ← hooks.addTheorem refinesName type proof
    s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the \
      impure LCNF body `{ns ++ `code}` of the declaration of `{context.f}` with the calls of \
      the module of `{context.f}` and its callees closed (`{claimText}`): in the \
      model of the top-half primitives whose calls of a member run its body, every terminating \
      run of the body entered with arguments of the parameter types is a `ClightCallRun` of the \
      function in {runtimeText} whose \
      result has the generated type of the declaration's result type (compiler IR → C refinement)."
  return costs.push (refinesName, heartbeats)

/--
The module route for `f` (see the module docstring). It adds the inputs, readiness theorems and
`CalleeBodyReady` theorems of the members and `f.certified.refines` (`certifyMembers`), and returns
the names of the theorems with the kernel's heartbeats. It throws when a member is not of the line
route or when the body validator does not certify a member's body.
-/
def certify (hooks : Hooks) (context : Context) : TermElabM (Array (Name × Nat)) := do
  let ns := certileanNamespace (← getEnv) context.f
  let (callees, costs) ← addMembers hooks context false
  let members : Array Member :=
    #[{ name := context.f, input := mkConst (ns ++ `input), ready := mkConst (ns ++ `ready),
        bodyReady := ns ++ `body_ready }] ++ callees
  return costs ++ (← certifyMembers hooks context members (ns ++ `refines))

/-- A member of the module route whose body has an object `cases` on the parameter `parameter`,
which the shaped validator certifies at the shape context that claims for that parameter the
constructor shape with the layouts of the constructors `constructors` of the inductive type
`typeName`, or, with `recursive`, the tree shape with those layouts for it and for the locals of
its object fields at the positions `recursive` (`treeLocals`), the constructor shape for each
parameter of `others`, and no shape for another local; with `tail`, the shaped validator with self
tail calls (`BodyModule.validateShapedWith true`) at that shape context. -/
structure ShapedMember where
  /-- The declaration of the member. -/
  declaration : Decl .impure
  /-- The parameter of the object `cases`. -/
  parameter : FVarId
  /-- The inductive type of the constructors. -/
  typeName : Name
  /-- The constructors whose layouts the shape context claims. -/
  constructors : List CtorInfo
  /-- The object-field indices, among the object fields of each of `constructors`, whose field
  type is `typeName` itself, when the body calls the member on such a field of `parameter` (the
  tree shape `.tree layouts recursive`); `none` for the constructor shape. -/
  recursive : Option (List Nat) := none
  /-- Whether the body calls the member itself in tail position (`Closing.selfTailCall`), a call
  that the emitter lowers to a jump to the start of the function: the body is certified at
  `tails = true`, and the member is a `SelfTailCallee` of
  `Closing.Input.shapedModuleCallRefines_of_tails_linked`. -/
  tail : Bool := false
  /-- The other parameters of object type that the shape context claims, each with the inductive
  type of its constructors and all the constructors of that type, whose layouts it claims for
  that parameter (the constructor shape): the parameters of the object `cases` in the arms of the
  object `cases` on `parameter`, or those that the member's calls pass to other shaped members. -/
  others : List (FVarId × Name × List CtorInfo) := []

/-- The shaped members of the module route (`ShapedMember`) and the search of the witnesses of
their bodies (a `ShapedWitness` and its short form) under a search context. -/
structure MemberShapes where
  /-- The shaped members. -/
  members : List ShapedMember := []
  /-- The witness of a body under a search context, or `none`. -/
  witness : Body.SearchContext → Expr → MetaM (Option (Expr × Format)) := fun _ _ => pure none
  /-- The witness of the body of a member with `ShapedMember.tail` under a search context, from
  the name of the member and its body, or `none`. -/
  tailWitness : Body.SearchContext → Name → Code .impure → MetaM (Option (Expr × Format)) :=
    fun _ _ _ => pure none
  /-- The empty links and the proof that each is a `Header.ExternLink`, for a module with a member
  with `ShapedMember.tail` or with counted members (`counted`) when the context has no links. -/
  noLinks : Option (Expr × Expr) := none
  /-- Whether the members are counted bodies: the body of every member is certified by one kernel
  evaluation of `BodyModule.validateCountedShaped` at its shape context in the signature
  (`CountedShapedReady`), and the closing theorem is
  `Closing.Input.countedShapedModuleCallRefines_of_members_linked`. -/
  counted : Bool := false

/-- The layouts of the constructors `constructors`, in order, a `List ConstructorLayout`. -/
def layoutsE (constructors : List CtorInfo) : MetaM Expr :=
  mkListLit (mkConst ``ConstructorLayout) (constructors.map fun info =>
    mkApp4 (mkConst ``ConstructorLayout.mk) (mkNatLit info.cidx) (mkNatLit info.size)
      (mkNatLit info.usize) (mkNatLit info.ssize))

/-- The expression of the shape `ObjectShape.treeAt` with no tag at the layouts of the
constructors of `entries` (as `layoutsE`), each with its positions. -/
def treeAtShapeE (entries : List (CtorInfo × List Nat)) : MetaM Expr := do
  let positionsType := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let pairs ← entries.mapM fun (info, positions) => do
    return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``ConstructorLayout) positionsType
      (mkApp4 (mkConst ``ConstructorLayout.mk) (mkNatLit info.cidx) (mkNatLit info.size)
        (mkNatLit info.usize) (mkNatLit info.ssize))
      (← mkListLit (mkConst ``Nat) (positions.map mkNatLit))
  return mkApp2 (mkConst ``ObjectShape.treeAt)
    (← mkListLit (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``ConstructorLayout)
      positionsType) pairs)
    (mkApp (mkConst ``Option.none [.zero]) (mkConst ``Nat))

/-- The shape the signature claims for the parameter of `member`: `.tree layouts recursive` when
`member.recursive = some recursive`, else `.constructor layouts`, with the layouts of
`member.constructors` (`layoutsE`). -/
def ShapedMember.shapeE (member : ShapedMember) : MetaM Expr := do
  let layouts ← layoutsE member.constructors
  match member.recursive with
  | some recursive =>
    return mkApp2 (mkConst ``ObjectShape.tree) layouts
      (← mkListLit (mkConst ``Nat) (recursive.map mkNatLit))
  | none => return mkApp (mkConst ``ObjectShape.constructor) layouts

/-- The shape context that claims for each local of `entries` its shape (an `ObjectShape`), the
first entry of a local first, and no shape for another local:
`fun localId => cond (localId == x₁) (some s₁) (… none)`; at `valueType`, the context of values
of that type of universe 0 (`List ConstructorLayout` for a `TypeContext`). -/
def shapeContextE (entries : List (FVarId × Expr)) (valueType : Expr := mkConst ``ObjectShape) :
    MetaM Expr :=
  withLocalDeclD `localId (mkConst ``FVarId) fun localId => do
    let mut value := mkApp (mkConst ``Option.none [.zero]) valueType
    for (localId', shape) in entries.reverse do
      let test ← mkAppM ``BEq.beq #[localId, mkApp (mkConst ``FVarId.mk) (toExpr localId'.name)]
      value ← mkAppM ``cond #[test, ← mkAppM ``Option.some #[shape], value]
    mkLambdaFVars #[localId] value

/-- The locals of `code` bound to an object field at a position of `recursive` of a local of
`roots` or of such a local again (`let y := proj[i] x` with `i ∈ recursive`), in the order of
the body, through its `let`, `inc`, `dec` and `cases` nodes. -/
partial def treeLocals (recursive : List Nat) (roots : List FVarId) :
    Code .impure → List FVarId
  | .let declaration next =>
      match declaration.value with
      | .oproj index objectId =>
          if recursive.contains index && roots.contains objectId then
            declaration.fvarId :: treeLocals recursive (declaration.fvarId :: roots) next
          else treeLocals recursive roots next
      | _ => treeLocals recursive roots next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => treeLocals recursive roots next
  | .cases cases => cases.alts.toList.flatMap (treeLocals recursive roots ·.getCode)
  | _ => []

/-- The locals of `code` bound to an object field of a local of `roots` at a position that
`entries` lists for the tag that the local is known to have there (`let y := proj[i] x` in the arm
`ctorAlt info` of a `cases` on `x`, with `i` among the positions of `info.cidx`), or of such a
local again, in the order of the body, through its `let`, `inc`, `dec` and `cases` nodes. Each
root comes with the tag that the enclosing alternatives know for it, `none` outside them. -/
partial def treeAtLocals (entries : List (Nat × List Nat)) (roots : List (FVarId × Option Nat)) :
    Code .impure → List FVarId
  | .let declaration next =>
      match declaration.value with
      | .oproj index objectId =>
          match roots.lookup objectId with
          | some (some tag) =>
              if ((entries.lookup tag).getD []).contains index then
                declaration.fvarId ::
                  treeAtLocals entries ((declaration.fvarId, none) :: roots) next
              else treeAtLocals entries roots next
          | _ => treeAtLocals entries roots next
      | _ => treeAtLocals entries roots next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => treeAtLocals entries roots next
  | .cases cases => cases.alts.toList.flatMap fun alternative =>
      let known := match alternative, roots.lookup cases.discr with
        | .ctorAlt info _ _, some _ => (cases.discr, some info.cidx) :: roots
        | _, _ => roots
      treeAtLocals entries known alternative.getCode
  | _ => []

/-- The locals of the object fields of the parameter of the member `member` with the tree shape
(`ShapedMember.recursive`) at its recursive positions, and of those locals again (`treeLocals`),
which have the tree shape too; `[]` for the constructor shape. -/
def ShapedMember.treeFields (member : ShapedMember) : List FVarId :=
  match member.recursive, member.declaration.value with
  | some recursive, .code code => treeLocals recursive [member.parameter] code
  | _, _ => []

/-- The locals that the shape context of the member `member` claims (`addSignature`): its
parameter, its tree fields (`ShapedMember.treeFields`) and its other claimed parameters
(`ShapedMember.others`). -/
def ShapedMember.claimedLocals (member : ShapedMember) : List FVarId :=
  member.parameter :: member.treeFields ++ member.others.map (·.1)

/-- The signature `f.certified.signature` of the module of `f` with the shaped members `members`:
the shape context `f.certified.callee.g.shapes` of each shaped member `g` (`ShapedMember`), added
here, for the name of `g`, no shape for another name, and no result shape. -/
def addSignature (hooks : Hooks) (f : Name) (members : List ShapedMember) : TermElabM Expr := do
  let ns := certileanNamespace (← getEnv) f
  let noShape := mkApp (mkConst ``Option.none [.zero]) (mkConst ``ObjectShape)
  let mut entries : Array (Name × Expr) := #[]
  for member in members do
    let name := member.declaration.name
    let shapesName := ns ++ `callee ++ name ++ `shapes
    let shapeE ← member.shapeE
    -- With the tree shape, the locals of the object fields of the parameter at its recursive
    -- positions, and of those locals again, have it too (`treeLocals`).
    let fields := member.treeFields
    let claim : String := match member.recursive with
      | some recursive => s!"the parameter `{member.parameter.name}` of the object `cases` of \
          its body and the locals {fields.map (·.name)} of its object projections at the \
          positions {recursive} of the parameter and of those locals have the tree shape with \
          the layouts of the constructors {member.constructors.map (·.name)} of \
          `{member.typeName}` and those positions (`ObjectShape.tree`)"
      | none => s!"the parameter `{member.parameter.name}` of the object `cases` of its body \
          has the constructor shape with the layouts of the constructors \
          {member.constructors.map (·.name)} of `{member.typeName}` \
          (`ObjectShape.constructor`)"
    let others ← member.others.mapM fun (localId, _, constructors) => do
      return (localId, mkApp (mkConst ``ObjectShape.constructor) (← layoutsE constructors))
    let otherClaim : String := String.join (member.others.map fun (localId, typeName, all) =>
      s!"; the parameter `{localId.name}` has the constructor shape with the layouts of the \
        constructors {all.map (·.name)} of `{typeName}`")
    hooks.addDefinition shapesName (mkConst ``ShapeContext)
      (← shapeContextE ((member.parameter :: fields).map (·, shapeE) ++ others))
      s!"The shape context of `{name}`, a member of the module of `{f}` on the shaped route: \
        {claim}{otherClaim}; no other local has a shape."
    entries := entries.push (name, mkConst shapesName)
  let localsE ← withLocalDeclD `name (mkConst ``Name) fun nameE => do
    let mut value ← withLocalDeclD `localId (mkConst ``FVarId) fun localId =>
      mkLambdaFVars #[localId] noShape
    for (name, shapesE) in entries.reverse do
      value ← mkAppM ``cond #[← mkAppM ``BEq.beq #[nameE, toExpr name], shapesE, value]
    mkLambdaFVars #[nameE] value
  let resultE ← withLocalDeclD `name (mkConst ``Name) fun nameE => mkLambdaFVars #[nameE] noShape
  let signatureName := ns ++ `signature
  hooks.addDefinition signatureName (mkConst ``ShapeSignature)
    (mkApp2 (mkConst ``ShapeSignature.mk) localsE resultE)
    s!"The shape signature of the module of `{f}` on the shaped route: the shape contexts \
      {entries.toList.map fun (_, shapesE) => shapesE.constName!} of the members \
      {entries.toList.map (·.1)}, no shape for the locals of another member, and no result \
      shape."
  return mkConst signatureName

/-- The shape context of `member` in the signature `signatureE`: `signatureE.locals` at the name of
its declaration. -/
def memberShapesE (signatureE : Expr) (member : Member) : Expr :=
  mkApp2 (mkConst ``ShapeSignature.locals) signatureE
    (mkApp2 (mkConst ``Signature.name) (mkConst ``Purity.impure)
      (mkApp2 (mkConst ``Decl.toSignature) (mkConst ``Purity.impure)
        (mkApp (mkConst ``Closing.Input.declaration) member.input)))

/-- The theorem `member.bodyReady` that the body of `member` is certified over its generated
callee `Closing.Input.LineCalleeReady.callee` at the program `programE` and the runtime interface
`runtimeE`, at the shape context of its name in the signature `signatureE`: `ShapedBodyReady`
from one kernel evaluation of `BodyModule.validateShaped` (`BodyModule.validateShaped_sound`),
or, with `tail`, `ShapedBodyReadyWith` at `tails = true` from one kernel evaluation of
`BodyModule.validateShapedWith true` (`BodyModule.validateShapedWith_sound`), under the profile
`profileE`, the call table `moduleE`, the object-tag layer `layerE` and the shaped calls `callsE`
on the witness of `witness` with the call targets `targetNames`, without node checks, else with
them, with its docstring `doc` of the short form of the witness; with the kernel's heartbeats.
With `counted`, it is `CountedShapedReady` from one kernel evaluation of
`BodyModule.validateCountedShaped` (`BodyModule.validateCountedShaped_sound`) on the witness of the
search at `counted = true`, without the shaped calls. It throws when there is no witness or the
kernel rejects both. -/
def memberShapedReady (hooks : Hooks) (member : Member) (tail : Bool)
    (certificateE programE runtimeE idsE profileE moduleE layerE callsE declarationsE primitivesE
      functionsE signatureE : Expr)
    (targetNames : Array (Option Name))
    (witness : Body.SearchContext → Expr → MetaM (Option (Expr × Format)))
    (doc : Format → String) (counted : Bool := false) : TermElabM Nat := do
  let calleeE ← generatedCalleeE true member.input member.ready programE runtimeE
  let codeE := mkApp (mkConst ``Closing.Input.code) member.input
  let shapesE := memberShapesE signatureE member
  let searchContext : Body.SearchContext :=
    { profile := profileE, module := moduleE, P := declarationsE, callee := calleeE,
      targetNames, checkNodes := false, counted }
  let type ← if counted then
      mkAppM ``CountedShapedReady
        #[certificateE, programE, runtimeE, idsE, declarationsE, primitivesE, functionsE, calleeE,
          shapesE, codeE]
    else if tail then
      mkAppM ``ShapedBodyReadyWith
        #[certificateE, programE, runtimeE, idsE, declarationsE, primitivesE, functionsE, calleeE,
          shapesE, mkConst ``Bool.true, codeE]
    else
      mkAppM ``ShapedBodyReady
        #[certificateE, programE, runtimeE, idsE, declarationsE, primitivesE, functionsE, calleeE,
          shapesE, codeE]
  let mut heartbeats? := none
  for checkNodes in [false, true] do
    let some (witnessE, text) ← witness { searchContext with checkNodes } codeE | continue
    let valid ← if counted then
        mkAppM ``BodyModule.validateCountedShaped
          #[profileE, moduleE, layerE, shapesE, declarationsE, calleeE, witnessE, codeE]
      else if tail then
        mkAppM ``BodyModule.validateShapedWith
          #[mkConst ``Bool.true, profileE, moduleE, layerE, shapesE, declarationsE, callsE,
            calleeE, witnessE, codeE]
      else
        mkAppM ``BodyModule.validateShaped
          #[profileE, moduleE, layerE, shapesE, declarationsE, callsE, calleeE, witnessE, codeE]
    let goal ← mkFreshExprMVar type
    Body.applyWith goal.mvarId!
      (if counted then ``BodyModule.validateCountedShaped_sound
        else if tail then ``BodyModule.validateShapedWith_sound
        else ``BodyModule.validateShaped_sound)
      #[← mkExpectedTypeHint
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
        (← mkEq valid (mkConst ``Bool.true))]
    let value ← instantiateMVars goal
    if let some heartbeats ← attempt? (limits := false)
        (hooks.addTheorem member.bodyReady type value (doc text)) (stepFails member.bodyReady ·) then
      heartbeats? := some heartbeats
      break
  let some heartbeats := heartbeats?
    | throwError "the shaped validator does not certify the body of the member {member.name}"
  return heartbeats

/-- The callees of a body of the shaped route on the module route
(`Closing.Input.shapedModuleCallRefines_of_validateShaped`, or, with shaped members,
`Closing.Input.shapedModuleCallRefines_of_members`): the members of the module of `f` other than
`f`, and the arguments of that theorem from them. -/
structure ShapedMembers where
  /-- `Closing.Input.shapedModuleCallRefines_of_validateShaped` applied to the input of `f`, its
  inline-closure proof, the members, `callees` and `notExtern`; with shaped members,
  `Closing.Input.shapedModuleCallRefines_of_members` applied to them, the signature, `callees`,
  `notExtern`, `primResults` and `moduleChecked`; with self tail recursive shaped members,
  `Closing.Input.shapedModuleCallRefines_of_tails_linked` applied to them, the links, the
  `SelfTailCallee`s, `tailsReady`, `unique` and `mapped` before `callees`. -/
  refines : Expr
  /-- The call table over `Closing.moduleFunctions` of the members: one target per member. -/
  table : Expr
  /-- The names of the call targets, in order. -/
  targetNames : Array (Option Name)
  /-- The theorems added and the kernel's heartbeats of each. -/
  theorems : Array (Name × Nat)
  /-- Whether a member is shaped: `refines` is `Closing.Input.shapedModuleCallRefines_of_members`.
  -/
  shaped : Bool := false
  /-- Whether, with shaped members, the module is linked with the header targets of the context:
  `refines` is `Closing.Input.shapedModuleCallRefines_of_members_linked`. -/
  linked : Bool := false
  /-- Whether a shaped member has a self call in tail position (`ShapedMember.tail`): `refines` is
  `Closing.Input.shapedModuleCallRefines_of_tails_linked`, and `linked` holds. -/
  tails : Bool := false
  /-- Whether `f` is itself a shaped member with a self call (`ShapedMember.tail` at the name of
  `f`): the module has `f` as its first member, then the other members, and `refines` is
  `Closing.Input.shapedModuleCallRefines_of_tail_linked` applied to all its premises, the claim
  of `f` itself, with no check of the body of `f` beyond that of the member. -/
  self : Bool := false
  /-- Whether the members are counted bodies (`MemberShapes.counted`): `refines` is
  `Closing.Input.countedShapedModuleCallRefines_of_members_linked`, and `linked` holds. -/
  counted : Bool := false

/--
The callees of `f` on the shaped route (see the module docstring of `Tactic.Certify.Shaped`): for
`inputE`, the input of `f` evaluated with the inline-closure header, `readyE`, its line readiness, `inlineE`, its
proof `inputE.inlineClosure = true`, and `others`, the members of the module other than `f` with their inputs at that
header and their line readiness (as from `addMembers`), the route adds `bodyReady` of each: the body of the member
is certified over its generated callee at `Closing.Input.headerProgram` and `Closing.Input.headerRuntime` in the
module of the members (`f` is not a member), by one kernel evaluation of `BodyModule.validate`
under the profile `BodyProfile.header`. The members' `ReadyCallee`s come from
`Closing.Input.LineCalleeReady.readyCallee`, and `notExtern` is decided by the kernel.

With shaped members (`shaped`), the route adds the signature `f.certified.signature`
(`addSignature`), certifies the body of each shaped member by one kernel evaluation of
`BodyModule.validateShaped` at its shape context in the signature (`memberShapedReady`), and the
module by one kernel evaluation of `checkModule` (`f.certified.module_checked`), for
`Closing.Input.shapedModuleCallRefines_of_members`: each shaped member is a `ShapedCallee`
(`Closing.Input.LineCalleeReady.shapedCallee`), each other member an `EntriesCallee`
(`ReadyCallee.entriesCallee`), and `primResults` holds by `rfl`, since the signature claims no
result shape. With shaped members and the links of the context (`Context.links?`), the call table
has the header targets after the members' (`Context.headerTargets`), the function map is
`Closing.moduleLinkedFunctions` over the links, and the closing theorem is
`Closing.Input.shapedModuleCallRefines_of_members_linked`. With a shaped member that calls itself
in tail position (`ShapedMember.tail`), its body is certified at `tails = true` by one kernel
evaluation of `BodyModule.validateShapedWith true` on the witness of `MemberShapes.tailWitness`,
the member is a `SelfTailCallee` (`selfTailCalleeE`) whose located body holds on shaped entries
(`shapedModuleBodyE`), the members have distinct names, decided by the kernel
(`Closing.Input.declaration_unique`), and the closing theorem is
`Closing.Input.shapedModuleCallRefines_of_tails_linked`, at the links of the context or, without
them, at `MemberShapes.noLinks`. When `f` is itself a shaped member with `ShapedMember.tail`
(`ShapedMembers.self`), the module has `f` as its first member, with the input `inputE` and the
readiness `readyE`, then the other members, and the closing theorem is
`Closing.Input.shapedModuleCallRefines_of_tail_linked` at the `SelfTailCallee` of `f`, its
membership and the equations of its declaration, body and lowering by `rfl`: the claim of `f`.
With counted members (`MemberShapes.counted`), the body of every member is certified by one kernel
evaluation of `BodyModule.validateCountedShaped` at its shape context in the signature
(`memberShapedReady` with `counted`), each member is a generated callee of its declaration
(`Closing.Input.LineCalleeReady.exists_countedShapedCallee`), and the closing theorem is
`Closing.Input.countedShapedModuleCallRefines_of_members_linked`, at the links of the context or,
without them, at `MemberShapes.noLinks`; the members have no self tail call.
It throws when `f` reaches no other definition and is no such member, or when a validator does not certify the
body of a member (as when it calls `f` and is not `f`).
-/
def shapedMembers (hooks : Hooks) (context : Context) (others : Array Member) (inputE readyE inlineE : Expr)
    (shaped : MemberShapes := {}) : TermElabM ShapedMembers := do
  let ns := certileanNamespace (← getEnv) context.f
  let inputType := mkConst ``Closing.Input
  -- A body that is a shaped member with a self call: the module of `f`, `f` first, then the
  -- other members.
  let self := shaped.members.any fun member =>
    member.tail && member.declaration.name == context.f
  let members := if self then
      #[{ name := context.f, input := inputE, ready := readyE,
          bodyReady := ns ++ `callee ++ context.f ++ `body_ready }] ++ others
    else others
  if members.isEmpty then throwError "shaped: {context.f} reaches no other definition"
  let mut costs := #[]
  let memberInputs := members.toList.map (·.input)
  let membersE ← mkListLit inputType memberInputs
  -- With counted members, every member is certified by the counted validator, at the shape
  -- context of its name in the signature.
  let counted := shaped.counted
  let withShapes := !shaped.members.isEmpty || counted
  -- With a shaped member that calls itself in tail position, the closing theorem with
  -- `SelfTailCallee`s.
  let withTails := withShapes && shaped.members.any (·.tail)
  if counted && withTails then
    throwError "shaped: counted members of {context.f} with a self tail recursive member"
  let tailMember (member : Member) : Bool :=
    shaped.members.any fun shapedMember =>
      shapedMember.tail && shapedMember.declaration.name == member.name
  let signatureE? ← if withShapes then some <$> addSignature hooks context.f shaped.members
    else pure none
  -- With shaped members, the links of the header targets of the context, if any; with a self
  -- tail recursive member, else the empty links.
  let links? := if withTails || counted then context.links? <|> shaped.noLinks
    else if withShapes then context.links? else none
  if (withTails || counted) && links?.isNone then
    throwError "shaped: no links for the module of {context.f}, with a self tail recursive member \
      or counted members"
  -- With self tail recursive members, the type of their `SelfTailCallee`s and those, in the order
  -- of the members.
  let (refinesE, tailType, tailsList) ← match signatureE?, links? with
    | some signatureE, some (links, linked) => do
      if withTails then
        let partialE := mkAppN (mkConst (if self then
            ``Closing.Input.shapedModuleCallRefines_of_tail_linked
          else ``Closing.Input.shapedModuleCallRefines_of_tails_linked))
          #[inputE, inlineE, membersE, signatureE, links, linked]
        let .forallE _ tailsType _ _ ← inferType partialE
          | throwError "shaped: unexpected statement of the module route's closing theorem"
        let tailType := tailsType.appArg!
        let tailsList ← (members.toList.filter tailMember).mapM fun member =>
          selfTailCalleeE member tailType.appFn!.appArg! tailType.appArg!
        pure (mkApp partialE (← mkListLit tailType tailsList), tailType, tailsList)
      else
        pure (mkAppN (mkConst (if counted then
            ``Closing.Input.countedShapedModuleCallRefines_of_members_linked
          else ``Closing.Input.shapedModuleCallRefines_of_members_linked))
          #[inputE, inlineE, membersE, signatureE, links, linked], default, [])
    | some signatureE, none =>
      pure (mkAppN (mkConst ``Closing.Input.shapedModuleCallRefines_of_members)
        #[inputE, inlineE, membersE, signatureE], default, [])
    | none, _ => pure (mkAppN (mkConst ``Closing.Input.shapedModuleCallRefines_of_validateShaped)
        #[inputE, inlineE, membersE], default, [])
  -- The statement `p` of each member in `callees` and its arguments, the arguments of
  -- `BodyModule.validateShaped` in `checked` and the statements of `notExtern` and, with shaped
  -- members, of `primResults` and `moduleChecked`; with self tail recursive members, `p member`
  -- is `(∀ f ∈ tails, member.declaration.name ≠ f.callee.declaration.name) → Nonempty …`, after
  -- the statements of `tailsReady`, `unique` and `mapped`. None depends on the other premises.
  let offset := if withTails then 3 else 0
  let premiseCount := offset + if withShapes then 15 else 11
  -- With `self`, the premises up to `moduleChecked` are those of the closing theorem at every
  -- member, read from it with the same arguments.
  let premisesE := if self then mkAppN
      (mkConst ``Closing.Input.shapedModuleCallRefines_of_tails_linked) refinesE.getAppArgs
    else refinesE
  let (p, calleeArguments, checkedArguments, statements, tailStatements) ←
    forallBoundedTelescope (← inferType premisesE) (some premiseCount) fun binders _ => do
      unless binders.size == premiseCount do
        throwError "shaped: unexpected statement of the module route's closing theorem"
      let calleesType ← inferType binders[offset]!
      let p ← forallBoundedTelescope calleesType (some 2) fun memberBinders premise => do
        let some member := memberBinders[0]?
          | throwError "shaped: unexpected premise of the module route's closing theorem"
        mkLambdaFVars #[member] premise
      -- With counted members, the premise is `∃ callee, … ∧ … ∧ … ∧ CountedShapedReady …`, whose
      -- arguments before the callee do not depend on it.
      let calleeType ← forallTelescope calleesType fun _ nonempty =>
        pure (if counted then nonempty.appArg!.bindingBody!.appArg!.appArg!.appArg!
          else if withShapes then nonempty.appArg!.appArg! else nonempty.appArg!)
      let some (_, lhs, _) := (← inferType binders.back!).eq?
        | throwError "shaped: the premise of the module route's closing theorem is not an equation"
      let statements ← (List.range (if withShapes then 3 else 1)).mapM fun i =>
        inferType binders[offset + i + 1]!
      let tailStatements ← (List.range offset).mapM fun i => inferType binders[i]!
      pure (p, calleeType.getAppArgs, lhs.getAppArgs, statements, tailStatements)
  -- `ShapedCallee` has the signature before the declaration, and `CountedShapedReady` the
  -- callee, the shape context and the body after the function map.
  let shift := if counted then 2 else if withShapes then 1 else 0
  let count := calleeArguments.size
  unless count ≥ 8 + shift && checkedArguments.size ≥ 9 do
    throwError "shaped: unexpected premise of the module route's closing theorem"
  let argument (i : Nat) := calleeArguments[count - i - shift]!
  let certificateE := argument 8
  let programE := argument 7
  let runtimeE := argument 6
  let idsE := argument 5
  let declarationsE := argument 4
  let primitivesE := argument 3
  let functionsE := argument 2
  let checkedCount := checkedArguments.size
  -- `BodyModule.validateCountedShapedWith` has the tails and the leaf check before the profile
  -- and no shaped calls.
  let profileE := checkedArguments[checkedCount - (if counted then 8 else 9)]!
  let layerE := checkedArguments[checkedCount - (if counted then 6 else 7)]!
  let callsE := if counted then mkConst ``Unit.unit else checkedArguments[checkedCount - 4]!
  if (#[p, certificateE, programE, runtimeE, idsE, declarationsE, primitivesE, functionsE,
      profileE, layerE, callsE] ++ statements ++ tailStatements).any (·.hasFVar) then
    throwError "shaped: the premises of the module route's closing theorem depend on each other"
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
  let headerTargets := if links?.isSome then context.headerTargets programE functionsE namesNodupE
    else []
  let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
    (← mkListLit targetType ((← memberTargets members functionsE namesNodupE) programE ++
      headerTargets))
  let targetNames := members.map (fun member => some member.name) ++
    (if links?.isSome then context.headerNames else #[])
  let functionsText := if links?.isSome then "Closing.moduleLinkedFunctions"
    else "Closing.moduleFunctions"
  let calleeNs := ns ++ `callee
  let mut callees : List (Expr × Expr) := []
  -- The self tail recursive members, their indices among the members and their
  -- `SelfTailCallee`s.
  let mut tailEntries : Array (Member × Nat × Expr) := #[]
  for (member, k) in members.toList.zipIdx do
    if counted then
      -- A counted member: its body by the counted validator, and its generated callee.
      let some signatureE := signatureE?
        | throwError "shaped: counted members without a signature"
      let heartbeats ← memberShapedReady hooks member false certificateE programE runtimeE idsE
        profileE moduleE layerE callsE declarationsE primitivesE functionsE signatureE targetNames
        shaped.witness (counted := true) fun witness =>
          s!"The body of `{member.name}`, a callee of `{context.f}` on the shaped route, is \
            certified over its generated callee at the program and the runtime interface of the \
            inline-closure header at its shape context in `{ns ++ `signature}` \
            (`CountedShapedReady`) in the module of the declarations `{calleeNs}`s and the \
            function map `{functionsText}`: one kernel evaluation of \
            `BodyModule.validateCountedShaped` under the profile `BodyProfile.header` on the \
            witness `{witness}` (`BodyModule.validateCountedShaped_sound`)."
      costs := costs.push (member.bodyReady, heartbeats)
      callees := callees ++ [(member.input,
        mkAppN (mkConst ``Closing.Input.LineCalleeReady.exists_countedShapedCallee)
          #[member.input, member.ready, programE, runtimeE, idsE, declarationsE, primitivesE,
            functionsE, memberShapesE signatureE member, lookupOf member,
            mkConst member.bodyReady])]
      continue
    let premise := (mkApp p member.input).headBeta
    let nonemptyType := if withTails then premise.bindingBody! else premise
    let calleeType := nonemptyType.appArg!
    let shapedMember? := shaped.members.find? (·.declaration.name == member.name)
    let tail := withTails && tailMember member
    let (callee?, heartbeats) ← match shapedMember?, signatureE? with
      | some shapedMember, some signatureE =>
        let witness : Body.SearchContext → Expr → MetaM (Option (Expr × Format)) :=
          match tail, shapedMember.declaration.value with
          | true, .code code => fun search _ => shaped.tailWitness search member.name code
          | _, _ => shaped.witness
        let (readyText, validator, soundness) := if tail then
            ("`ShapedBodyReadyWith` at `tails = true`", "BodyModule.validateShapedWith true",
              "BodyModule.validateShapedWith_sound")
          else ("`ShapedBodyReady`", "BodyModule.validateShaped", "BodyModule.validateShaped_sound")
        let heartbeats ← memberShapedReady hooks member tail certificateE programE
          runtimeE idsE profileE moduleE layerE callsE declarationsE primitivesE functionsE
          signatureE targetNames witness fun witness =>
            s!"The body of `{member.name}`, a callee of `{context.f}` on the shaped route, is \
              certified over its generated callee at the program and the runtime interface of \
              the inline-closure header at its shape context in `{ns ++ `signature}` \
              ({readyText}) in the module of the declarations `{calleeNs}`s and the \
              function map `{functionsText}`: one kernel evaluation of \
              `{validator}` under the profile `BodyProfile.header` on the witness \
              `{witness}` (`{soundness}`)."
        if tail then pure ((none : Option Expr), heartbeats)
        else
          let shapedCallee := mkAppN (mkConst ``Closing.Input.LineCalleeReady.shapedCallee)
            #[member.input, member.ready, programE, runtimeE, idsE, declarationsE, primitivesE,
              functionsE, signatureE, lookupOf member, mkConst member.bodyReady]
          pure (some (mkApp3 (mkConst ``Sum.inr [0, 0]) calleeType.appFn!.appArg!
            calleeType.appArg! shapedCallee), heartbeats)
      | _, _ =>
        let (readyCallee, heartbeats) ← memberBodyReady hooks member certificateE programE
          runtimeE idsE profileE moduleE declarationsE primitivesE functionsE targetNames
          fun witness =>
            s!"The body of `{member.name}`, a callee of `{context.f}` on the shaped route, is \
              certified over its generated callee at the program and the runtime interface of \
              the inline-closure header (`CalleeBodyReady`) in the module of the declarations \
              `{calleeNs}`s and the function map `{functionsText}`: one kernel \
              evaluation of `BodyModule.validate` under the profile `BodyProfile.header` on the \
              witness `{witness}` (`BodyModule.validate_sound`)."
        if withShapes then
          let entriesCallee ← mkAppM ``ReadyCallee.entriesCallee #[readyCallee]
          let .forallE _ inputEq _ _ ← whnfR (← inferType entriesCallee)
            | throwError "shaped: unexpected statement of ReadyCallee.entriesCallee"
          let some (_, _, right) := inputEq.eq?
            | throwError "shaped: unexpected premise of ReadyCallee.entriesCallee"
          pure (some (mkApp3 (mkConst ``Sum.inl [0, 0]) calleeType.appFn!.appArg!
            calleeType.appArg! (mkApp entriesCallee (← mkExpectedTypeHint (← mkEqRefl right)
              inputEq))), heartbeats)
        else pure (some readyCallee, heartbeats)
    costs := costs.push (member.bodyReady, heartbeats)
    match callee? with
    | some callee =>
      let intro := mkApp2 (mkConst ``Nonempty.intro [1]) calleeType callee
      callees := callees ++ [(member.input,
        if withTails then mkLambda `distinct .default premise.bindingDomain! intro else intro)]
    | none =>
      -- A self tail recursive member: the premise names it, so `distinct` gives `False`.
      let t := tailEntries.size
      let some tailE := tailsList[t]?
        | throwError "shaped: no self tail callee of the member {member.name}"
      tailEntries := tailEntries.push (member, k, tailE)
      callees := callees ++
        [(member.input, ← tailAbsurd premise.bindingDomain! nonemptyType tailType tailsList t)]
  let calleesE ← forallMem inputType p callees
  let some notExternType := statements.head?
    | throwError "shaped: unexpected statement of the module route's closing theorem"
  let notExtern ← mkDecideProof notExternType
  let mut refines := refinesE
  if let [tailsReadyType, uniqueType, mappedType] := tailStatements then
    let some signatureE := signatureE?
      | throwError "shaped: self tail recursive members without a signature"
    -- A proof of a premise `∀ f ∈ tails, q f` from a proof of `q f` for each tail.
    let overTails (premise : Expr) (proofOf : Member × Nat × Expr → MetaM Expr) :
        MetaM Expr := do
      forallMem tailType (← memPredicate premise) (← tailEntries.toList.mapM fun entry => do
        return (entry.2.2, ← proofOf entry))
    let tailsReadyE ← overTails tailsReadyType fun (member, _, tailE) =>
      shapedModuleBodyE tailE certificateE tailType.appFn!.appArg! tailType.appArg! idsE
        declarationsE signatureE primitivesE functionsE member.bodyReady
    let .forallE _ namesNodupType _ _ ← Meta.instantiateForall
        (← inferType (mkConst ``Closing.Input.declaration_unique)) #[membersE]
      | throwError "shaped: unexpected statement of Closing.Input.declaration_unique"
    let namesNodup ← mkDecideProof namesNodupType
    let uniqueE ← overTails uniqueType fun (member, k, _) => do
      return mkAppN (mkConst ``Closing.Input.declaration_unique)
        #[membersE, namesNodup, member.input, ← memAt inputType memberInputs k]
    let mappedE ← overTails mappedType fun (member, _, _) => pure (lookupOf member)
    refines := mkApp3 refines tailsReadyE uniqueE mappedE
  refines := mkApp2 refines calleesE notExtern
  if let [_, primResultsType, moduleCheckedType] := statements then
    -- `signature.result name = none` for every name, by `rfl`.
    let primResults ← forallTelescope primResultsType fun binders equation => do
      let some (_, _, right) := equation.eq?
        | throwError "shaped: unexpected statement of primResults"
      mkLambdaFVars binders (← mkExpectedTypeHint (← mkEqRefl right) equation)
    let checkedName := ns ++ `module_checked
    let heartbeats ← hooks.addTheorem checkedName moduleCheckedType
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      s!"The bodies of the members `{calleeNs}`s of the module of `{context.f}` pass the shape \
        checker under the signature `{ns ++ `signature}`: one kernel evaluation of \
        `checkModule` to `true`."
    costs := costs.push (checkedName, heartbeats)
    refines := mkApp2 refines primResults (mkConst checkedName)
  if self then
    -- The `SelfTailCallee` of `f`, its membership in the tails and of the input in the members,
    -- and the equations of its declaration, body and lowering, by `rfl`.
    let some (_, _, tailE) := tailEntries[0]?
      | throwError "shaped: no self tail callee of {context.f}"
    refines := mkAppN refines
      #[tailE, ← memAt tailType tailsList 0, ← memAt inputType memberInputs 0]
    for _ in [0:3] do
      let .forallE _ equation _ _ ← whnfR (← inferType refines)
        | throwError "shaped: unexpected statement of the closing theorem of {context.f}"
      let some (_, lhs, _) := equation.eq?
        | throwError "shaped: unexpected premise {equation}"
      refines := mkApp refines (← mkExpectedTypeHint (← mkEqRefl lhs) equation)
  return { refines, table := moduleE, targetNames, theorems := costs, shaped := withShapes,
           linked := links?.isSome, tails := withTails, self, counted }

end CertiLean.Tactic.Certify.Module
