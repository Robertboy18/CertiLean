/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Route.Callee
public import CertiLean.Tactic.Certify.Built.Claim
public import CertiLean.Tactic.Certify.RunCheck
public import CertiLean.Tactic.Certify.Selected
public import CertiLean.Tactic.Certify.Shaped

/-!
# Claims at any memory that ask less of the whole heap

The claim `f.certified.refines` of the counted route holds at every memory in which the counts of all objects are in
order (`CountsReady`), the big numbers are those of the ghost (`MpzTied`) and every object that is not a constructor has
its tag (`OtherHeaders`). Many small bodies need none of this. `addAnyMemory` states `f.certified.refines_any_memory`
for them, in one of two ways:

* A body that touches no count and no object tag, such as that of `Bool.and`, goes to the validator without shapes, and
  so do its callees (`plain?`). The claim has no premise.
* A body that reads the tag of a constructor object, such as that of `List.isEmpty`, goes to the shape checker
  (`Shaped.certify?`). The premises of the claim are on the arguments. `f.certified.refines_selected` has no premise,
  when the body begins with a `cases` that gives the shape of its discriminant (`withoutShapes`). A body that adds
  references keeps `CountsReady` as its one premise on the heap. These claims relate the arguments of the C function to
  those of all parameters, and the C function has none for a void parameter. They would say nothing there, so a function
  with a void parameter has no such claim.
-/

public meta section

namespace CertiLean.Tactic.Certify.CountedRoute

open Lean Meta CertiLean.EmitC CertiLean.EndToEnd
open Lean.Compiler.LCNF (Code Decl)

/-- The candidate of the shape checker for `f`, the definition `index` of `evaluation`: that of `Shaped.candidate?`; or
a body that returns the result of its one call, which passes a parameter to a shaped member; or a body that calls
itself (`Shaped.selfCandidate?`). The members of a single call have the form of those that call themselves in tail
position (`Module.ShapedMember.tail`), the one that `withoutShapes` can check again without shapes. -/
private def candidate? (evaluation : Evaluation) (f : Name) (index : Nat) (declaration : Decl .impure)
    (code : Code .impure) : MetaM (Option Shaped.Candidate) := do
  let (targets, members) ← Shaped.moduleTargets evaluation f
  let candidate? ← Shaped.candidate? declaration.params code targets (scalarReads := true) (members := members)
  if candidate?.isSome then return candidate?.filter (!·.countedMembers)
  if code matches .let _ (.return _) then
    let others ← Shaped.memberClaims declaration.params members code []
    let some (discriminant, _) := others.head? | return none
    return some { discriminant, constructors := [], others, members := members.map ({ · with tail := true }) }
  if (Module.members? evaluation index).any (·.length != targets.size + 1) then return none
  Shaped.selfCandidate? declaration (callees := targets) (members := members)

/-- The members of a module that the validator may take without shapes: the definition `index` of `evaluation` and what
it calls, with the calls of functions of `lean.h` that have a header row or are a conversion. `none` when a body releases
or adds a reference, when its C code reads the tag of an object, or when the search for a witness leaves a hole. -/
private def plain? (evaluation : Evaluation) (index : Nat) (inputE : Expr) :
    MetaM (Option (List Nat × List Calls.HeaderNode)) := do
  let some members := Module.members? evaluation index (alone := true) | return none
  let definitions := members.filterMap (evaluation.definitions[·]?)
  let bodies := definitions.filterMap fun definition => match definition.declaration.value with
    | .code code => some code
    | .extern _ => none
  unless bodies.length == members.length && bodies.all Module.persistentCounts do return none
  let readsTag := definitions.any fun definition => match Calls.statementCalls definition.lowered.function.body with
    | .ok calls => calls.contains (LP64ClightContext.sourceIdentifier "lean_obj_tag")
    | .error _ => true
  if readsTag then return none
  let headers ← Calls.lineHeaders evaluation index inputE
  let targets := definitions.map (some ·.declaration.name) ++ headers.map (some ·.row.function)
  return if ← Module.holeFree targets.toArray bodies then some (members, headers) else none

/-- Adds the claims of `f` at any memory that ask less of the whole heap than `f.certified.refines`, and nothing for a
body that needs it:

* `f.certified.refines_any_memory`: without a premise when the validator takes the body without shapes (`plain?`), or
  from every memory in which the arguments are objects with the tags and sizes that `f.certified.shapes` lists, when the
  shape checker takes it and no parameter is void. The shape checker also gives the next claims;
* `f.certified.typed`, the same with the inductive types of the arguments in place of the shapes;
* `f.certified.refines_selected`, without a premise, or `f.certified.refines_tag`, for a body with a default arm or
  one that adds references, where the discriminant is a constructor or a boxed word below `2 ^ 32`.

The members of the module are those of the counted route, with its inputs and its checks. -/
def addAnyMemory (hooks : Module.Hooks) (context : Module.Context) (ns : Name) (inputE : Expr) :
    Elab.TermElabM Unit := do
  let { f, evaluation, evaluationE, members, .. } := context
  -- The second decision of the route, in a namespace of its own, looks only for the claims of the counted route.
  unless ns == certileanNamespace (← getEnv) f do return
  let some index := members.head? | return
  let some { declaration, .. } := evaluation.definitions[index]? | return
  let .code code := declaration.value | return
  let sameEvaluation ← mkEqRefl evaluationE
  -- The counted route has checked the definition `name`, with its theorems under `scope`. Only the form of its body is
  -- new.
  let addLineReady (name scope : Name) (input : Expr) : Elab.TermElabM Name := do
    let ready := scope ++ `line_ready
    discard <| hooks.addTheorem ready (mkApp (mkConst ``Closing.Input.LineCalleeReady) input)
      (mkApp5 (mkConst ``Closing.Input.RouteCalleeReady.lineCalleeReady) input (mkConst (scope ++ `ready)) evaluationE
        sameEvaluation RunCheck.trueRefl)
      s!"The body of `{name}` is one of the line route of the validator (`Closing.Input.LineCalleeReady`)."
    return ready
  let otherMembers (members : List Nat) (checked : Name) : Elab.TermElabM (Array Module.Member) :=
    (members.toArray.erase index).mapM fun j => do
      let some definition := evaluation.definitions[j]? | throwError "no definition {j}"
      let name := definition.declaration.name
      let scope := certificateChild (ns ++ `callee) name
      let input := mkConst (scope ++ `input)
      return { name, input, ready := mkConst (← addLineReady name scope input), bodyReady := scope ++ checked }
  let claim := ns ++ `refines_any_memory
  let stated (add : Elab.TermElabM Unit) : Elab.TermElabM Bool :=
    attemptOr (do add; return true) fun error => do claimFails claim error; return false
  if let some (members, headers) ← plain? evaluation index inputE then
    let added ← stated do
      let own :=
        { name := f, input := inputE, ready := mkConst (← addLineReady f ns inputE), bodyReady := ns ++ `plain_ready }
      let (linksE, linkedE) ← Calls.headerLinks headers
      discard <| Module.certifyMembers hooks
        { context with
          members, headerNames := (headers.map (some ·.row.function)).toArray
          headerTargets := fun program functions namesNodup => headers.map (·.target program functions namesNodup)
          links? := some (linksE, Calls.externLinked headers linksE linkedE) }
        (#[own] ++ (← otherMembers members `plain_ready)) claim (some RunCheck.trueRefl)
    if added then return
  -- At a void parameter the claims of the shape checker would hold of every C function.
  if declaration.params.any (·.type.isVoid) then return
  let some candidate ← candidate? evaluation f index declaration code | return
  let readyName := ns ++ `line_ready
  let module? := (Module.members? evaluation index candidate.selfModule).map fun members inputE inlineE shapes => do
    Module.shapedMembers hooks { context with members } (← otherMembers members `shape_ready) inputE (mkConst readyName)
      inlineE shapes
  let added ← stated do
    let some _ ← Shaped.certify? hooks
        { f, line := true, candidate, inputE, functionE := mkConst (ns ++ `function),
          declarationE := mkConst (ns ++ `declaration), codeE := mkConst (ns ++ `code),
          readyName := ← addLineReady f ns inputE, refinesName := claim, module? }
      | throwError "the shape checker does not take the body of {f}"
  unless added do return
  let info ← getConstInfo claim
  -- A default arm also takes the boxed words that no constructor has as its tag.
  for (suffix, defaults, doc) in [
      (`refines_selected, false, s!"The claim `{claim}` without its premise: the run of the source takes an arm of the \
        `cases` at the entry, so the discriminant has the shape of a constructor."),
      (`refines_tag, true, s!"The claim `{claim}` where the discriminant is a constructor of any layout or a boxed \
        word below `2 ^ 32`.")] do
    let added ← attemptOr (do
        let proof ← withoutShapes info defaults
        discard <| hooks.addTheorem (ns ++ suffix) (← instantiateMVars (← inferType proof)) proof doc
        return true)
      fun error => do claimFails (ns ++ suffix) error; return false
    if added then break

end CertiLean.Tactic.Certify.CountedRoute
