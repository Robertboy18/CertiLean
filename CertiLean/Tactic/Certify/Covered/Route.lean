/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.CostBounds

public import CertiLean.Contract.CostBounds
public import CertiLean.EndToEnd.Body.Search
public import CertiLean.EndToEnd.Closing.Covered.Wrapper
public import CertiLean.Tactic.Certify.Counted

/-!
# The covered claim of a recorded input or module, by a command and in certify

`covered_refines% f fuel budget` adds, for a function `f` whose input `f.certified.input` was
recorded at the inline-closure header (`f.certified.inline_closure`) with a line readiness
`f.certified.ready`, the theorem `f.certified.covered_refines`: the module of that one input has a
counted signature of `f` with its declaration, its Clight function and cost `budget` at which the
claim of the covered route `CoveredEntryRefines` holds. Its proof is
`Closing.Input.coveredEntryRefines` at the profile `BodyProfile.header` of the input's program
certificate, the empty call table and the generated callee of `f.certified.ready`; the one kernel
evaluation is `checkCoveredBody` with `fuel` and `budget` on the body and its owned parameters
(`validate_rfl`), the name is decided to be no modeled extern and the parameters to be distinct.
When the kernel rejects the check the command adds nothing and fails with one error. It covers
every recorded input whose body passes the check with the empty call table, so a body without
calls; a body with calls of other members of its C file needs the inputs of all of them.

`fuel` and `budget` compute, on a body, the fuel with which `checkCoveredBody` reaches every
`return` and the budget its increments and calls take, for a route that chooses them from the body;
`costs?` the costs of the members of a module, callees first, and `moduleCosts?` also tries
checked iteration on recursive members;
`candidate` whether the bodies of a module have only nodes the check takes and have costs.

`certify?` is the covered route of `certilean`: for the module of a function whose bodies are
a `candidate` (`bodies?`, `takes`), it adds the input of every member (`Module.addMembers`) and
the theorem that the function has a counted signature with `CoveredEntryRefines`
(`refinesTerms`), at the call table of the members over `Closing.moduleFunctions`, one kernel
evaluation of `checkCoveredBody` per member. It covers every module whose bodies pass
`candidate`; the certify verdict takes it at the inline-closure header when a body has a
nonpersistent decrement, which the body validator and the counted route do not take. For a
module whose first body, the claimed one, begins with a `cases` (`casesTop`), the theorem is
instead the claim `CoveredCasesEntryRefines` of `Closing.Input.coveredCasesEntryRefines` (one
member) or `Closing.Input.coveredCasesMembersRefines` (`casesTerms`), one kernel evaluation of
`checkCoveredCases` on the body, its owned parameters and its parameters. For a module whose first
body is a wrapper `let y := m args; return y` of the second member `m`, a body that begins with
object `cases` on a parameter (`casesWrapper`), the theorem is the same claim of the wrapper, from
`Closing.Input.coveredCasesWrapperRefines` (`casesWrapperTerms`), one kernel evaluation of
`checkCoveredCases` on `m` and of `checkCoveredBody` on the wrapper; the verdict takes such a
module as every covered module, when its bodies pass `candidate` and one has a nonpersistent
decrement. The verdict takes a module whose first body begins with a `cases` (`takesCases`) when
a body has a nonpersistent decrement, or, when that `cases` is on a parameter of object type
(`objectCasesTop`), a nonpersistent increment or decrement or a `cases` on an object field it
reads (`projectedCases`). `knownDecs` decides
whether a body has a nonpersistent decrement with a known object count, and `takesKnownCases`
whether a module that `takesCases` has one: the certify verdict then leaves it to this route
before the shaped route, whose body validator takes persistent decrements only.
-/

public meta section

open Lean Lean.Meta Lean.Elab Lean.Elab.Command Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

namespace CertiLean.Tactic.Certify.CoveredRoute

/-- The fuel with which `checkCoveredBody` reaches every `return` of a body: its depth in nodes, a
`cases` one more than its deepest alternative. -/
partial def fuel : Code .impure → Nat
  | .let _ next | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .sset _ _ _ _ _ next
  | .uset _ _ _ next => fuel next + 1
  | .cases cases => cases.alts.foldl (fun deepest alt => max deepest (fuel alt.getCode)) 0 + 1
  | _ => 1

/-- The budget of `checkCoveredBody` on a body: the largest sum, along a path, of the counts of its
nonpersistent increments and the costs `costs g` of its full applications `let y := g xs`. -/
partial def budget (costs : Name → Nat) : Code .impure → Nat
  | .let declaration next =>
      (match declaration.value with | .fap name _ => costs name | _ => 0) + budget costs next
  | .inc _ count _ persistent next => (if persistent then 0 else count) + budget costs next
  | .dec _ _ _ _ _ next | .sset _ _ _ _ _ next | .uset _ _ _ next => budget costs next
  | .cases cases => cases.alts.foldl (fun most alt => max most (budget costs alt.getCode)) 0
  | _ => 0

/-- The costs of the members of a module, callees first: the `budget` of each body at the costs of
the members it calls (`Module.codeCalls`), every other name at cost 0; `none` when the calls of the
members form a cycle. -/
def costs? (bodies : List (Name × Code .impure)) : Option (Name → Nat) := Id.run do
  let member (name : Name) : Bool := bodies.any (·.1 == name)
  let mut costs : List (Name × Nat) := []
  let mut pending := bodies
  for _ in [0:bodies.length] do
    let (ready, waiting) := pending.partition fun (_, code) =>
      (Module.codeCalls code).all fun name => !member name || costs.any (·.1 == name)
    if ready.isEmpty then break
    let known := costs
    costs := ready.map (fun (name, code) => (name, budget (fun g => (known.lookup g).getD 0) code))
      ++ costs
    pending := waiting
  if pending.isEmpty then some fun name => (costs.lookup name).getD 0 else none

/-- Keep the callee-first search for acyclic modules. On a cycle, propagate
the maximum over the branches from zero. A base case can raise the bound
even when recursive calls add nothing. The body validator still checks
the proposed bound at every member before a theorem can be added. -/
def moduleCosts? (bodies : List (Name × Code .impure)) : Option (Name → Nat) := do
  if let some costs := costs? bodies then return costs
  let lookup (table : CostBounds.Table) (name : Name) := (table.lookup name).getD 0
  let check (table : CostBounds.Table) := bodies.all fun (name, code) =>
    budget (lookup table) code == lookup table name
  let step (table : CostBounds.Table) := some (bodies.map fun (name, code) =>
    (name, budget (lookup table) code))
  let table ← CostBounds.solve? check step [] bodies.length
  return lookup table

/-- Whether every node of a body is one that `checkCoveredBody` takes, read without the types and
the owned locals: a `let` of a projection, an unboxing, a literal, a value that lowers to
`lean_box(index)` (`boxedScalarLet`), a constructor with fields or scalar data of locals or a full
application with arguments of a name that `members` accepts, an increment, a persistent decrement
or `dec x 1` without objects or with fewer than `2 ^ 32`, a scalar store `sset`, a machine-word
store `uset`, a `cases` and a `return`. -/
partial def nodesTaken (members : Name → Bool) : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value with
        | .oproj .. | .unbox _ | .lit _ => true
        | .erased => boxedScalarLet declaration
        | .ctor info arguments =>
            boxedScalarLet declaration ||
              !(info.size == 0 && info.usize == 0 && info.ssize == 0) &&
                arguments.all fun | .fvar _ => true | _ => false
        | .fap name arguments => !arguments.isEmpty && members name
        | _ => false) && nodesTaken members next
  | .inc _ _ _ _ next => nodesTaken members next
  | .dec _ count _ persistent objects next =>
      (persistent || (count == 1 &&
        match objects with
        | none => true
        | some objectCount => decide (objectCount < 2 ^ 32))) && nodesTaken members next
  | .sset _ _ _ _ _ next | .uset _ _ _ next => nodesTaken members next
  | .cases cases => cases.alts.all fun alternative => nodesTaken members alternative.getCode
  | .return _ => true
  | _ => false

/-- Check the supported nodes once and retain the inferred costs for
the proof generator. Calls must name members of this module. -/
def candidateCosts? (bodies : List (Name × Code .impure)) : Option (Name → Nat) := do
  guard (bodies.all fun (_, code) => nodesTaken (fun name => bodies.any (·.1 == name)) code)
  moduleCosts? bodies

/-- Whether every member uses supported nodes and has a finite candidate bound. -/
def candidate (bodies : List (Name × Code .impure)) : Bool :=
  (candidateCosts? bodies).isSome

/-- The names and impure bodies of the members of the module of the definition `index` of
`evaluation` (`Module.members?` with `alone`: `index` first, then the definitions it reaches by
full applications); `none` when a member has no impure body. -/
def bodies? (evaluation : Evaluation) (index : Nat) : Option (List (Name × Code .impure)) := do
  let members ← Module.members? evaluation index true
  members.mapM fun i => do
    let definition ← evaluation.definitions[i]?
    let .code code := definition.declaration.value | none
    return (definition.declaration.name, code)

/-- Whether certify takes the definition `index` of `evaluation` by the covered route: the bodies
of its module are a `candidate` and one of them has a nonpersistent decrement
(`Counted.persistentDecs` fails), which the body validator and the counted route do not take. -/
def takes (evaluation : Evaluation) (index : Nat) : Bool :=
  match bodies? evaluation index with
  | some bodies => candidate bodies && bodies.any fun (_, code) => !Counted.persistentDecs code
  | none => false

/-- The statement and the proof of the covered claim of the first of the inputs `members`, as
terms: `members` are the module's inputs (constants, the claimed one first), `callees` the
generated callees of their readinesses (`Closing.Input.LineCalleeReady.callee`), `table` the call
table (a `BodyModule (input.headerProgram inline) (Closing.moduleFunctions members)`), `costs` a
term of type `Name → Nat`, `fuels` and `budgets` per member the fuel and budget of
`checkCoveredBody`, and `cost` the claimed cost. The proof is `Closing.Input.coveredEntryRefines`
with the profile `BodyProfile.header` of the first input's certificate: per member its generated
callee with three equations (`rfl` and `Closing.moduleFunctions_of_mem`), one kernel evaluation of
`checkCoveredBody` and one of the budget bound (`validate_rfl`); the names, the modeled externs and
the parameters decided by the kernel; the cost by one kernel evaluation of `costs`. -/
def refinesTerms (inline : Ident) (members callees : Array Ident) (table costs : Term)
    (fuels budgets : Array Nat) (cost : Nat) : MacroM (Term × Term) := do
  let input := members[0]!
  let list ← `([$members,*])
  let declarations ← `(List.map Closing.Input.declaration $list)
  let nodup := mkIdent `nodup
  let mut proofs : Array Term := #[]
  for i in [0:members.size] do
    let mut mem ← `(List.Mem.head _)
    for _ in [0:i] do mem ← `(List.Mem.tail _ $mem)
    proofs := proofs.push (← `(⟨$(callees[i]!) _ _, rfl, rfl,
      (Closing.moduleFunctions_of_mem $nodup $mem).trans rfl, $(quote fuels[i]!),
      $(quote budgets[i]!), Nat.le_of_ble_eq_true (by validate_rfl), by validate_rfl⟩))
  let calleesProof ← proofs.foldrM (fun proof rest => `(List.forall_mem_cons.mpr ⟨$proof, $rest⟩))
    (← `(List.forall_mem_nil _))
  let type ← `(∃ signature : CountedSignature
        ($input).programCertificate (($input).headerProgram $inline)
        (($input).headerRuntime $inline),
      signature.callee.declaration = ($input).declaration ∧
        signature.callee.lowered.function = ($input).function ∧
        signature.cost = $(quote cost) ∧
        CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls $declarations))
          $declarations ($input).declaration.name signature)
  let value ← `(by
    have $nodup : (List.map (·.declaration.name) $list).Nodup := by decide +kernel
    obtain ⟨signature, declaration, function, cost, refines⟩ :=
      Closing.Input.coveredEntryRefines $input $inline (members := $list)
        (BodyProfile.header ($input).programCertificate [] (($input).inlineHeader_build_eq $inline)
          (GlobalInfo.ofDecls $declarations)) $table $costs $calleesProof (by decide +kernel)
        $nodup (by decide +kernel) $input (List.Mem.head _)
    exact ⟨signature, declaration, function, cost.trans (by validate_rfl), refines⟩)
  return (type, value)

/-- Whether the covered route states the claim of a body that begins with object `cases`
(`casesTerms`): the body of the first member of the module, the claimed one, is a `cases`. -/
def casesTop : List (Name × Code .impure) → Bool
  | (_, .cases _) :: _ => true
  | _ => false

/-- Whether the first body of a module, the claimed one, is a wrapper `let y := m args; return y`
of the second member `m`, whose body is a `cases` (`casesWrapperTerms`). -/
def casesWrapper : List (Name × Code .impure) → Bool
  | (_, .let declaration (.return result)) :: (second, .cases _) :: _ =>
      match declaration.value with
      | .fap callee _ => result == declaration.fvarId && callee == second
      | _ => false
  | _ => false

/-- The specialized cases proofs omit their entry from the call table.
A call to that entry requires the full module proof instead. -/
private def callsEntry : List (Name × Code .impure) → Bool
  | [] => false
  | bodies@((entry, _) :: _) =>
    bodies.any fun (_, code) => (Module.codeCalls code).contains entry

/-- Whether the definition `index` of `evaluation` begins with a `cases` on a parameter of object
type (`Direct.isObjectType`). -/
def objectCasesTop (evaluation : Evaluation) (index : Nat) : Bool :=
  match evaluation.definitions[index]? with
  | some definition =>
      match definition.declaration.value with
      | .code (.cases cases) =>
          definition.declaration.params.any fun param =>
            param.fvarId == cases.discr && EmitC.Direct.isObjectType param.type
      | _ => false
  | none => false

/-- Whether a body has a `cases` on an object field that it reads (`let y := x.i` before
`cases y`), along its `let`s, increments, decrements and `cases`; `projected` are the fields read
so far. -/
partial def projectedCases (projected : List FVarId) : Code .impure → Bool
  | .let declaration next =>
      match declaration.value with
      | .oproj _ _ => projectedCases (declaration.fvarId :: projected) next
      | _ => projectedCases projected next
  | .inc _ _ _ _ next | .dec _ _ _ _ _ next => projectedCases projected next
  | .cases cases =>
      projected.contains cases.discr ||
        cases.alts.any fun alternative => projectedCases projected alternative.getCode
  | _ => false

/-- Whether certify takes the definition `index` of `evaluation` by the covered route for a
body that begins with object `cases`: a module whose first body is one (`casesTop`), whose bodies
are a `candidate` and one of which has a nonpersistent decrement (`Counted.persistentDecs` fails),
or, when the first body begins with a `cases` on a parameter of object type (`objectCasesTop`), a
nonpersistent increment or decrement (`Module.persistentCounts` fails) or a `cases` on an object
field it reads (`projectedCases`). Certify asks it after the routes that take bodies whose
increments and decrements are persistent. -/
def takesCases (evaluation : Evaluation) (index : Nat) : Bool :=
  match bodies? evaluation index with
  | some bodies =>
      casesTop bodies && candidate bodies &&
        (bodies.any (fun (_, code) => !Counted.persistentDecs code) ||
          objectCasesTop evaluation index &&
            bodies.any fun (_, code) => !Module.persistentCounts code || projectedCases [] code)
  | none => false

/-- Whether a body has a nonpersistent decrement with a known object count, `dec x 1 c false
(some n)` (C `lean_dec_ref_known`), along its `let`s, increments, decrements and `cases`. -/
partial def knownDecs : Code .impure → Bool
  | .let _ next | .inc _ _ _ _ next => knownDecs next
  | .dec _ _ _ persistent objects next => (!persistent && objects.isSome) || knownDecs next
  | .cases cases => cases.alts.any fun alternative => knownDecs alternative.getCode
  | _ => false

/-- Whether certify leaves the definition `index` of `evaluation` to the covered route for a body
that begins with object `cases` before the shaped route: `takesCases`, at a module with a body
with a known-count decrement (`knownDecs`), which the body validator of the shaped route does not
take (it takes persistent decrements only). -/
def takesKnownCases (evaluation : Evaluation) (index : Nat) : Bool :=
  takesCases evaluation index &&
    ((bodies? evaluation index).map fun bodies => bodies.any (knownDecs ·.2)).getD false

/-- The statement and the proof of the covered claim of a body that begins with object `cases`,
as terms: `CoveredCasesEntryRefines` of the first of the inputs `members` at its function and cost
`budget` in the module of the members' declarations. With one member, by
`Closing.Input.coveredCasesEntryRefines` at its generated callee with three `rfl` equations; with
more, by `Closing.Input.coveredCasesMembersRefines` with the call table `table` (a `BodyModule` over
`Closing.moduleFunctions` of the other members), the costs `costs`, and per other member its
generated callee with three equations and one kernel evaluation of `checkCoveredBody` with the
fuel and budget of `fuels` and `budgets`. In both, one kernel evaluation of `checkCoveredCases` with
`fuel` and `budget` (`validate_rfl`), the names decided to be no modeled extern and distinct and the
parameters to be distinct. -/
def casesTerms (inline : Ident) (members callees : Array Ident) (table costs : Term)
    (fuels budgets : Array Nat) (fuel budget : Nat) : MacroM (Term × Term) := do
  let input := members[0]!
  let declarations ← `(List.map Closing.Input.declaration [$members,*])
  let type ← `(CoveredCasesEntryRefines (($input).headerProgram $inline)
      (($input).headerRuntime $inline) Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls $declarations))
      $declarations ($input).declaration ($input).function $(quote budget))
  if members.size == 1 then
    let value ← `(Closing.Input.coveredCasesEntryRefines $input $inline ($(callees[0]!) _ _) rfl
        rfl rfl (fuel := $(quote fuel)) (by validate_rfl) (by decide +kernel) (by decide +kernel))
    return (type, value)
  let others := members.extract 1 members.size
  let list ← `([$others,*])
  let nodup := mkIdent `nodup
  let mut proofs : Array Term := #[]
  for i in [1:members.size] do
    let mut mem ← `(List.Mem.head _)
    for _ in [1:i] do mem ← `(List.Mem.tail _ $mem)
    proofs := proofs.push (← `(⟨$(callees[i]!) _ _, rfl, rfl,
      (Closing.moduleFunctions_of_mem $nodup $mem).trans rfl, $(quote fuels[i]!),
      $(quote budgets[i]!), Nat.le_of_ble_eq_true (by validate_rfl), by validate_rfl⟩))
  let calleesProof ← proofs.foldrM (fun proof rest => `(List.forall_mem_cons.mpr ⟨$proof, $rest⟩))
    (← `(List.forall_mem_nil _))
  let value ← `(by
    have $nodup : (List.map (·.declaration.name) $list).Nodup := by decide +kernel
    exact Closing.Input.coveredCasesMembersRefines $input $inline (members := $list)
      (BodyProfile.header ($input).programCertificate [] (($input).inlineHeader_build_eq $inline)
        (GlobalInfo.ofDecls $declarations)) $table $costs $calleesProof ($(callees[0]!) _ _) rfl
      rfl rfl (fuel := $(quote fuel)) (by validate_rfl) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
  return (type, value)

/-- The statement and the proof of the covered claim of a wrapper `let y := m args; return y`, the
first of the inputs `members`, of the second one `m`, a body that begins with object `cases`, as
terms: `CoveredCasesEntryRefines` of the wrapper at its function and cost `cost` in the module of
the members' declarations, by `Closing.Input.coveredCasesWrapperRefines` and
`CoveredCasesEntryRefines.swap`. `table` is the call table of the other members (from the third
on), `wrapperTable` the one of `m` and the other members; per other member its generated callee
with three equations and one kernel evaluation of `checkCoveredBody` with the fuel and budget of
`fuels` and `budgets`; one kernel evaluation of `checkCoveredCases` on `m` with `memberFuel` and
`memberBudget`, its cost, and one of `checkCoveredBody` on the wrapper with `fuel` and `cost`
(`validate_rfl`); the names decided to be no modeled extern and distinct and the parameters to be
distinct. -/
def casesWrapperTerms (inline : Ident) (members callees : Array Ident)
    (table wrapperTable costs : Term) (fuels budgets : Array Nat)
    (memberFuel memberBudget fuel cost : Nat) : MacroM (Term × Term) := do
  let input := members[0]!
  let member := members[1]!
  let declarations ← `(List.map Closing.Input.declaration [$members,*])
  let type ← `(CoveredCasesEntryRefines (($input).headerProgram $inline)
      (($input).headerRuntime $inline) Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls $declarations))
      $declarations ($input).declaration ($input).function $(quote cost))
  let others := members.extract 2 members.size
  let list ← `([$others,*])
  let nodup := mkIdent `nodup
  let mut proofs : Array Term := #[]
  for i in [2:members.size] do
    let mut mem ← `(List.Mem.head _)
    for _ in [2:i] do mem ← `(List.Mem.tail _ $mem)
    proofs := proofs.push (← `(⟨$(callees[i]!) _ _, rfl, rfl,
      (Closing.moduleFunctions_of_mem $nodup $mem).trans rfl, $(quote fuels[i]!),
      $(quote budgets[i]!), Nat.le_of_ble_eq_true (by validate_rfl), by validate_rfl⟩))
  let calleesProof ← proofs.foldrM (fun proof rest => `(List.forall_mem_cons.mpr ⟨$proof, $rest⟩))
    (← `(List.forall_mem_nil _))
  let value ← `(by
    have $nodup : (List.map (·.declaration.name) $list).Nodup := by decide +kernel
    exact (Closing.Input.coveredCasesWrapperRefines $input $inline (members := $list) $member
      (BodyProfile.header ($input).programCertificate [] (($input).inlineHeader_build_eq $inline)
        (GlobalInfo.ofDecls $declarations)) $table $wrapperTable $costs $calleesProof
      ($(callees[1]!) _ _) rfl rfl rfl (memberFuel := $(quote memberFuel))
      (budget := $(quote memberBudget)) (Nat.eq_of_beq_eq_true (by validate_rfl))
      (by validate_rfl) ($(callees[0]!) _ _) rfl rfl rfl rfl rfl (fuel := $(quote fuel))
      (cost := $(quote cost)) (by validate_rfl) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).swap)
  return (type, value)

/-- The premise of the claim of the route, as the report states it. -/
def premise : String :=
  "ImageUnshared of the owned arguments: the caller's image of the arguments names every \
    object that an owned argument reaches once, and no other argument or object reaches it; \
    the parameters have their types and the arguments are cast to the C parameter types; the \
    claim is about one thread: the semantics has no interleaving"

/-- The premise of the claim of a body that begins with object `cases`: `premise`, and the boxed
scalars among the arguments and the object fields of their image are below `2 ^ 32`, which the
`cases` read as constructor tags. -/
def casesPremise : String :=
  premise ++ "; every boxed scalar among the arguments and the object fields of their image is \
    below 2^32"

/-- The theorems of the covered route and the kernel's heartbeats of each. -/
structure Outcome where
  /-- The cost of the claim. -/
  cost : Nat
  /-- The theorems the route adds and the kernel's heartbeats of each. -/
  theorems : Array (Name × Nat)
  /-- The premise of the claim, as the report states it. -/
  premise : String := premise

/-- The covered route for `context.f` (`takes`): `f.certified.inline_closure`, the inputs and
line readinesses of the other members (`Module.addMembers` with the inline-closure header), and
`refinesName`, the claim `CoveredEntryRefines` of `f` at its cost in the module of the members
(`refinesTerms`, at the call table with one target per member over `Closing.moduleFunctions`, the
costs `moduleCosts?` and per member the `fuel` and the `budget` of its body). `none`, with the environment
and the messages restored, when the bodies are not a `candidate`, a member is not of the line
route or the kernel rejects a check, also at a resource limit. A first body that is a wrapper of
the second member, which begins with object `cases` on a parameter (`casesWrapper`,
`objectCasesTop`), gets the claim of `casesWrapperTerms`; with `cases`, and always at a module of
one member, a first body that begins with a `cases` (`casesTop`) gets the claim of `casesTerms`;
when a call needs an omitted entry, `refinesTerms` keeps all members in the call table. -/
def certify? (hooks : Module.Hooks) (context : Module.Context) (refinesName : Name)
    (cases : Bool := false) : TermElabM (Option Outcome) := do
  let some index := context.members.head? | return none
  let some bodies := bodies? context.evaluation index | return none
  unless bodies.length == context.members.length do return none
  let some costs := candidateCosts? bodies | return none
  attemptOr (do
    let ns := certileanNamespace (← getEnv) context.f
    let inputE := mkConst (ns ++ `input)
    let inlineName := ns ++ `inline_closure
    let inlineHeartbeats ← hooks.addTheorem inlineName
      (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE) (mkConst ``Bool.true))
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      s!"The input `{ns ++ `input}` of `{context.f}` is evaluated with the inline-closure header \
        (`Config.lp64InlineClosure`)."
    let (others, memberCosts) ← Module.addMembers hooks context true
    let members : Array Module.Member :=
      #[{ name := bodies.head!.1, input := inputE, ready := mkConst (ns ++ `ready),
          bodyReady := .anonymous }] ++ others
    let programE := mkApp2 (mkConst ``Closing.Input.headerProgram) inputE (mkConst inlineName)
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    -- The call table with one target per member of `members` over `Closing.moduleFunctions`.
    let table (members : Array Module.Member) : TermElabM Term := do
      let membersE ← mkListLit (mkConst ``Closing.Input) (members.toList.map (·.input))
      let functionsE := mkApp (mkConst ``Closing.moduleFunctions) membersE
      Term.exprToSyntax <| mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
        (← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
          ((← Module.memberTargets members functionsE namesNodupE) programE))
    let ident (name : Name) : Ident := mkIdent (`_root_ ++ name)
    let entries ← bodies.toArray.mapM fun (name, _) =>
      `(($(quote name), $(quote (costs name))))
    let costsStx ← `(fun name => (List.lookup name [$entries,*]).getD 0)
    let wrapper := casesWrapper bodies &&
      (context.members[1]?.map (objectCasesTop context.evaluation)).getD false &&
      !callsEntry bodies && !callsEntry bodies.tail
    let cases := wrapper || casesTop bodies && (cases || bodies.length == 1) && !callsEntry bodies
    let (typeStx, valueStx) ← if wrapper then do
        let member := bodies[1]!
        liftMacroM <| casesWrapperTerms (ident inlineName)
          (members.map (ident ·.input.constName!))
          (members.map (ident <| ·.ready.constName! ++ `callee))
          (← table (members.extract 2 members.size)) (← table (members.extract 1 members.size))
          costsStx (bodies.toArray.map (fuel ·.2)) (bodies.toArray.map (budget costs ·.2))
          (fuel member.2) (costs member.1) (fuel bodies.head!.2) (costs bodies.head!.1)
      else if cases then do
        let othersTable ← table (members.extract 1 members.size)
        liftMacroM <| casesTerms (ident inlineName)
          (members.map (ident ·.input.constName!))
          (members.map (ident <| ·.ready.constName! ++ `callee))
          othersTable costsStx (bodies.toArray.map (fuel ·.2))
          (bodies.toArray.map (budget costs ·.2)) (fuel bodies.head!.2) (costs bodies.head!.1)
      else
        liftMacroM <| refinesTerms (ident inlineName)
          (members.map (ident ·.input.constName!))
          (members.map (ident <| ·.ready.constName! ++ `callee))
          (← table members) costsStx (bodies.toArray.map (fuel ·.2))
          (bodies.toArray.map (budget costs ·.2)) (costs bodies.head!.1)
    let (type, value) ← Term.withoutErrToSorry do
      let type ← Term.elabType typeStx
      let value ← Term.elabTermEnsuringType valueStx type
      Term.synthesizeSyntheticMVarsNoPostponing
      return (← instantiateMVars type, ← instantiateMVars value)
    if type.hasMVar || value.hasMVar || value.hasSorry then
      throwError "covered: the claim of {context.f} has holes"
    let heartbeats ← hooks.addTheorem refinesName type value <| if wrapper then
      s!"The Clight function `{ns ++ `function}` of the program of the C file of `{context.f}` \
        checked against the inline-closure header refines the impure LCNF body of `{context.f}`, \
        a call of `{bodies[1]!.1}`, which begins with object `cases`, in the module of the \
        declarations of its members: `CoveredCasesEntryRefines` at cost {costs bodies.head!.1} \
        (compiler IR → C refinement, from `Closing.Input.coveredCasesWrapperRefines`, one kernel evaluation \
        of `checkCoveredCases` on the callee and one of `checkCoveredBody` per other member), \
        with the premise {casesPremise}."
      else if cases then
      s!"The Clight function `{ns ++ `function}` of the program of the C file of `{context.f}` \
        checked against the inline-closure header refines the impure LCNF body of `{context.f}`, \
        which begins with object `cases`, in the module of the declarations of its members: \
        `CoveredCasesEntryRefines` at cost {costs bodies.head!.1} (compiler IR → C refinement, from \
        `Closing.Input.coveredCasesEntryRefines` or `coveredCasesMembersRefines`, one kernel \
        evaluation of `checkCoveredCases` and one of `checkCoveredBody` per other member), \
        with the premise {casesPremise}."
      else
      s!"The Clight function `{ns ++ `function}` of the program of the C file of `{context.f}` \
        checked against the inline-closure header refines the impure LCNF body of `{context.f}` \
        in the module of the declarations of its members `{ns ++ `callee}`s: a counted signature \
        with the declaration, the Clight function and cost {costs bodies.head!.1} at which \
        `CoveredEntryRefines` holds (compiler IR → C refinement, from `Closing.Input.coveredEntryRefines`, one \
        kernel evaluation of `checkCoveredBody` per member), with the premise {premise}."
    return some { cost := costs bodies.head!.1,
                  theorems := #[(inlineName, inlineHeartbeats)] ++ memberCosts ++
                    #[(refinesName, heartbeats)],
                  premise := if cases then casesPremise else premise })
    fun error => do
      stepFails ((certileanNamespace (← getEnv) context.f).str "covered route") error
      return none

/-- `covered_refines% f fuel budget`: the theorem `f.certified.covered_refines` (see the module
documentation). -/
syntax (name := coveredRefines) "covered_refines% " ident num num : command

/-- Check the requested covered refinement and publish the theorem on success. -/
@[command_elab coveredRefines]
def elabCoveredRefines : CommandElab := fun stx => do
  let f := stx[1]
  let fuel : TSyntax `num := ⟨stx[2]⟩
  let budget : TSyntax `num := ⟨stx[3]⟩
  let full ← liftCoreM (realizeGlobalConstNoOverloadWithInfo f)
  let ns := full ++ `certified
  let name := ns ++ `covered_refines
  let env ← getEnv
  if env.contains name then throwError "covered_refines%: {name} is already declared"
  let messages := (← get).messages
  let ident (suffix : Name) : Ident := mkIdent (`_root_ ++ ns ++ suffix)
  let (type, value) ← liftMacroM <| refinesTerms (ident `inline_closure) #[ident `input]
    #[ident (`ready ++ `callee)] (← `({})) (← `(fun _ => $budget)) #[fuel.getNat]
    #[budget.getNat] budget.getNat
  let stx ← `(command| theorem $(ident `covered_refines) : $type := $value)
  -- Synchronously, so that the messages of a rejected proof are in the state and dropped.
  withScope (fun scope => { scope with opts := scope.opts.setBool `Elab.async false })
    (elabCommand stx)
  let accepted := match (← getEnv).find? name with
    | some (.thmInfo info) => !info.value.hasSorry
    | _ => false
  unless accepted do
    setEnv env
    modify fun state => { state with messages }
    throwError "covered_refines%: the kernel rejects checkCoveredBody on the body of {full} with \
      fuel {fuel.getNat} and budget {budget.getNat}"

end CertiLean.Tactic.Certify.CoveredRoute
