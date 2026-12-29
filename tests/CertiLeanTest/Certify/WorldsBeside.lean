/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanCertify.Preparation
import CertiLeanCertify.Report

/-!
# The claim over all worlds beside a certificate of another route

certify decides a function by the first route that takes it, may add the claim of the counted route
beside it, and then adds the claim over all worlds (`CertiLeanCertify.worldsClaim?`). A counted
claim beside an earlier certificate has the same input, and some of its facts have other names. The
command `check_worlds` runs these steps for one function and prints the claim that the last one
starts from, and what the report says of the claim over all worlds.

* `recover` bounds the tags that its `cases` reads, `tryCatchCopy` does not. The report of both says
  that a callback has the domains of its own certificate (`WorldsClaim.callbacks`).
* `adjust` applies a callback and does arithmetic. The claim over worlds names exactly the
  contracts of the families selected by the map. An unknown family still rejects the report.
* No route certifies `callsUnknown`. The body of `withUnknown` partially applies it, so the claim
  leaves it out of the module and the report names it (`WorldsClaim.needs`), and every closed world
  with `withUnknown` has it too (`needs_unknown`). The claim over every closed world names it as well:
  the world has to have it (`EveryWorldClaim.needs`), and `callbacks` is not `certified`.
* `storedUnknown` applies its argument to a closure of `unknown` that captures nothing. Lean makes it
  a closed term, so no body partially applies a function and the first list is empty. The report
  names the function in a second list (`WorldsClaim.stored?`), and the claim over every closed world
  names it. The claim has a hypothesis on the type of the value of the closed term, and the report has
  it as a premise (`hypothesesInWords`).
* `storedKnown` applies its argument to a closure of `known`, and it releases an object as `known` does.
  `certilean` gives the certificate this function too (`RouteClosedTerms.further`), so no other function
  is needed. The claim holds in every state that the program reaches, and the report has the condition
  on the other code of the program.
* `storedApplied` applies its argument to a list that an initializer computes by an application of a
  closure. The source model of the initializers has no such step, so the condition on the closed term
  stays in the report as a domain, with the reason (`EveryWorldClaim.closedTermsText`).
* `known` applies no closures. certify looks for its claim only with `--members`, and then `known` can be
  in the worlds of the claims that need it.

The last checks are on a claim that certify tries and cannot add, which both reports name with the
error, on the rows of a module whose shared world fails as a whole, on the environment in which certify
adds these claims, which has the modules with their theorems, and on a check that the kernel cannot
evaluate, which is an error.
-/

namespace CertiLeanTest.Certify.WorldsBeside

open Lean Elab Command CertiLean.Tactic CertiLean.Tactic.Certify CertiLeanCertify
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

/-- Decides `f` as certify does and adds its claim over all worlds. The second result has the theorems
of the certificate. -/
def addWorlds (f : Name) : TermElabM (WorldsClaim × Array Name) := do
  let before ← getEnv
  let action : DecisionM Certified := do
    let (_, recording, _) ← prepareDeclaration f
    certifyRecorded f recording (← constructorCounts f) (← optionParameter f)
      (retry := retryConditional f)
  let .ok _ ← action.run | throwError "rejected {f}"
  let added := addedTheorems before (← getEnv)
  let context : CertiLeanCertify.Context :=
    { fileName := "WorldsBeside", fileMap := default, options := {} }
  let .ok (worlds, checked) ← worldsClaim? context (← getEnv) f (f ++ `certified) added
    | throwError "no claim over all worlds of {f}"
  setEnv checked
  return (worlds, added)

/-- Decides `f` as certify does, adds its claim over all worlds, and prints the claim that it comes
from, the claim, the theorem that `f` can be a function of a world, the functions that a world for a
caller has and that the certificate does not certify (`WorldsClaim.needs`, `WorldsClaim.stored?`), the
switches that its domains and scope depend on, and the hypotheses in front of its statement. A second
message has the fields of the JSON for the claim over every closed world (`WorldsClaim.everyWorld`).
With `lines` it prints the lines of the report too, and with `callbacks` those for this claim. -/
elab "check_worlds " id:ident lines:(&" lines")? callbacks:(&" callbacks")? : command => do
  let claim ← liftTermElabM do
    let f ← realizeGlobalConstNoOverload id
    let (worlds, added) ← addWorlds f
    let short (name : Name) := name.replacePrefix f .anonymous
    let source? ← closureClaim? (f ++ `certified) added
    logInfo m!"{source?.map short}: {short worlds.claim}, member \
      {worlds.member?.map short}, needs {worlds.needs}, stored {worlds.stored?}, small tags \
      {worlds.smallTags}, tables {worlds.runtime.externs}, stated {worlds.stated}"
    logInfo (Json.mkObj worlds.callbackFields).compress
    if callbacks.isSome then logInfo ("\n".intercalate worlds.callbackLines.toList)
    if lines.isSome then logInfo ("\n".intercalate worlds.lines.toList)
    return worlds.claim
  Axioms.assertAxioms #[claim] Axioms.defaultAllowed

/-- The answer of a service. -/
inductive Answer where
  | done (xs : List Nat)
  | waiting (place : Nat)
  | failed (message : String)

/-- Applies the handler to an error. The `cases` has a default arm. The first route that takes the
function is the counted one. -/
def recover (x : Answer) (handler : String → List Nat) : List Nat :=
  match x with
  | .failed message => handler message
  | _ => []

/--
info: some (certified.refines_counted): certified.refines_over_worlds, member some
(certified.certified_in), needs [], stored some ([]), small tags true, tables false, stated
[]
---
info:
{"callbacks":"certified","callbacksClaim":"CertiLeanTest.Certify.WorldsBeside.recover.certified.refines_over_every_world","callbacksDomain":"callbacks
are closures of certified functions: every closure that the arguments, the closed terms of this
function, the closed terms of the functions of the world and the values that other threads store
reach, at any depth of fields and captured values and applied or not, is one of a function of one
closed world of certified functions of the program, or of a function that the module of this
function partially applies, which this certificate certifies. Certified is the function that a
closure calls: the boxed version, for a function that has
one","callbacksNeeds":[],"callbacksNeedsComponents":[],"callbacksScope":"Every terminating source run of the function, in every
program that contains the C file of this certificate and has an initial memory, for every world of
certified functions of this program that has each function which the modules of its functions
partially apply, also for the one without functions. The world need not have the functions which
the module of this function partially applies, for this certificate certifies them. The other
domains are those of the claim over all worlds. So are the premises, with one difference: the
further calls of other functions have neither the name of a function of the world nor that of a
function which the module of this function partially applies. A program contains the file when it
has each definition of the file up to local names, with two exceptions. It may define what the
file only declares, except functions of the Lean runtime. And a function of the form `lean_object*
f(uint8_t builtin)` may have another body in the program: the function that initializes the module
has this form, and the C function of a Lean declaration never has it. Up to local names: for each
function one bijection of names renames all its parameters, local variables, temporaries and
labels, and leaves the name of every definition of the whole program alone, also of those from
other files. certify does not check that the C file which Lean writes for the whole module
contains this file. The commands `certilean_module` and `certilean_in_module` prove it for the C
file that Lean writes for the elaborated source of the module. No hypothesis on the runs of
closures. Runtime: lean_apply_n at every nesting depth of closure calls, over every runtime with the
data layers of the generated main (EndToEnd.RouteRuntime), without any assumed contract; a function
of the world asks for the
contracts of its own certificate","closedTerms":"none","closedTermsText":"none in the module of this
certificate"}
---
info:     worlds callbacks: certified:
CertiLeanTest.Certify.WorldsBeside.recover.certified.refines_over_every_world
    worlds callbacks domain: callbacks are closures of certified functions: every closure that the
arguments, the closed terms of this function, the closed terms of the functions of the world and the
values that other threads store reach, at any depth of fields and captured values and applied or
not, is one of a function of one closed world of certified functions of the program, or of a
function that the module of this function partially applies, which this certificate certifies.
Certified is the function that a closure calls: the boxed version, for a function that has one
    worlds callbacks scope: Every terminating source run of the function, in every program that
contains the C file of this certificate and has an initial memory, for every world of certified
functions of this program that has each function which the modules of its functions partially
apply, also for the one without functions. The world need not have the functions which the module
of this function partially applies, for this certificate certifies them. The other domains are
those of the claim over all worlds. So are the premises, with one difference: the further calls of
other functions have neither the name of a function of the world nor that of a function which the
module of this function partially applies. A program contains the file when it has each definition
of the file up to local names, with two exceptions. It may define what the file only declares,
except functions of the Lean runtime. And a function of the form `lean_object* f(uint8_t builtin)`
may have another body in the program: the function that initializes the module has this form, and
the C function of a Lean declaration never has it. Up to local names: for each function one
bijection of names renames all its parameters, local variables, temporaries and labels, and leaves
the name of every definition of the whole program alone, also of those from other files. certify
does not check that the C file which Lean writes for the whole module contains this file. The
commands `certilean_module` and `certilean_in_module` prove it for the C file that Lean writes for
the elaborated source of the module. No hypothesis on the runs of closures. Runtime: lean_apply_n
at every nesting depth of closure calls, over every runtime with the data layers of the generated
main (EndToEnd.RouteRuntime), without any assumed contract; a function of the world asks for the
contracts of its own certificate
    worlds closed terms: none in the module of this certificate
---
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_worlds recover callbacks

/-- `EST.tryCatch`, declared as in its library module. An earlier route takes it, and the counted
claim stands beside its certificate. -/
@[always_inline, inline]
def tryCatchCopy {ε σ α : Type} (x : EST ε σ α) (handle : ε → EST ε σ α) : EST ε σ α :=
  fun s => match x s with
  | .ok a s => .ok a s
  | .error e s => handle e s

/--
info: some (certified.refines_counted): certified.refines_over_worlds, member none, needs [], stored some ([]), small tags false, tables false, stated []
---
info:
{"callbacks":"certified","callbacksClaim":"CertiLeanTest.Certify.WorldsBeside.tryCatchCopy.certified.refines_over_every_world","callbacksDomain":"callbacks
are closures of certified functions: every closure that the arguments, the closed terms of this
function, the closed terms of the functions of the world and the values that other threads store
reach, at any depth of fields and captured values and applied or not, is one of a function of one
closed world of certified functions of the program, or of a function that the module of this
function partially applies, which this certificate certifies. Certified is the function that a
closure calls: the boxed version, for a function that has
one","callbacksNeeds":[],"callbacksNeedsComponents":[],"callbacksScope":"Every terminating source run of the function, in every
program that contains the C file of this certificate and has an initial memory, for every world of
certified functions of this program that has each function which the modules of its functions
partially apply, also for the one without functions. The world need not have the functions which
the module of this function partially applies, for this certificate certifies them. The other
domains are those of the claim over all worlds. So are the premises, with one difference: the
further calls of other functions have neither the name of a function of the world nor that of a
function which the module of this function partially applies. A program contains the file when it
has each definition of the file up to local names, with two exceptions. It may define what the
file only declares, except functions of the Lean runtime. And a function of the form `lean_object*
f(uint8_t builtin)` may have another body in the program: the function that initializes the module
has this form, and the C function of a Lean declaration never has it. Up to local names: for each
function one bijection of names renames all its parameters, local variables, temporaries and
labels, and leaves the name of every definition of the whole program alone, also of those from
other files. certify does not check that the C file which Lean writes for the whole module
contains this file. The commands `certilean_module` and `certilean_in_module` prove it for the C
file that Lean writes for the elaborated source of the module. No hypothesis on the runs of
closures. Runtime: lean_apply_n at every nesting depth of closure calls, over every runtime with the
data layers of the generated main (EndToEnd.RouteRuntime), without any assumed contract; a function
of the world asks for the
contracts of its own certificate","closedTerms":"none","closedTermsText":"none in the module of this
certificate"}
---
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_worlds tryCatchCopy

/-- A function in C with no contract. -/
@[extern "certilean_test_unknown"] opaque unknown (xs : List Nat) : List Nat

/-- Calls `unknown`, so no route certifies it. An exported function owns its parameters, so its
closures call this C function and no boxed version. -/
@[export certilean_test_calls_unknown] def callsUnknown (ys xs : List Nat) : List Nat :=
  unknown (ys ++ xs)

/-- Applies its argument to a closure of `callsUnknown` that captures `ys`. -/
def withUnknown (f : (List Nat → List Nat) → List Nat) (ys : List Nat) : List Nat :=
  f (callsUnknown ys)

/--
info: none: certified.worlds.refines_over_worlds, member some (certified.worlds.certified_in), needs [CertiLeanTest.Certify.WorldsBeside.callsUnknown], stored some ([]), small tags false, tables false, stated []
---
info: {"callbacks":"the world has to have functions that this certificate does not certify: CertiLeanTest.Certify.WorldsBeside.callsUnknown","callbacksClaim":"CertiLeanTest.Certify.WorldsBeside.withUnknown.certified.worlds.refines_over_every_world","callbacksDomain":"callbacks are closures of certified functions: every closure that the arguments, the closed terms of this function, the closed terms of the functions of the world and the values that other threads store reach, at any depth of fields and captured values and applied or not, is one of a function of one closed world of certified functions of the program, or of a function that the module of this function partially applies, which this certificate certifies or that the world has. Certified is the function that a closure calls: the boxed version, for a function that has one","callbacksNeeds":["CertiLeanTest.Certify.WorldsBeside.callsUnknown"],"callbacksNeedsComponents":[["CertiLeanTest","Certify","WorldsBeside","callsUnknown"]],"callbacksScope":"Every terminating source run of the function, in every program that contains the C file of this certificate and has an initial memory, for every world of certified functions of this program that has each function which the modules of its functions partially apply and that has CertiLeanTest.Certify.WorldsBeside.callsUnknown, which this certificate does not certify. The world need not have the other functions which the module of this function partially applies, for this certificate certifies them. The other domains are those of the claim over all worlds. So are the premises, with one difference: the further calls of other functions have neither the name of a function of the world nor that of a function which the module of this function partially applies. A program contains the file when it has each definition of the file up to local names, with two exceptions. It may define what the file only declares, except functions of the Lean runtime. And a function of the form `lean_object* f(uint8_t builtin)` may have another body in the program: the function that initializes the module has this form, and the C function of a Lean declaration never has it. Up to local names: for each function one bijection of names renames all its parameters, local variables, temporaries and labels, and leaves the name of every definition of the whole program alone, also of those from other files. certify does not check that the C file which Lean writes for the whole module contains this file. The commands `certilean_module` and `certilean_in_module` prove it for the C file that Lean writes for the elaborated source of the module. No hypothesis on the runs of closures. Runtime: lean_apply_n at every nesting depth of closure calls, over every runtime with the data layers of the generated main (EndToEnd.RouteRuntime), without any assumed contract; a function of the world asks for the contracts of its own certificate","closedTerms":"none","closedTermsText":"none in the module of this certificate"}
---
info:   worlds claim: CertiLeanTest.Certify.WorldsBeside.withUnknown.certified.worlds.refines_over_worlds
    worlds domain: callbacks are closures of certified functions: every closure that the arguments, the closed terms of this function, the closed terms of the functions of the world and the values that other threads store reach, at any depth of fields and captured values and applied or not, is one of a function of one closed world of certified functions of the program
    worlds domain: applications are complete: the claim is silent on a run that applies a closure to fewer or to more arguments than it still needs, one of more than 16 arguments in all, or one shared between threads with a single reference left
    worlds domain: callbacks run in the source models of their own certificates, so the domains of these certificates apply to their runs: when the certificate of a function of the world bounds the tags (a `cases` with a default arm is taken only on tags below 2 ^ 32), the claim is silent on a run in which a closure of this function reads a larger tag there
    worlds premise: CodePointers for the program, at one code map for this function and all functions of the world
    worlds premise: The closed terms of this function and of the functions of the world are stored in the memory of the caller, each with the value at which its function is certified. A condition `warm` on the memory and its reserved blocks, which the caller meets, gives this in every memory where it holds. It passes to every later memory that keeps the reserved blocks (WarmTransport) and holds with more reserved blocks too (WarmMono). The storage of these closed terms alone is such a condition
    worlds premise: The source runs may have any further calls of other functions, but none with the name of a function of the world
    worlds premise: WithCounts 0 and RouteTie at switches that extend those of the function
    worlds premise: AllocationStateRelation and valid reserved blocks
    worlds premise: Typed and bound source arguments with related, cast C arguments
    worlds scope: Every terminating source run of the function, in every program that contains the C file of this certificate and has an initial memory, for every world of certified functions of this program that has each function which the modules of its functions and of this function partially apply. A program contains the file when it has each definition of the file up to local names, with two exceptions. It may define what the file only declares, except functions of the Lean runtime. And a function of the form `lean_object* f(uint8_t builtin)` may have another body in the program: the function that initializes the module has this form, and the C function of a Lean declaration never has it. Up to local names: for each function one bijection of names renames all its parameters, local variables, temporaries and labels, and leaves the name of every definition of the whole program alone, also of those from other files. certify does not check that the C file which Lean writes for the whole module contains this file. The commands `certilean_module` and `certilean_in_module` prove it for the C file that Lean writes for the elaborated source of the module. No hypothesis on the runs of closures. Runtime: lean_apply_n at every nesting depth of closure calls, over every runtime with the data layers of the generated main (EndToEnd.RouteRuntime), without any assumed contract; a function of the world asks for the contracts of its own certificate
    worlds needs: CertiLeanTest.Certify.WorldsBeside.callsUnknown
    worlds member: CertiLeanTest.Certify.WorldsBeside.withUnknown.certified.worlds.certified_in
    worlds callbacks: the world has to have functions that this certificate does not certify: CertiLeanTest.Certify.WorldsBeside.callsUnknown: CertiLeanTest.Certify.WorldsBeside.withUnknown.certified.worlds.refines_over_every_world
    worlds callbacks domain: callbacks are closures of certified functions: every closure that the arguments, the closed terms of this function, the closed terms of the functions of the world and the values that other threads store reach, at any depth of fields and captured values and applied or not, is one of a function of one closed world of certified functions of the program, or of a function that the module of this function partially applies, which this certificate certifies or that the world has. Certified is the function that a closure calls: the boxed version, for a function that has one
    worlds callbacks scope: Every terminating source run of the function, in every program that contains the C file of this certificate and has an initial memory, for every world of certified functions of this program that has each function which the modules of its functions partially apply and that has CertiLeanTest.Certify.WorldsBeside.callsUnknown, which this certificate does not certify. The world need not have the other functions which the module of this function partially applies, for this certificate certifies them. The other domains are those of the claim over all worlds. So are the premises, with one difference: the further calls of other functions have neither the name of a function of the world nor that of a function which the module of this function partially applies. A program contains the file when it has each definition of the file up to local names, with two exceptions. It may define what the file only declares, except functions of the Lean runtime. And a function of the form `lean_object* f(uint8_t builtin)` may have another body in the program: the function that initializes the module has this form, and the C function of a Lean declaration never has it. Up to local names: for each function one bijection of names renames all its parameters, local variables, temporaries and labels, and leaves the name of every definition of the whole program alone, also of those from other files. certify does not check that the C file which Lean writes for the whole module contains this file. The commands `certilean_module` and `certilean_in_module` prove it for the C file that Lean writes for the elaborated source of the module. No hypothesis on the runs of closures. Runtime: lean_apply_n at every nesting depth of closure calls, over every runtime with the data layers of the generated main (EndToEnd.RouteRuntime), without any assumed contract; a function of the world asks for the contracts of its own certificate
    worlds closed terms: none in the module of this certificate
  any runtime: A covered source run has a matching silent C return or reaches an external call missing a required silent outcome.
    with the caller’s closure condition: CertiLeanTest.Certify.WorldsBeside.withUnknown.certified.worlds.runs_in
    over a closed world of certified functions: CertiLeanTest.Certify.WorldsBeside.withUnknown.certified.worlds.runs_over_worlds
---
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_worlds withUnknown lines

/-- **Every closed world with `withUnknown` has `callsUnknown`.** So there is no such world without a
certificate of `callsUnknown`. -/
theorem needs_unknown {program : CheckedProgram} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {world : HeaderWorld need program base}
    (closed : world.Closed)
    (member : world.functions withUnknown.certified.worlds.route_function) :
    world.Names ``callsUnknown :=
  closed member _ (by decide +kernel)

/-- Applies its argument to a closure of `unknown`, which captures nothing. -/
def storedUnknown (f : (List Nat → List Nat) → List Nat) : List Nat := f unknown

/--
info: some (certified.refines): certified.refines_over_worlds, member some
(certified.certified_in), needs [], stored some
([CertiLeanTest.Certify.WorldsBeside.unknown._boxed]), small tags false, tables false, stated
[GeneratedValueType: the value of each closed term of this function has the type of its
declaration]
---
info: {"callbacks":"the world has to have functions that this certificate does not certify:
CertiLeanTest.Certify.WorldsBeside.unknown._boxed","callbacksClaim":"CertiLeanTest.Certify.WorldsBeside.storedUnknown.certified.worlds.refines_over_every_state","callbacksDomain":"callbacks
are closures of certified functions: every closure that the arguments, the closed terms of the
functions of the world and the values that other threads store reach, at any depth of fields and
captured values and applied or not, is one of a function of one closed world of certified
functions of the program, or of a function that the module of this function partially applies or
of which its closed terms can hold closures, which this certificate certifies or that the world
has. Certified is the function that a closure calls: the boxed version, for a function that has
one","callbacksNeeds":["CertiLeanTest.Certify.WorldsBeside.unknown._boxed"],"callbacksNeedsComponents":[["CertiLeanTest","Certify","WorldsBeside","unknown","_boxed"]],"callbacksScope":"Every
terminating source run of the function, in every program that contains the C file of this
certificate and has an initial memory, for every world of certified functions of this program that
has each function which the modules of its functions partially apply and that has
CertiLeanTest.Certify.WorldsBeside.unknown._boxed, which this certificate does not certify. The
world need not have the other functions which the module of this function partially applies or of
which its closed terms can hold closures, for this certificate certifies them. The other domains
are those of the claim over all worlds. So are the premises, with two differences: the further
calls of other functions have neither the name of a function of the world nor that of a function
which the module of this function partially applies or of which its closed terms can hold
closures. And the caller is in a state that the program reaches after the initializers of the
closed terms of this function. A program contains the file when it has each definition of the file
up to local names, with two exceptions. It may define what the file only declares, except
functions of the Lean runtime. And a function of the form `lean_object* f(uint8_t builtin)` may
have another body in the program: the function that initializes the module has this form, and the
C function of a Lean declaration never has it. Up to local names: for each function one bijection
of names renames all its parameters, local variables, temporaries and labels, and leaves the name
of every definition of the whole program alone, also of those from other files. certify does not
check that the C file which Lean writes for the whole module contains this file. The commands
`certilean_module` and `certilean_in_module` prove it for the C file that Lean writes for the
elaborated source of the module. No hypothesis on the runs of closures. Runtime: lean_apply_n at
every nesting depth of closure calls, over every runtime with the data layers of the generated main
(EndToEnd.RouteRuntime), without any assumed contract; a function of the world asks for the
contracts of its own
certificate","closedTerms":"program","closedTermsText":"condition on other code: after it the
objects that the closed terms of this function reach are the same as before. Then the claim holds in
every state that the program reaches after the initializers of these closed terms. The static
objects start as the C file lays them out. The initializer of each other closed term has an
execution in the source model, after those of the closed terms that it reads, and
lean_mark_persistent marks its value. A value that another thread stores while it runs is new, or
these closed terms before it reach it. Proved: after each call of a certified function, with the
closures that it applies, these objects are the same as before, and so they are after the mark of
any other value. When such a call calls a function without a certificate, more is asked of that
function: after it every persistent constructor object, closure, array, string, big number and
finished task is the same as before, no other object is persistent, and a constructor object is
still one. certify does not check code without a certificate, as C code behind `@[extern]`. C code
that Lean writes changes the contents of an object only when its count is one, and these objects are
persistent and have no count. Every closure that they reach is one of a function that this
certificate certifies or that the world has"}
---
info:     worlds callbacks: the world has to have functions that this certificate does not
certify: CertiLeanTest.Certify.WorldsBeside.unknown._boxed:
CertiLeanTest.Certify.WorldsBeside.storedUnknown.certified.worlds.refines_over_every_state
    worlds callbacks domain: callbacks are closures of certified functions: every closure that the
arguments, the closed terms of the functions of the world and the values that other threads store
reach, at any depth of fields and captured values and applied or not, is one of a function of one
closed world of certified functions of the program, or of a function that the module of this
function partially applies or of which its closed terms can hold closures, which this certificate
certifies or that the world has. Certified is the function that a closure calls: the boxed
version, for a function that has one
    worlds callbacks scope: Every terminating source run of the function, in every program that
contains the C file of this certificate and has an initial memory, for every world of certified
functions of this program that has each function which the modules of its functions partially
apply and that has CertiLeanTest.Certify.WorldsBeside.unknown._boxed, which this certificate does
not certify. The world need not have the other functions which the module of this function
partially applies or of which its closed terms can hold closures, for this certificate certifies
them. The other domains are those of the claim over all worlds. So are the premises, with two
differences: the further calls of other functions have neither the name of a function of the world
nor that of a function which the module of this function partially applies or of which its closed
terms can hold closures. And the caller is in a state that the program reaches after the
initializers of the closed terms of this function. A program contains the file when it has each
definition of the file up to local names, with two exceptions. It may define what the file only
declares, except functions of the Lean runtime. And a function of the form `lean_object* f(uint8_t
builtin)` may have another body in the program: the function that initializes the module has this
form, and the C function of a Lean declaration never has it. Up to local names: for each function
one bijection of names renames all its parameters, local variables, temporaries and labels, and
leaves the name of every definition of the whole program alone, also of those from other files.
certify does not check that the C file which Lean writes for the whole module contains this file.
The commands `certilean_module` and `certilean_in_module` prove it for the C file that Lean writes
for the elaborated source of the module. No hypothesis on the runs of closures. Runtime:
lean_apply_n at every nesting depth of closure calls, over every runtime with the data layers of the
generated main (EndToEnd.RouteRuntime), without any assumed contract; a function of the world asks
for the contracts of its own
certificate
    worlds closed terms: condition on other code: after it the objects that the closed terms of
this function reach are the same as before. Then the claim holds in every state that the program
reaches after the initializers of these closed terms. The static objects start as the C file lays
them out. The initializer of each other closed term has an execution in the source model, after
those of the closed terms that it reads, and lean_mark_persistent marks its value. A value that
another thread stores while it runs is new, or these closed terms before it reach it. Proved:
after each call of a certified function, with the closures that it applies, these objects are the
same as before, and so they are after the mark of any other value. When such a call calls a
function without a certificate, more is asked of that function: after it every persistent
constructor object, closure, array, string, big number and finished task is the same as before, no
other object is persistent, and a constructor object is still one. certify does not check code
without a certificate, as C code behind `@[extern]`. C code that Lean writes changes the contents
of an object only when its count is one, and these objects are persistent and have no count. Every
closure that they reach is one of a function that this certificate certifies or that the world has
---
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_worlds storedUnknown callbacks

/-- Returns its argument. -/
@[noinline] def known (xs : List Nat) : List Nat := xs

/-- Applies `f` to a closure of `known`, which Lean makes a closed term, and to a part of a pair, which it
releases. -/
def storedKnown (f : (List Nat → List Nat) → List Nat → List Nat) (pair : List Nat × Nat) :
    List Nat := f known pair.1

/--
info: some (certified.refines): certified.refines_over_worlds, member some
(certified.certified_in), needs [], stored some ([]), small tags false, tables false, stated
[GeneratedValueType: the value of each closed term of this function has the type of its
declaration]
---
info:
{"callbacks":"certified","callbacksClaim":"CertiLeanTest.Certify.WorldsBeside.storedKnown.certified.worlds.refines_over_every_state","callbacksDomain":"callbacks
are closures of certified functions: every closure that the arguments, the closed terms of the
functions of the world and the values that other threads store reach, at any depth of fields and
captured values and applied or not, is one of a function of one closed world of certified
functions of the program, or of a function that the module of this function partially applies or
of which its closed terms can hold closures, which this certificate certifies. Certified is the
function that a closure calls: the boxed version, for a function that has
one","callbacksNeeds":[],"callbacksNeedsComponents":[],"callbacksScope":"Every terminating source run of the function, in every
program that contains the C file of this certificate and has an initial memory, for every world of
certified functions of this program that has each function which the modules of its functions
partially apply, also for the one without functions. The world need not have the functions which
the module of this function partially applies or of which its closed terms can hold closures, for
this certificate certifies them. The other domains are those of the claim over all worlds. So are
the premises, with two differences: the further calls of other functions have neither the name of
a function of the world nor that of a function which the module of this function partially applies
or of which its closed terms can hold closures. And the caller is in a state that the program
reaches after the initializers of the closed terms of this function. A program contains the file
when it has each definition of the file up to local names, with two exceptions. It may define what
the file only declares, except functions of the Lean runtime. And a function of the form
`lean_object* f(uint8_t builtin)` may have another body in the program: the function that
initializes the module has this form, and the C function of a Lean declaration never has it. Up to
local names: for each function one bijection of names renames all its parameters, local variables,
temporaries and labels, and leaves the name of every definition of the whole program alone, also
of those from other files. certify does not check that the C file which Lean writes for the whole
module contains this file. The commands `certilean_module` and `certilean_in_module` prove it for
the C file that Lean writes for the elaborated source of the module. No hypothesis on the runs of
closures. Runtime: lean_apply_n at every nesting depth of closure calls, over every runtime with the
data layers of the generated main (EndToEnd.RouteRuntime), without any assumed contract; a function
of the world asks for the
contracts of its own certificate","closedTerms":"program","closedTermsText":"condition on other
code: after it the objects that the closed terms of this function reach are the same as before. Then
the claim holds in every state that the program reaches after the initializers of these closed
terms. The static objects start as the C file lays them out. The initializer of each other closed
term has an execution in the source model, after those of the closed terms that it reads, and
lean_mark_persistent marks its value. A value that another thread stores while it runs is new, or
these closed terms before it reach it. Proved: after each call of a certified function, with the
closures that it applies, these objects are the same as before, and so they are after the mark of
any other value. When such a call calls a function without a certificate, more is asked of that
function: after it every persistent constructor object, closure, array, string, big number and
finished task is the same as before, no other object is persistent, and a constructor object is
still one. certify does not check code without a certificate, as C code behind `@[extern]`. C code
that Lean writes changes the contents of an object only when its count is one, and these objects are
persistent and have no count. Every closure that they reach is one of a function that this
certificate certifies"}
---
info:     worlds callbacks: certified:
CertiLeanTest.Certify.WorldsBeside.storedKnown.certified.worlds.refines_over_every_state
    worlds callbacks domain: callbacks are closures of certified functions: every closure that the
arguments, the closed terms of the functions of the world and the values that other threads store
reach, at any depth of fields and captured values and applied or not, is one of a function of one
closed world of certified functions of the program, or of a function that the module of this
function partially applies or of which its closed terms can hold closures, which this certificate
certifies. Certified is the function that a closure calls: the boxed version, for a function that
has one
    worlds callbacks scope: Every terminating source run of the function, in every program that
contains the C file of this certificate and has an initial memory, for every world of certified
functions of this program that has each function which the modules of its functions partially
apply, also for the one without functions. The world need not have the functions which the module
of this function partially applies or of which its closed terms can hold closures, for this
certificate certifies them. The other domains are those of the claim over all worlds. So are the
premises, with two differences: the further calls of other functions have neither the name of a
function of the world nor that of a function which the module of this function partially applies
or of which its closed terms can hold closures. And the caller is in a state that the program
reaches after the initializers of the closed terms of this function. A program contains the file
when it has each definition of the file up to local names, with two exceptions. It may define what
the file only declares, except functions of the Lean runtime. And a function of the form
`lean_object* f(uint8_t builtin)` may have another body in the program: the function that
initializes the module has this form, and the C function of a Lean declaration never has it. Up to
local names: for each function one bijection of names renames all its parameters, local variables,
temporaries and labels, and leaves the name of every definition of the whole program alone, also
of those from other files. certify does not check that the C file which Lean writes for the whole
module contains this file. The commands `certilean_module` and `certilean_in_module` prove it for
the C file that Lean writes for the elaborated source of the module. No hypothesis on the runs of
closures. Runtime: lean_apply_n at every nesting depth of closure calls, over every runtime with the
data layers of the generated main (EndToEnd.RouteRuntime), without any assumed contract; a function
of the world asks for the
contracts of its own certificate
    worlds closed terms: condition on other code: after it the objects that the closed terms of
this function reach are the same as before. Then the claim holds in every state that the program
reaches after the initializers of these closed terms. The static objects start as the C file lays
them out. The initializer of each other closed term has an execution in the source model, after
those of the closed terms that it reads, and lean_mark_persistent marks its value. A value that
another thread stores while it runs is new, or these closed terms before it reach it. Proved:
after each call of a certified function, with the closures that it applies, these objects are the
same as before, and so they are after the mark of any other value. When such a call calls a
function without a certificate, more is asked of that function: after it every persistent
constructor object, closure, array, string, big number and finished task is the same as before, no
other object is persistent, and a constructor object is still one. certify does not check code
without a certificate, as C code behind `@[extern]`. C code that Lean writes changes the contents
of an object only when its count is one, and these objects are persistent and have no count. Every
closure that they reach is one of a function that this certificate certifies
---
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_worlds storedKnown callbacks

/-- Applies its argument to the empty list. -/
@[noinline] def atNil (g : List Nat → List Nat) : List Nat := g []

/-- Applies its argument to a list that an initializer computes by an application of a closure. -/
def storedApplied (f : List Nat → List Nat) : List Nat := f (atNil known)

/--
info: some (certified.refines): certified.refines_over_worlds, member some
(certified.certified_in), needs [], stored some
([CertiLeanTest.Certify.WorldsBeside.known._boxed]), small tags false, tables false, stated
[GeneratedValueType: the value of each closed term of this function has the type of its
declaration]
---
info:
{"callbacks":"certified","callbacksClaim":"CertiLeanTest.Certify.WorldsBeside.storedApplied.certified.refines_over_every_world","callbacksDomain":"callbacks
are closures of certified functions: every closure that the arguments, the closed terms of this
function, the closed terms of the functions of the world and the values that other threads store
reach, at any depth of fields and captured values and applied or not, is one of a function of one
closed world of certified functions of the program, or of a function that the module of this
function partially applies, which this certificate certifies. Certified is the function that a
closure calls: the boxed version, for a function that has
one","callbacksNeeds":[],"callbacksNeedsComponents":[],"callbacksScope":"Every terminating source run of the function, in every
program that contains the C file of this certificate and has an initial memory, for every world of
certified functions of this program that has each function which the modules of its functions
partially apply, also for the one without functions. The world need not have the functions which
the module of this function partially applies, for this certificate certifies them. The other
domains are those of the claim over all worlds. So are the premises, with one difference: the
further calls of other functions have neither the name of a function of the world nor that of a
function which the module of this function partially applies. A program contains the file when it
has each definition of the file up to local names, with two exceptions. It may define what the
file only declares, except functions of the Lean runtime. And a function of the form `lean_object*
f(uint8_t builtin)` may have another body in the program: the function that initializes the module
has this form, and the C function of a Lean declaration never has it. Up to local names: for each
function one bijection of names renames all its parameters, local variables, temporaries and
labels, and leaves the name of every definition of the whole program alone, also of those from
other files. certify does not check that the C file which Lean writes for the whole module
contains this file. The commands `certilean_module` and `certilean_in_module` prove it for the C
file that Lean writes for the elaborated source of the module. No hypothesis on the runs of
closures. Runtime: lean_apply_n at every nesting depth of closure calls, over every runtime with the
data layers of the generated main (EndToEnd.RouteRuntime), without any assumed contract; a function
of the world asks for the
contracts of its own certificate","closedTerms":"domain","closedTermsText":"domain: the closed terms
of this function reach only closures of functions of the world and of functions that its module
partially applies. There is no claim with the closed terms as the program computes them: the
initializer of CertiLeanTest.Certify.WorldsBeside.storedApplied._closed_0 applies a closure"}
---
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
check_worlds storedApplied

/-! ## A function without closures -/

-- The claims of `known` have no hypothesis on the runs of closures, so without `--members` certify does
-- not look for this one. It comes from a second certificate.
/--
info: none, known.certified.worlds.certified_in, certified
---
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
run_cmd do
  let theorems ← liftTermElabM do
    let (worlds, added) ← addWorlds ``known
    let every ← ofExcept worlds.everyWorld
    let some member := worlds.member? | throwError "no world can have {``known}"
    logInfo m!"{← closureClaim? (``known ++ `certified) added}, \
      {member.replacePrefix `CertiLeanTest.Certify.WorldsBeside .anonymous}, {every.callbacks}"
    return #[worlds.claim, member]
  Axioms.assertAxioms theorems Axioms.defaultAllowed

#guard (parseArguments ["--members", "M"] {}).any (·.members)
#guard (parseArguments ["M"] {}).any (!·.members)

/-! ## A claim that fails -/

-- The names of the second certificate of `withUnknown` are taken now, so another attempt fails. The text
-- and the JSON of the report have the step and the error, beside the verdict that stands without the
-- claim. Without `--members` a function whose claim assumes nothing about closures gets no attempt and no
-- such line.
/--
info:   not added: claim over all worlds: (kernel) constant has already been declared 'CertiLeanTest.Certify.WorldsBeside.withUnknown.certified.worlds.record'
---
info: [{"reason":"(kernel) constant has already been declared 'CertiLeanTest.Certify.WorldsBeside.withUnknown.certified.worlds.record'","step":"claim over all worlds"}]
-/
#guard_msgs in
run_cmd liftTermElabM do
  let context : CertiLeanCertify.Context :=
    { fileName := "WorldsBeside", fileMap := default, options := {} }
  let .error reason ← worldsClaim? context (← getEnv) ``withUnknown (``withUnknown ++ `certified) #[]
    | throwError "the claim is added twice"
  let entry : Entry := {
    name := ``withUnknown, externs := #[], others := #[]
    verdict := .certified {
      fragment := "contract", refines := ``withUnknown.certified.refines, returns? := none
      axioms := #[], kernelHeartbeats := #[], costs := #[] }
    failedClaims := #[("claim over all worlds", reason)] }
  logInfo ("\n".intercalate entry.notAddedLines.toList)
  logInfo (← ofExcept ((entry.json false).getObjVal? "notAdded")).compress

-- The shared world of a module can fail as a whole. Then each certified function with a hypothesis on the
-- runs of closures has the step and the reason, after the claims that failed for it alone. A certified
-- function without such a hypothesis, and one that is not certified, have no such line.
/--
info: closures:   not added: local world: first;   not added: shared world: K (kernel evaluation): limit
no closures: ⏎
not certified:
-/
#guard_msgs in
run_cmd liftTermElabM do
  let certified : Verdict := .certified {
    fragment := "contract", refines := ``withUnknown.certified.refines, returns? := none
    axioms := #[], kernelHeartbeats := #[], costs := #[] }
  let rejected : Verdict := .rejected { phase := "S (selection)", reason := "no route", costs := #[] }
  let some row := (← closureRunRows [("closures", ``withUnknown.certified.refines)] none)[0]?
    | throwError "the claim has no hypothesis on the runs of closures"
  let entry (verdict : Verdict) (closuresRun : Array ClosureRunRow) : Entry :=
    { name := ``withUnknown, externs := #[], others := #[], verdict, closuresRun }
  let failed := { entry certified #[row] with failedClaims := #[("local world", "first")] }
  let lines (label : String) (entry : Entry) : String :=
    let entry := entry.withoutSharedWorld "K (kernel evaluation): limit"
    s!"{label}: {"; ".intercalate entry.notAddedLines.toList}"
  logInfo ("\n".intercalate [lines "closures" failed, lines "no closures" (entry certified #[]),
    lines "not certified" (entry rejected #[row])])

/-! ## The environment of certify -/

-- certify adds these claims in the environment `certifyingEnvironment`, which it imports itself. The
-- generator of the claims is there, also for a module that imports nothing, and with it every
-- theorem that it names: without the one of a claim no certificate would get this claim.
run_cmd do
  let certifying ← certifyingEnvironment (← mkEmptyEnvironment).header {}
  let generator := `CertiLean.Tactic.Certify.Route.Everywhere
  unless (certifying.getModuleIdx? generator).isSome do
    throwError "the environment of certify does not have the module {generator}"

-- A check with a constant that the environment does not have is an error and not a failed check.
/--
error: the kernel does not decide the check
  missingCheck
-/
#guard_msgs in
run_cmd liftTermElabM do
  discard <| RouteWorld.kernelDecides (mkConst `missingCheck)

-- The first declaration in this module owns the common sections and their proof.
-- Keep the independent contract query after the existing module certificate.
/-- Both the argument and the result of the callback enter `Nat` arithmetic. -/
def adjust (f : Nat → Nat) (n : Nat) : Nat := f (n + 1) + n

run_cmd liftTermElabM do
  let (worlds, _) ← addWorlds ``adjust
  unless worlds.runtime.asked == ["the comparisons of numbers", "the Nat arithmetic"] &&
      !worlds.runtime.externs && worlds.everyWorld.toOption.isSome do
    throwError "unexpected contracts for adjust: {worlds.runtime.asked}"
  let env ← getEnv
  let some route := (env.find? (worlds.claim.getPrefix ++ `route_function)).bind (·.value?)
    | throwError "no function data for adjust"
  let unknown := route.replace fun e =>
    if e.isAppOfArity ``Closing.selectedContracts 4 then some (mkConst ``Closing.mapContracts)
    else none
  if (worldRuntime? env unknown).isSome then
    throwError "accepted contracts without a description"

end CertiLeanTest.Certify.WorldsBeside
