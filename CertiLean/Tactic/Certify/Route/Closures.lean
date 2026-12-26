/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.Header
import CertiLean.EndToEnd.Closing.NestedRuns
import CertiLean.Tactic.Body.ClosureProfile
import CertiLean.Tactic.Certify.Route.Claim

/-!
# The claim of the counted route for bodies that build and apply closures

`lean_apply_n` runs the C function of a closure, so the runtime of a body that applies closures has
the rules of `lean_apply_n` over the runtime in which the called functions run. These may apply
closures themselves. The claim is therefore about every nesting depth of the applications.

* `nestedRouteBase program base depth`: the base runtime of the bodies whose applications are nested
  at most `depth` deep.
* `RouteForeignClosuresAt`: the premise, at one nesting depth, on the closures of functions that are
  not certified in the module. They come from the arguments, from the heap or from a partial
  application of a function of another module. Their calls at that depth are runs of C functions of
  the same program in the runtime of that depth, and keep the tie of the route. It is part of the
  claim, since nothing in the module proves it. For the closures of a set of certified functions of
  the program it is a theorem (`World.closuresRun`, `EndToEnd/Closing/Closure/World.lean`), and
  without such calls it holds (`RouteForeignClosuresAt.none`).
* `RouteClosuresModuleCallRefines`: the claim. It takes the calls of these closures as one relation
  per depth, with the premise at each depth up to that of the applications. The functions of the
  module that it partially applies itself (`built`) need no premise: their calls are runs of their
  own certified bodies.
* `RouteForeignClosures`: the premise for one relation at all depths, also at depth 0, where no
  application has a rule. It is stronger (`RouteForeignClosures.at`): a closure whose own code
  applies a closure cannot meet it. `RouteClosuresModuleCallRefines.uniform` is the claim under it.
* `Closing.Input.routeClosuresModuleCallRefines`: the claim holds for every module whose
  bodies are `RouteBodyReady` with `closures = true`, by induction on the nesting depth
  (`calleesRun_gradedCalls`).
* `RouteBuiltModuleCallRefines`: the claim of a module that builds closures and applies none. It has
  no premise on closures and needs no rule of `lean_apply_n`
  (`Closing.Input.routeBuiltModuleCallRefines`).
* `HeaderRouteClosuresModuleCallRefines`, `HeaderRouteBuiltModuleCallRefines`,
  `RouteProfile.closures`: the claims and the profile of the check of the bodies at the
  inline-closure header; `.reachedRuns`: the claims at the reached memories, for a module that
  applies closures under the premise at each depth (`.reachedRuns_uniform` under the one at one
  relation for all depths).

The applications of the source model are those of exactly the missing arguments
(`MatchedApplyClosure`): the claim is silent on a run that applies a closure to fewer or to more
arguments than it misses. The arities of the partial applications are a parameter `globals` of the
claims, so a module may partially apply functions that it does not declare. All results are for
every program and module (compiler IR → C refinement).
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header
open CertiLean.Runtime (KeepInPlace)

/-- The base runtime of the claims at the nesting depth `depth` of the applications: `base` at
depth 0, and at `depth + 1` the rules of `lean_apply_n` over the runtime of the claims at `depth`,
which has the contracts of the counted route (`contractArrayRuntimeOver`) at the same ghost. -/
def nestedRouteBase (program : CheckedProgram) (base : MpzGhost → Runtime.Interface) :
    Nat → MpzGhost → Runtime.Interface
  | 0 => base
  | depth + 1 => fun ghost =>
      ClosureApplicationRuntimeLayer.extend program
        (contractArrayRuntimeOver (nestedRouteBase program base depth ghost) ghost)

section NestedRouteBase

variable {program : CheckedProgram} {base : MpzGhost → Runtime.Interface}

/-- What `base` has at every ghost and further external calls keep, the base runtimes of all depths
have: the adapted `lean_is_scalar`, the data layers, the closure layer and the contracts at the
ghost. -/
theorem nestedRouteBase_of_lift {holds : MpzGhost → Runtime.Interface → Prop}
    (lift :
      ∀ {ghost : MpzGhost} {runtime : Runtime.Interface}
        (added :
          Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value →
            Memory.State → Prop), holds ghost runtime → holds ghost (externalUnion runtime added))
    (atBase : ∀ ghost, holds ghost (base ghost)) :
    ∀ depth ghost, holds ghost (nestedRouteBase program base depth ghost)
  | 0, ghost => atBase ghost
  | depth + 1, ghost =>
      lift _ (lift _ (nestedRouteBase_of_lift (holds := holds) lift atBase depth ghost))

/-- The base runtimes of all depths have one trace when `base` does: a layer adds external calls
only. -/
theorem nestedRouteBase_silent
    (silent : ∀ ghost, ∀ trace : (base ghost).Trace, trace = (base ghost).emptyTrace) :
    ∀ depth ghost, ∀ trace : (nestedRouteBase program base depth ghost).Trace,
      trace = (nestedRouteBase program base depth ghost).emptyTrace
  | 0, ghost => silent ghost
  | depth + 1, ghost => nestedRouteBase_silent silent depth ghost

end NestedRouteBase

/-- **The premise of the claim on the closures of other functions** than `built`, which are not
certified in the module. Every call of such a function in the source semantics (`call`) keeps the
locals of the caller, the counted objects and the constructors (`keeps`) and returns an object
(`objects`), and at every entry world, entry heap and nesting depth it is a run of the C function to
which `codes` points that keeps the counts and the tie of the route (`runs`). That C function is one
that `program` defines (`CalleesRunWith`): a relation `call` with a call of a function from another
C file does not meet the premise, so the claim is silent on the runs that make such a call. -/
structure RouteForeignClosures (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (codes : Name → Value) (built : List Name)
    (call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop where
  keeps : KeepInPlace call
  objects :
    ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
      {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
      call name arguments state finalState result → result.IsObject
  runs :
    ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) (depth : Nat),
      Closing.ArgumentClosuresRun program
        (contractArrayRuntimeOver
          (nestedRouteBase program base depth (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed)
        projectionIds codes call
        [RouteTie need codes (RouteStrings program) (MpzGhost.withMalloc entry entryHeap).headed
          entry]
        built

/-- The premise holds when there are no such calls: a module whose runs apply only the closures that
it builds itself has the claim without a premise on other code. -/
theorem RouteForeignClosures.none {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {codes : Name → Value} {built : List Name} :
    RouteForeignClosures need base program projectionIds codes built fun _ _ _ _ _ => False where
  keeps := nofun
  objects := nofun
  runs := by
    rintro _ _ _ _ _ _ _ _ ⟨-, ⟨⟩⟩

/-- **The premise of the claim on the closures of other functions** than `built`, **at the nesting
depth `depth`**, for the callers where `warm` holds. Every call of such a function in the source
semantics (`call`) keeps the locals of the caller, the counted objects and the constructors
(`keeps`) and returns an object (`objects`), and at every entry world and entry heap it is a run of
the C function to which `codes` points, in the runtime of `depth`, that keeps the counts, the tie of
the route and the caller worlds of every root frame (`runs`). In that runtime the applications of
the called function itself are nested less than `depth` deep, and at depth 0 it can apply no
closure. The C function is one that `program` defines (`CalleesRunWith`): a relation `call` with a
call of a function from another C file does not meet the premise. -/
structure RouteForeignClosuresAt (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (codes : Name → Value) (built : List Name)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) (call : SourceCalls)
    (depth : Nat) : Prop where
  keeps : KeepInPlace call
  objects :
    ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
      {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
      call name arguments state finalState result → result.IsObject
  runs :
    ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      Closing.CalleesRunWithin program
        (contractArrayRuntimeOver
          (nestedRouteBase program base depth (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed)
        projectionIds codes
        (fun name arguments state finalState result =>
          name ∉ built ∧ call name arguments state finalState result)
        (RouteTie need codes (RouteStrings program) (MpzGhost.withMalloc entry entryHeap).headed
          entry)
        warm

section ForeignClosures

variable {need : RouteConfig} {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {projectionIds : ProjectionHeaderClight.Identifiers} {codes : Name → Value} {built : List Name}
  {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {call : SourceCalls}

/-- The premise at one relation for all depths gives the premise at each depth, for all callers. -/
theorem RouteForeignClosures.at
    (foreign : RouteForeignClosures need base program projectionIds codes built call)
    (depth : Nat) :
    RouteForeignClosuresAt need base program projectionIds codes built warm call depth where
  keeps := foreign.keeps
  objects := foreign.objects
  runs entry entryHeap _ _ _ _ _ called _ _ _ _ _ _ :=
    CalleesRunWith.within (foreign.runs entry entryHeap depth) _ _ _ _ _ called

/-- The premise holds at every depth when there are no such calls. -/
theorem RouteForeignClosuresAt.none (depth : Nat) :
    RouteForeignClosuresAt need base program projectionIds codes built warm
      (fun _ _ _ _ _ => False) depth :=
  RouteForeignClosures.none.at depth

/-- The premise on the closures of all functions but `built` is one on those of all functions but
more. -/
theorem RouteForeignClosuresAt.except {depth : Nat} {more : List Name}
    (foreign : RouteForeignClosuresAt need base program projectionIds codes built warm call depth)
    (sub : built ⊆ more) :
    RouteForeignClosuresAt need base program projectionIds codes more warm call depth where
  keeps := foreign.keeps
  objects := foreign.objects
  runs entry entryHeap _ _ _ _ _ called :=
    foreign.runs entry entryHeap ⟨fun member => called.1 (sub member), called.2⟩

end ForeignClosures

/-- **The claim of the counted route for a module that builds and applies closures.** The module `P`
partially applies its functions `built` itself, `context` is its function table, and `globals` gives
the arity of every function that it partially applies. Take a code map `codes` with the pointers of
the program (`CodePointers`), a premise `warm` on the callers that passes to later worlds and to
more reserved blocks and gives the placed statics and the filled cells (`Closing.TablesWarm`), the
calls of the functions of the other closures as one relation `calls below` for each nesting depth,
and a depth such that these calls meet `RouteForeignClosuresAt` at every depth `below ≤ depth`. Then
from the callers where `warm` holds every terminating run of the body of `declaration` over the
applications of these closures at `depth` (`gradedCalls`) is a run of its C function under the
counts and the tie (`RouteWarmModuleCallRefinesAt`). At `externs = .tables gives` the source primitives also
have the calls of the tables of standard externs, and at `smallTags = true` a `cases` reads only
tags below `2 ^ 32`. -/
def RouteClosuresModuleCallRefines (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (context : Direct.Context)
    (projectionIds : ProjectionHeaderClight.Identifiers) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (globals : GlobalInfo) (built : List Name) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (externs : Source.Model.Externs := .none) (smallTags : Bool := false) : Prop :=
  ∀ codes : Name → Value, CodePointers program context codes →
    ∀ warm : (Block → Prop) → BlockAllocation → Memory.State → Prop,
      WarmTransport warm → WarmMono warm →
        (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
          Closing.TablesWarm members program.input pointers cells value reserved allocation
            memory) →
          ∀ (calls : Nat → SourceCalls) (depth : Nat),
            (∀ below ≤ depth,
              RouteForeignClosuresAt need base program projectionIds codes built warm
                (calls below) below) →
              RouteWarmModuleCallRefinesAt codes globals need
                (nestedRouteBase program base (depth + 1))
                (((Source.Model.routePrims externs smallTags).withWarmCells
                  (Closing.tablesStored pointers cells value)).withApplyClosure
                    (MatchedApplyClosure
                      (gradedCalls
                        ((Source.Model.routePrims externs smallTags).withWarmCells
                          (Closing.tablesStored pointers cells value))
                        globals P built calls depth)))
                warm program projectionIds P function declaration code

/-- **The claim under the premise at one relation for all depths**: for all calls `call` of the
functions of the other closures that meet `RouteForeignClosures`, and every nesting depth, from the
callers with the statics placed and the cells filled, over the applications of `nestedCalls`. -/
theorem RouteClosuresModuleCallRefines.uniform {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram} {context : Direct.Context}
    {projectionIds : ProjectionHeaderClight.Identifiers} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {globals : GlobalInfo} {built : List Name} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {externs : Source.Model.Externs} {smallTags : Bool}
    (refines :
      RouteClosuresModuleCallRefines need base program context projectionIds members pointers cells
        value globals built P function declaration code externs smallTags) :
    ∀ codes : Name → Value, CodePointers program context codes →
      ∀ call :
          Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
            CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop,
        RouteForeignClosures need base program projectionIds codes built call →
          ∀ depth,
            RouteWarmModuleCallRefinesAt codes globals need (nestedRouteBase program base (depth + 1))
              (((Source.Model.routePrims externs smallTags).withWarmCells
                (Closing.tablesStored pointers cells value)).withApplyClosure
                  (MatchedApplyClosure
                    (nestedCalls
                      ((Source.Model.routePrims externs smallTags).withWarmCells
                        (Closing.tablesStored pointers cells value))
                      globals P built call depth)))
              (Closing.TablesWarm members program.input pointers cells value) program projectionIds P
              function declaration code :=
  fun codes codePointers call foreign depth =>
    refines codes codePointers _ (Closing.tablesWarm_transport members program.input pointers cells
        value) (Closing.tablesWarm_mono members program.input pointers cells value)
      (fun _ _ _ held => held) (fun _ => call) depth fun below _ => foreign.at below

/-- **The claim of the counted route for a module that builds closures and applies none.** At every
code map with the pointers of the program (`CodePointers`), where `context` is the function table of
the module and `globals` gives the arity of every function that it partially applies: the claim with
closed terms at that map (`RouteWarmModuleCallRefinesAt`). In its source model no application of a
closure has a run (`Source.Model.prims`), so it says nothing about a body with an application. At
`externs = .tables gives` the source primitives also have the calls of the tables of standard externs, and at
`smallTags = true` a `cases` reads only tags below `2 ^ 32`. -/
def RouteBuiltModuleCallRefines (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (context : Direct.Context)
    (projectionIds : ProjectionHeaderClight.Identifiers) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) (externs : Source.Model.Externs := .none) (smallTags : Bool := false) : Prop :=
  ∀ codes : Name → Value, CodePointers program context codes →
    RouteWarmModuleCallRefinesAt codes globals need base
      ((Source.Model.routePrims externs smallTags).withWarmCells
        (Closing.tablesStored pointers cells value))
      (Closing.TablesWarm members program.input pointers cells value) program projectionIds P
      function declaration code

/-- A verified function map works at every closure application depth. At a successor
depth the previous runtime already has its contracts at the entry ghost. The application
rules extend it, then the contracts extend it again. Both unions preserve each witnessed
Clight run, with the same counts, tie, program and function lookup. -/
theorem RouteFunctions.nested {need : RouteConfig} {externs : Source.Model.Externs} {program : CheckedProgram}
    {base : MpzGhost → Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (map : RouteFunctions need externs.on program base projectionIds P functions) (depth : Nat) :
    RouteFunctions need externs.on program (nestedRouteBase program base depth) projectionIds P
      functions := by
  induction depth with
  | zero => exact map
  | succ depth ih =>
    exact ⟨map.outside, fun codes entry heap =>
      ((ih.refines codes entry heap).externalUnion _).externalUnion _⟩

namespace Closing.Input

variable {input : Input}

/-- The member's body certificate at one runtime, including its lookup in the verified
function map and the checks that keep closed terms separate from extern calls. The body may build and
apply closures when `closures` holds. -/
def ClosureCalleeReady (input : Input) (members : List Input) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (need : RouteConfig) (smallTags : Bool)
    (globals : GlobalInfo) (functions : Name → Option Clight.Function)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (excluded : List Name) (checked : List (Decl .impure)) (d : Decl .impure)
    (closures : Bool := true) : Prop :=
  ∃ callee : JoinedCallee input.program runtime,
    callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
    functions d.name = some callee.lowered.function ∧
    (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
    (∀ pointer ∈ pointers, ∀ info cName,
      Direct.requireFunction callee.directContext pointer.1 = .ok info →
        info.callMode ≠ .standardExtern cName) ∧
    (∀ cellEntry ∈ cells, ∀ info cName,
      Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
        info.callMode ≠ .standardExtern cName) ∧
    RouteBodyReady input.programCertificate input.program runtime
      projectionIds (members.map Input.declaration)
      ((Source.Model.primsAt smallTags).withPartialApply globals)
      functions callee pointers cells true (joinsOf d) need.drops need.tags need.scalars
      closures excluded checked JoinEnv.empty callee.code

/--
**The members of a module on the counted route that build closures and apply none refine.** The
premises are those of `routeTablesModuleCallRefinesOver`, with the body
certificates at `closures = true` (`callees`), and the tie has the closures of the heap (`tied`).
Then the function of every declaration refines its body at every code map of the program
(`RouteBuiltModuleCallRefines need`), at the arities `globals` that the certificates use. It holds
for every program.
-/
theorem routeBuiltModuleCallRefines
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {need : RouteConfig} (tied : (need.drops || need.closures) = true) {externs : Source.Model.Externs} {smallTags : Bool}
    {excluded : List Name}
    (tables : externs.on = true → ExternsUnit externs.gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlace (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function}
    (map : RouteFunctions need externs.on input.program base projectionIds (members.map Input.declaration)
      functions)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (disjoint : tablesUnmapped functions pointers cells = true)
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    {globals : GlobalInfo} {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ClosureCalleeReady input members
            (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
              (MpzGhost.withMalloc entry entryHeap).headed)
            projectionIds need smallTags globals functions pointers cells excluded checked d)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    RouteBuiltModuleCallRefines need base input.program (input.resolved.context input.runtime)
      projectionIds members pointers cells value globals (members.map Input.declaration) function
      declaration code externs smallTags :=
  fun codes codePointers =>
    routeTablesModuleCallRefinesAt (codes := codes) (globals := globals)
      (smallTags := smallTags) isScalar (projectionIds := projectionIds) (need := need) tables
      notExtern nodups recorded entries inPlace map disjoint undeclared value valueTyped
      (applyClosure := (Source.Model.primsAt smallTags).applyClosure)
      ((Source.Model.routePrims_keepsInPlace externs smallTags).withWarmCells
        (tablesStored pointers cells value)) callees
      (fun _ _ _ callee _ baseContext_eq _ _ _ _ =>
        { closureHeap := fun _ _ _ held => held.closureHeap tied
          codePointers := .directContext callee (baseContext_eq ▸ codePointers)
          applications := nofun
          resultsObjects := nofun })
      member isCode (function := function) mapped

/--
**The members of a module on the counted route that build and apply closures refine.** The premises
are those of `routeTablesModuleCallRefinesOver`, with the body certificates
at `closures = true` in the runtime of every nesting depth (`callees`), and four more: `base` has
one trace (`silent`), the tie has the closures of the heap (`tied`), and the functions of `built`,
which the module partially applies itself, have parameters of object types and their C functions at
every code map of the program (`builtCode`). Then the function of every declaration refines its body
(`RouteClosuresModuleCallRefines need`), at the arities `globals` that the certificates use. By
induction on the nesting depth, `RouteFunctions.nested` supplies the same map at every depth.
A call of a closure whose function is in `built` is a run of its
certified body (`calleesRun_gradedCalls`). It holds for every program.
-/
theorem routeClosuresModuleCallRefines
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    (silent : ∀ ghost, ∀ trace : (base ghost).Trace, trace = (base ghost).emptyTrace)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {need : RouteConfig} (tied : (need.drops || need.closures) = true) {externs : Source.Model.Externs} {smallTags : Bool}
    {excluded : List Name}
    (tables : externs.on = true → ExternsUnit externs.gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlace (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function}
    (map : RouteFunctions need externs.on input.program base projectionIds (members.map Input.declaration)
      functions)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (disjoint : tablesUnmapped functions pointers cells = true)
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    {globals : GlobalInfo} {built : List Name} {builtRuntime : Runtime.Interface}
    (builtCode :
      ∀ codes, CodePointers input.program (input.resolved.context input.runtime) codes →
        BuiltCode input.program builtRuntime functions
          (members.map Input.declaration) codes built)
    {checked : List (Decl .impure)}
    (callees :
      ∀ (depth : Nat) (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ClosureCalleeReady input members
            (contractArrayRuntimeOver
              (nestedRouteBase input.program base (depth + 1)
                (MpzGhost.withMalloc entry entryHeap).headed)
              (MpzGhost.withMalloc entry entryHeap).headed)
            projectionIds need smallTags globals functions pointers cells excluded checked d)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    RouteClosuresModuleCallRefines need base input.program (input.resolved.context input.runtime)
      projectionIds members pointers cells value globals built (members.map Input.declaration)
      function declaration code externs smallTags := by
  intro codes codePointers warm transport mono placed calls depth foreign
  -- The primitives of the claim, and the facts of the calls of closures at every depth.
  have primitives := (Source.Model.routePrims_keepsInPlace externs smallTags).withWarmCells
    (tablesStored pointers cells value)
  have keeps := fun below (le : below ≤ depth) =>
    keepInPlace_gradedCalls (globals := globals) (P := members.map Input.declaration)
      (built := built) primitives fun lower lowerLe => (foreign lower (Nat.le_trans lowerLe le)).keeps
  -- The base runtime of every depth has what the claim asks of the base.
  have scalars := fun below =>
    nestedRouteBase_of_lift (program := input.program)
      (holds := fun _ => IsScalarRuntimeLayer.Includes) (fun added includes => includes.lift added)
      isScalar (below + 1)
  have externsReady := fun below (on : externs.on = true) =>
    ExternsUnit.mk (need := need)
      (nestedRouteBase_of_lift (program := input.program)
        (holds := fun ghost runtime =>
          ContractLayer.IncludesOf (routeTableEntries externs.gives) runtime ghost)
        (fun added includes => includes.lift added) (tables on).contracts (below + 1))
      (tables on).defined (tables on).outside
  have unmapped : ∀ name, (tablesStored pointers cells value name).isSome = true →
      functions name = none := fun _ found =>
    have ⟨_, stored⟩ := Option.isSome_iff_exists.mp found
    of_tablesUnmapped disjoint stored
  -- The claim at each depth whose calls of closures are runs.
  have claims := fun below (le : below ≤ depth)
      (runs :
        ∀ i : BlockAllocation × CertiLean.Runtime.Heap,
          CalleesRunWithin input.program
            (contractArrayRuntimeOver
              (nestedRouteBase input.program base below (MpzGhost.withMalloc i.1 i.2).headed)
              (MpzGhost.withMalloc i.1 i.2).headed)
            projectionIds codes
            (gradedCalls
              ((Source.Model.routePrims externs smallTags).withWarmCells
                (tablesStored pointers cells value))
              globals (members.map Input.declaration) built calls below)
            (RouteTie need codes (RouteStrings input.program)
              (MpzGhost.withMalloc i.1 i.2).headed i.1)
            warm)
      {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
      {code : Code .impure} (isCode : declaration.value = .code code)
      {function : Clight.Function} mapped =>
    routeWarmModuleCallRefinesAt (codes := codes) (scalars below)
      (projectionIds := projectionIds) (need := need) (externsReady below) notExtern nodups recorded
      entries inPlace
      (map.nested (below + 1))
      value (fun _ found => tablesStored_of_static found) (fun _ found => tablesStored_of_cell found)
      unmapped transport mono valueTyped (fun _ _ _ held => (placed held).2) undeclared
      (primitives.withApplyClosure (keeps below le))
      (fun entry entryHeap d found => by
        obtain ⟨callee, same, baseContext_eq, lookup, ⟨holder, holderMember, context_eq⟩,
          staticExterns, cellExterns, bodyReady⟩ := callees below entry entryHeap d found
        refine ⟨callee, same, baseContext_eq, lookup, fun _ _ _ held => ?_,
          bodyReady.map
            (fun _ node => (CalleeBodyReadyWith.withWarmCells
              (stored := tablesStored pointers cells value)
              (fun name info cName isStored required => ?_) unmapped node).withApplyClosure
                (MatchedApplyClosure
                  (gradedCalls
                    ((Source.Model.routePrims externs smallTags).withWarmCells
                      (tablesStored pointers cells value)) globals
                    (members.map Input.declaration) built calls below)))
            rfl⟩
        · rw [context_eq]
          exact (placed held).1 holder holderMember
        · rcases exists_mem_of_tablesStored isStored with
            ⟨pointer, pointerMember, rfl⟩ | ⟨cellEntry, cellMember, rfl⟩
          · exact staticExterns pointer pointerMember info cName required
          · exact cellExterns cellEntry cellMember info cName required)
      (fun _ entry entryHeap callee _ baseContext_eq reserved rootMemory targetLocals
          rootAllocation =>
        have step := RouteTie.step (need := need) (code := codes)
          (strings := RouteStrings input.program) (entry := entry)
          (projectionIds := projectionIds) (MpzGhost.withMalloc_framed entry entryHeap).headed
        { closureHeap := fun _ _ _ held => held.closureHeap tied
          codePointers := .directContext callee (baseContext_eq ▸ codePointers)
          applications :=
            CalleesRunWith.applicationsWithin
              (fun _ _ _ _ _ called =>
                runs (entry, entryHeap) called _ reserved rootMemory callee.declaration.type
                  targetLocals rootAllocation)
              (fun _ _ _ _ _ called fvarId => by
                simp only [CertiLean.Runtime.State.read, (keeps below le called).1.1])
              step.increment step.decrement step.release _
          resultsObjects := fun applied =>
            have ⟨_, _, _, _, called⟩ := applied.called
            gradedCalls_results
              (fun lower lowerLe {_ _ _ _ _} => (foreign lower (Nat.le_trans lowerLe le)).objects) called })
      member isCode (function := function) mapped
  exact claims depth (Nat.le_refl depth)
    (calleesRun_gradedCalls (ι := BlockAllocation × CertiLean.Runtime.Heap) transport mono
      (good := fun i =>
        RouteTie need codes (RouteStrings input.program) (MpzGhost.withMalloc i.1 i.2).headed i.1)
      (fun _ _ _ _ held => held.closureHeap tied)
      (runtimes := fun i below =>
        contractArrayRuntimeOver
          (nestedRouteBase input.program base below (MpzGhost.withMalloc i.1 i.2).headed)
          (MpzGhost.withMalloc i.1 i.2).headed)
      (fun _ below => nestedRouteBase_silent silent below _) (builtCode codes codePointers)
      (fun below le i => (foreign below le).runs i.1 i.2)
      fun below lt runs i _ declared _ _ isCode _ mapped arguments state finalState result
          ⟨typed, entryState, bodyState, bound, execution, final⟩ =>
        final ▸ claims below (Nat.le_of_lt lt) runs declared isCode mapped i.1 i.2 arguments state
          entryState result bodyState typed bound execution)
    member isCode mapped

section LinkedArithmetic

-- Both statements specialize the verified function map to the same linked arithmetic
-- functions. Only a module that applies closures needs a trace-free base runtime.
variable
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    (intContracts :
      ∀ ghost, ContractLayer.IncludesOf Contract.IntArith.family.entries (base ghost) ghost)
    (silent : ∀ ghost, ∀ trace : (base ghost).Trace, trace = (base ghost).emptyTrace)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    {need : RouteConfig} (tied : (need.drops || need.closures) = true) {externs : Source.Model.Externs} {smallTags : Bool}
    {excluded : List Name}
    (tables : externs.on = true → ExternsUnit externs.gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlace (members.map Input.declaration) = true)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    {globals : GlobalInfo}

-- Both statements name the same linked functions, including the closed tables.
local notation "linkedMap" =>
  input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
    natSelected arithSelected pointers cells

-- The body certificate is identical at each call depth apart from the runtime.
local notation "linkedBody " rt:arg callee:arg decl:arg excluded:arg checked:arg =>
  RouteBodyReady input.programCertificate input.program rt projectionIds
    (members.map Input.declaration)
    (CertiLean.Runtime.Primitives.withPartialApply (Source.Model.primsAt smallTags) globals)
    linkedMap callee pointers cells true (joinsOf decl) need.drops need.tags need.scalars
    true excluded checked JoinEnv.empty (JoinedCallee.code callee)

include ready linked isScalar intContracts sliced intSliced natSliced arithSliced tied tables
  notExtern nodups recorded entries inPlace undeclared

include silent in
/-- `routeClosuresModuleCallRefines` for the linked arithmetic map. -/
theorem CalleeEntryReady.routeClosuresModuleCallRefines_linked
    {built : List Name} {builtRuntime : Runtime.Interface}
    (builtCode :
      ∀ codes, CodePointers input.program (input.resolved.context input.runtime) codes →
        BuiltCode input.program builtRuntime
          (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds natSelected
            arithSelected pointers cells)
          (members.map Input.declaration) codes built)
    {checked : List (Decl .impure)}
    (callees :
      ∀ (depth : Nat) (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : JoinedCallee input.program
              (contractArrayRuntimeOver
                (nestedRouteBase input.program base (depth + 1)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            linkedMap d.name = some callee.lowered.function ∧
            (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
            (∀ pointer ∈ pointers, ∀ info cName,
              Direct.requireFunction callee.directContext pointer.1 = .ok info →
                info.callMode ≠ .standardExtern cName) ∧
            (∀ cellEntry ∈ cells, ∀ info cName,
              Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                info.callMode ≠ .standardExtern cName) ∧
            linkedBody
              (contractArrayRuntimeOver
                (nestedRouteBase input.program base (depth + 1)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
              callee d excluded checked)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : linkedMap declaration.name = some function) :
    RouteClosuresModuleCallRefines need base input.program (input.resolved.context input.runtime)
      projectionIds members pointers cells value globals built (members.map Input.declaration)
      function declaration code externs smallTags :=
  routeClosuresModuleCallRefines isScalar silent (projectionIds := projectionIds)
    (smallTags := smallTags) tied tables notExtern nodups recorded entries inPlace
    (ready.routeFunctions links linked isScalar intContracts sliced intSliced natSliced arithSliced
      tables notExtern pointers cells)
    (contractModuleTableFunctionsNatInt_unmapped _ _ _ _ _ _ _ _ _) undeclared
    (globals := globals) builtCode callees value valueTyped member isCode mapped

end LinkedArithmetic

end Closing.Input

/-! ## The claim at the inline-closure header -/

/-- `RouteClosuresModuleCallRefines` at the base runtime `routeBase` and the generated-main
projection identifiers: the claim at the inline-closure header. At `externs = .tables gives` the runtime also
has the contracts of the tables of standard externs (`externBase`). -/
def HeaderRouteClosuresModuleCallRefines (need : RouteConfig) (program : CheckedProgram)
    (context : Direct.Context) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (globals : GlobalInfo) (built : List Name) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (externs : Source.Model.Externs := .none) (smallTags : Bool := false) : Prop :=
  RouteClosuresModuleCallRefines need (externBase externs (routeBase program)) program context
    Program.GeneratedMainInlineHeader.identifiers.projection members pointers cells value globals
    built P function declaration code externs smallTags

/-- `RouteBuiltModuleCallRefines` at the base runtime `routeBase` and the generated-main projection
identifiers: the claim at the inline-closure header. At `externs = .tables gives` the runtime also has the
contracts of the tables of standard externs (`externBase`). -/
def HeaderRouteBuiltModuleCallRefines (need : RouteConfig) (program : CheckedProgram)
    (context : Direct.Context) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) (externs : Source.Model.Externs := .none) (smallTags : Bool := false) : Prop :=
  RouteBuiltModuleCallRefines need (externBase externs (routeBase program)) program context
    Program.GeneratedMainInlineHeader.identifiers.projection members pointers cells value globals P
    function declaration code externs smallTags

section Reached

variable {need : RouteConfig} {program : CheckedProgram} {context : Direct.Context}
  {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
  {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
  {declaration : Decl .impure} {code : Code .impure} {externs : Source.Model.Externs} {smallTags : Bool}
  {held : (Name → Value) → CertiLean.Runtime.State → (Block → Prop) → BlockAllocation →
    Memory.State → Prop}

/-- **The claim of a module that builds closures and applies none, at the reached memories**: at
every code map with the pointers of the program, from every reached memory that meets `held` at this
code map, which gives the placed statics and the filled cells (`ReachedPremise`), with every part of
the tie derived (`RouteWarmModuleCallRefinesAt.reachedRuns`). -/
theorem HeaderRouteBuiltModuleCallRefines.reachedRuns
    (premise : ∀ codes : Name → Value, ReachedPremise need
      (Closing.TablesWarm members program.input pointers cells value) (held codes))
    (refines : HeaderRouteBuiltModuleCallRefines need program context members pointers cells value
      globals P function declaration code externs smallTags) :
    ∀ codes : Name → Value, CodePointers program context codes →
      CountedStaticReachedRunsAt codes program
        (fun entry entryHeap =>
          contractArrayRuntimeOver
            (externBase externs (routeBase program) (MpzGhost.withMalloc entry entryHeap).headed)
            (MpzGhost.withMalloc entry entryHeap).headed)
        Program.GeneratedMainInlineHeader.identifiers.projection
        (((Source.Model.routePrims externs smallTags).withWarmCells
          (Closing.tablesStored pointers cells value)).closeCallsAt globals P)
        (nonvoidEntries declaration.params.toList) (held codes) function declaration code :=
  fun codes codePointers => (refines codes codePointers).reachedRuns (premise codes)

/-- **The claim of a module that builds and applies closures, at the reached memories**: as
`HeaderRouteBuiltModuleCallRefines.reachedRuns`, for the calls of the closures of other functions
than `built`, one relation for each nesting depth, that meet `RouteForeignClosuresAt` at each depth
up to that of the applications, from the callers where `warm` holds. This premise passes to later
worlds and to more reserved blocks, gives the placed statics and the filled cells (`tables`), and
`held` gives it at the reached memories (`premise`). -/
theorem HeaderRouteClosuresModuleCallRefines.reachedRunsAt {built : List Name}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (tables :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        Closing.TablesWarm members program.input pointers cells value reserved allocation memory)
    (premise : ∀ codes : Name → Value, ReachedPremise need warm (held codes))
    (refines : HeaderRouteClosuresModuleCallRefines need program context members pointers cells
      value globals built P function declaration code externs smallTags) :
    ∀ codes : Name → Value, CodePointers program context codes →
      ∀ (calls : Nat → SourceCalls) (depth : Nat),
        (∀ below ≤ depth,
          RouteForeignClosuresAt need (externBase externs (routeBase program)) program
            Program.GeneratedMainInlineHeader.identifiers.projection codes built warm (calls below)
            below) →
          CountedStaticReachedRunsAt codes program
            (fun entry entryHeap =>
              contractArrayRuntimeOver
                (nestedRouteBase program (externBase externs (routeBase program)) (depth + 1)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
            Program.GeneratedMainInlineHeader.identifiers.projection
            ((((Source.Model.routePrims externs smallTags).withWarmCells
              (Closing.tablesStored pointers cells value)).withApplyClosure
                (MatchedApplyClosure
                  (gradedCalls
                    ((Source.Model.routePrims externs smallTags).withWarmCells
                      (Closing.tablesStored pointers cells value))
                    globals P built calls depth))).closeCallsAt globals P)
            (nonvoidEntries declaration.params.toList) (held codes) function declaration code :=
  fun codes codePointers calls depth foreign =>
    (refines codes codePointers warm transport mono tables calls depth foreign).reachedRuns
      (premise codes)

/-- **The claim of a module that builds and applies closures, at the reached memories**, at every
nesting depth of the applications: `reachedRunsAt` at the premise on the callers that the claim
itself has, the placed statics and the filled cells. -/
theorem HeaderRouteClosuresModuleCallRefines.reachedRuns {built : List Name}
    (premise : ∀ codes : Name → Value, ReachedPremise need
      (Closing.TablesWarm members program.input pointers cells value) (held codes))
    (refines : HeaderRouteClosuresModuleCallRefines need program context members pointers cells
      value globals built P function declaration code externs smallTags) :
    ∀ codes : Name → Value, CodePointers program context codes →
      ∀ (calls : Nat → SourceCalls) (depth : Nat),
        (∀ below ≤ depth,
          RouteForeignClosuresAt need (externBase externs (routeBase program)) program
            Program.GeneratedMainInlineHeader.identifiers.projection codes built
            (Closing.TablesWarm members program.input pointers cells value) (calls below)
            below) →
          CountedStaticReachedRunsAt codes program
            (fun entry entryHeap =>
              contractArrayRuntimeOver
                (nestedRouteBase program (externBase externs (routeBase program)) (depth + 1)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
            Program.GeneratedMainInlineHeader.identifiers.projection
            ((((Source.Model.routePrims externs smallTags).withWarmCells
              (Closing.tablesStored pointers cells value)).withApplyClosure
                (MatchedApplyClosure
                  (gradedCalls
                    ((Source.Model.routePrims externs smallTags).withWarmCells
                      (Closing.tablesStored pointers cells value))
                    globals P built calls depth))).closeCallsAt globals P)
            (nonvoidEntries declaration.params.toList) (held codes) function declaration code :=
  refines.reachedRunsAt (Closing.tablesWarm_transport _ _ _ _ _) (Closing.tablesWarm_mono _ _ _ _ _)
    (fun _ _ _ held => held) premise

/-- **The claim of a module that builds and applies closures, at the reached memories**, under the
premise at one relation for all depths (`RouteForeignClosures`) and at every nesting depth of the
applications (`RouteClosuresModuleCallRefines.uniform`). -/
theorem HeaderRouteClosuresModuleCallRefines.reachedRuns_uniform {built : List Name}
    (premise : ∀ codes : Name → Value, ReachedPremise need
      (Closing.TablesWarm members program.input pointers cells value) (held codes))
    (refines : HeaderRouteClosuresModuleCallRefines need program context members pointers cells
      value globals built P function declaration code externs smallTags) :
    ∀ codes : Name → Value, CodePointers program context codes →
      ∀ call :
          Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
            CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop,
        RouteForeignClosures need (externBase externs (routeBase program)) program
            Program.GeneratedMainInlineHeader.identifiers.projection codes built call →
          ∀ depth : Nat,
            CountedStaticReachedRunsAt codes program
              (fun entry entryHeap =>
                contractArrayRuntimeOver
                  (nestedRouteBase program (externBase externs (routeBase program)) (depth + 1)
                    (MpzGhost.withMalloc entry entryHeap).headed)
                  (MpzGhost.withMalloc entry entryHeap).headed)
              Program.GeneratedMainInlineHeader.identifiers.projection
              ((((Source.Model.routePrims externs smallTags).withWarmCells
                (Closing.tablesStored pointers cells value)).withApplyClosure
                  (MatchedApplyClosure
                    (nestedCalls
                      ((Source.Model.routePrims externs smallTags).withWarmCells
                        (Closing.tablesStored pointers cells value))
                      globals P built call depth))).closeCallsAt globals P)
              (nonvoidEntries declaration.params.toList) (held codes) function declaration
              code :=
  fun codes codePointers call foreign depth =>
    (refines.uniform codes codePointers call foreign depth).reachedRuns (premise codes)

end Reached

/-- The base runtime of the claims at the inline-closure header has one trace, at every ghost. -/
theorem routeBase_silent (program : CheckedProgram) (ghost : MpzGhost)
    (trace : (routeBase program ghost).Trace) : trace = (routeBase program ghost).emptyTrace :=
  rfl

/-- **What the check of the counted route asks of a runtime** `runtime` at the ghost `ghost`, in a
program with the inline-closure header: the data layers at the projection identifiers of this header,
the layer of `lean_alloc_closure` and `lean_closure_set`, and with calls of the tables of standard
externs (`externs`) the contracts of the readers of boxed scalars. Nothing here is about the answers of
the foreign calls. -/
structure RouteLayers (program : CheckedProgram) (runtime : Runtime.Interface) (ghost : MpzGhost)
    (externs : Bool) : Prop where
  data :
    DataRuntimeIncludes runtime program Program.GeneratedMainInlineHeader.identifiers.projection
  closures : ClosureRuntimeLayer.Includes runtime
  unboxes : externs = true → ContractLayer.IncludesOf Contract.objectUnboxEntries runtime ghost

/-- The base runtime of the claims has the layers of the check, with calls of the tables when `provided`
has their contracts. -/
theorem RouteLayers.base {externs : Bool} {provided : Source.Model.Externs}
    (given : externs = true → provided.on = true) (program : CheckedProgram) (ghost : MpzGhost) :
    RouteLayers program (externBase provided (routeBase program) ghost) ghost externs where
  data := externBase_data provided program ghost
  closures :=
    externBase_of_lift (holds := fun _ => ClosureRuntimeLayer.Includes)
      (fun added includes => includes.lift added)
      (fun _ =>
        (ClosureRuntimeLayer.includes_generatedRuntime Runtime.Interface.empty program
          Program.GeneratedMainInlineHeader.identifiers.projection).lift _) ghost
  unboxes on := externBase_unboxes (given on) _ ghost

/-- Further external calls keep the layers, among them the contracts of the registry and of the tables
of arrays, strings and thunks (`contractArrayRuntimeOver`). -/
theorem RouteLayers.arrays {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
    {externs : Bool} (layers : RouteLayers program runtime ghost externs) :
    RouteLayers program (contractArrayRuntimeOver runtime ghost) ghost externs :=
  ⟨layers.data.lift _, layers.closures.lift _, fun on => (layers.unboxes on).lift _⟩

/-- The layers of the check at a base runtime are layers at every nesting depth of the
applications. -/
theorem RouteLayers.nested {program : CheckedProgram} {base : MpzGhost → Runtime.Interface}
    {externs : Bool} (layers : ∀ ghost, RouteLayers program (base ghost) ghost externs)
    (depth : Nat) (ghost : MpzGhost) :
    RouteLayers program (nestedRouteBase program base depth ghost) ghost externs where
  data :=
    nestedRouteBase_of_lift
      (holds := fun _ runtime =>
        DataRuntimeIncludes runtime program
          Program.GeneratedMainInlineHeader.identifiers.projection)
      (fun added includes => includes.lift added) (fun ghost => (layers ghost).data) depth ghost
  closures :=
    nestedRouteBase_of_lift (holds := fun _ => ClosureRuntimeLayer.Includes)
      (fun added includes => includes.lift added) (fun ghost => (layers ghost).closures) depth ghost
  unboxes on :=
    nestedRouteBase_of_lift
      (holds := fun ghost runtime =>
        ContractLayer.IncludesOf Contract.objectUnboxEntries runtime ghost)
      (fun added includes => includes.lift added) (fun ghost => (layers ghost).unboxes on) depth ghost

/-- The runtime of the claims at the nesting depth `depth` of the applications has the layers of the
check. -/
theorem RouteLayers.claims (externs : Source.Model.Externs) (program : CheckedProgram) (depth : Nat)
    (ghost : MpzGhost) :
    RouteLayers program
      (contractArrayRuntimeOver
        (nestedRouteBase program (externBase externs (routeBase program)) depth ghost) ghost)
      ghost externs.on :=
  (RouteLayers.nested (.base id program) depth ghost).arrays

/-- The profile of the check of the counted route for bodies that build and apply closures, in every
runtime with its layers (`RouteLayers`): `RouteProfile.headerAt` with the layer and the
declarations of `lean_alloc_closure` and `lean_closure_set` and those of `lean_apply_n` of the
inline-closure header, with the arities `globals` of the partial applications, with the calls of the
tables of standard externs when `externs = true` and with the bound on the tags of a `cases` when
`smallTags = true`. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteProfile.closuresAt
    (input : Closing.Input) (inline : input.inlineClosure = true) (globals : GlobalInfo)
    {runtime : Runtime.Interface} {ghost : MpzGhost} {externs : Bool}
    (layers : RouteLayers input.program runtime ghost externs)
    (definitionNamesNodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (smallTags : Bool := false) :
    RouteProfile input.program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      input.header ((Source.Model.primsAt smallTags).withPartialApply globals) :=
  { (((RouteProfile.headerAt input inline globals layers.data definitionNamesNodup).withExterns
      externs input.listing).withUnboxes (input.unboxMembers inline) externs
        layers.unboxes).atSmallTags smallTags with
    closure :=
      some ⟨⟨layers.closures,
        inlinePartialApplicationHeader (input.inlineHeader_build_eq inline)⟩⟩
    partialApplications :=
      some ⟨globals.functionArity, ⟨fun _ _ arity => fun application =>
        CertiLean.Runtime.PartialApplication.of_closurePartialApply arity application⟩⟩
    applications := some ⟨inlineApplicationHeader (input.inlineHeader_build_eq inline)⟩ }

/-- The profile has the layers and the headers of constructors and setters. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteProfile.closuresAt_setters
    (input : Closing.Input) (inline : input.inlineClosure = true) (globals : GlobalInfo)
    {runtime : Runtime.Interface} {ghost : MpzGhost} {externs : Bool}
    (layers : RouteLayers input.program runtime ghost externs)
    (definitionNamesNodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (smallTags : Bool) :
    let profile := RouteProfile.closuresAt input inline globals layers definitionNamesNodup smallTags
    profile.constructorLayer.isSome = true ∧ profile.setterHeader.isSome = true ∧
      profile.setterLayer.isSome = true ∧ profile.setters.isSome = true ∧
        profile.littleEndian.isSome = true := by
  cases externs <;> cases smallTags <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `RouteProfile.closuresAt` in the runtime of the claims at the nesting depth `depth`. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteProfile.closures
    (input : Closing.Input) (inline : input.inlineClosure = true) (globals : GlobalInfo)
    (depth : Nat) (ghost : MpzGhost)
    (definitionNamesNodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externs : Source.Model.Externs := .none) (smallTags : Bool := false) :
    RouteProfile input.program
      (contractArrayRuntimeOver
        (nestedRouteBase input.program (externBase externs (routeBase input.program)) depth ghost)
        ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      ((Source.Model.primsAt smallTags).withPartialApply globals) :=
  .closuresAt input inline globals (.claims externs input.program depth ghost) definitionNamesNodup
    smallTags

end CertiLean.EndToEnd
