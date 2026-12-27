/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.WorldReached
public import CertiLean.Tactic.Certify.Route.Raise

/-!
# Certified functions in every program that contains their C file

A closure that a function applies may come from any C file of the program. So a claim about closures
has to hold in the program of all these files, at one tie for all of them. This module gives it: the
kernel checks a module at its own C file and at its own switches, and the module then has its claims
in every program that contains this file, at every larger tie.

A program contains the file here up to the names of parameters, local variables, temporaries and
labels (`Clight.ProgramInput.ContainsUpToLocals`). Lean numbers these over all functions of a C file,
so the C file of a whole module, and a file with another part of it, have the same functions under
other local names. The C function of a claim is the one of the certificate under any local names
which are not names of definitions of the program (`RouteFunction.renameLocals`), so also the one
that the program has (`Clight.ProgramInput.ContainsUpToLocals.function_mem`).

* `RouteFunction.RefinesIn f file need`: **the claim of `f` in every program that contains the C file
  `file`**, over every base runtime with the layers of the route and the contracts that the module of `f`
  uses (`RouteRuntime`, `RouteFunction.contracts`), and at every tie with the switches `need`
  (`RouteConfig.Extends`). `RouteFunction.CertifiedIn` adds that
  `lean_apply_n` may call the C function of `f` for its closures and that its module passes the check
  of its setters and deletions.
* `RouteFunction.RefinesIn.of_contains`: the claim in the programs that contain the file as it is
  gives it in those that contain it up to local names, because a call has the same results under all
  local names (`RouteFunction.Refines.of_renameLocals`).
* `Closing.Input.refinesIn`: every module with checked bodies has the claim. Only the bodies
  are checked with the program as a variable (`Closing.CalleesEverywhere`). Every other premise is a
  fact about the C file, which larger programs keep (`FunctionsEverywhere`, `TablesFile`,
  `BuiltEverywhere`).
* `World.ofFiles`: certified functions of any C files that a program contains are a world of this
  program (`World`).
* `RouteFunction.RefinesOverWorlds`, `RouteFunction.RefinesIn.overWorlds`: **in every program that
  contains the C file of `f`, for every closed world of certified functions of this program that has
  every function which the module of `f` partially applies, `f` refines from every caller where the
  arguments, the closed terms of `f`, those of the functions of the world and the values that other threads
  store reach only closures of
  functions of the world**, at any depth of fields and captured values. It has no premise on runs. The
  runs are those of the source model, where a callback runs with the primitives of its own
  certificate.

All results are for every program and every module (compiler IR → C refinement).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- The projection identifiers of the inline-closure header. -/
local notation "headerIds" => Program.GeneratedMainInlineHeader.identifiers.projection

/-! ## The base runtimes -/

/-- **Every base runtime with the layers and one trace becomes one by adding contracts**
(`contractArrayRuntimeOver`), when it has those of the tables, for calls of them, and of the `Int`
arithmetic. So a claim over all base runtimes also holds where the contracts of big numbers are part
of the runtime of every program: it then has no premise on them. -/
theorem RouteRuntime.added {program : CheckedProgram} {base : MpzGhost → Runtime.Interface}
    {externs : Source.Model.Externs} {asked : List Contract.Entry}
    (layers : ∀ ghost, RouteLayers program (base ghost) ghost externs.on)
    (tables :
      externs.on = true →
        ∀ ghost, ContractLayer.IncludesOf (routeTableEntries externs.gives) (base ghost) ghost)
    (ints : ∀ ghost, ContractLayer.IncludesOf Contract.IntArith.family.entries (base ghost) ghost)
    (silent : ∀ ghost, ∀ trace : (base ghost).Trace, trace = (base ghost).emptyTrace)
    (known : ∀ ⦃entry⦄, entry ∈ asked → entry ∈ Closing.mapContracts := by known_contracts) :
    RouteRuntime program (fun ghost => contractArrayRuntimeOver (base ghost) ghost) externs
      asked where
  layers ghost := (layers ghost).arrays
  tables on ghost := (tables on ghost).lift _
  arrays _ ghost := contractArrayRuntimeOver_arrays (base ghost) ghost
  contracts ghost :=
    (Closing.mapContracts_of_layers (ContractLayer.includesOf_union _ _ _)
      ((ints ghost).lift _)).mono known
  silent := silent

/-- **The runtime with every outcome of all contracts is one** (`headerRouteBase`), with the contracts of the tables
of standard externs when `provided` has them, for every list of contracts that a function map can use. So a claim at
every base runtime holds at this one. -/
theorem RouteRuntime.base {externs provided : Source.Model.Externs} {asked : List Contract.Entry}
    (given : externs.on = true → provided = externs) (program : CheckedProgram)
    (known : ∀ ⦃entry⦄, entry ∈ asked → entry ∈ Closing.mapContracts := by known_contracts) :
    RouteRuntime program (headerRouteBase provided program) externs asked :=
  .added (.base (fun on => (congrArg _ (given on)).trans on) program)
    (fun on => by
      obtain rfl := given on
      cases provided with
      | none => exact absurd on Bool.false_ne_true
      | tables gives => exact externBase_contracts gives _)
    (externBase_intArith provided program) (externBase_silent (routeBase_silent program)) known

/-- The base runtimes for a program are those for every program with the same composite types. -/
theorem RouteRuntime.congr {first second : CheckedProgram}
    (composites : second.composites = first.composites) {base : MpzGhost → Runtime.Interface}
    {externs : Source.Model.Externs} {asked : List Contract.Entry}
    (runtime : RouteRuntime first base externs asked) : RouteRuntime second base externs asked :=
  { runtime with layers := fun ghost => (runtime.layers ghost).congr composites }

/-! ## The claims -/

namespace RouteFunction

/-- **The claim of `f` in every program that contains the C file `file`** up to local names and has an
initial memory, over every base runtime with the layers of the route and the contracts of `f` and at
every tie `more` with the switches `need`: `RouteFunction.Refines`, for the C function of `f` under all local
names `names` that are not names of definitions of the program. -/
def RefinesIn (f : RouteFunction) (file : Clight.ProgramInput) (need : RouteConfig) : Prop :=
  ∀ program : CheckedProgram, program.input.ContainsUpToLocals file →
    (∃ memory, Global.initialMemory program.input = some memory) →
      ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base f.externs f.contracts →
        ∀ more : RouteConfig, more.Extends need → (more.drops || more.closures) = true →
          ∀ names : Clight.Renaming, names.Fixes program.input →
            (f.renameLocals names).Refines more base program headerIds

/-- **The claim in the programs that contain the C file as it is gives the claim in those that contain
it up to local names** (`Refines.of_renameLocals`). -/
theorem RefinesIn.of_contains {f : RouteFunction} {file : Clight.ProgramInput} {need : RouteConfig}
    (refines :
      ∀ program : CheckedProgram, program.input.Contains file →
        (∃ memory, Global.initialMemory program.input = some memory) →
          ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base f.externs f.contracts →
            ∀ more : RouteConfig, more.Extends need → (more.drops || more.closures) = true →
              f.Refines more base program headerIds) :
    f.RefinesIn file need := by
  rintro program ⟨renamings, fixes, contains⟩ ⟨memory, starts⟩ base runtime more le tied names fixed
  have same := SameCalls.renameLocals fixes
  exact .of_renameLocals fixes
    (refines (program.renameLocals renamings) contains
      ⟨memory, (Global.initialMemory_renameLocals renamings program.input).trans starts⟩ base
      (runtime.congr same.composites) more le tied) fixed

/-- The claim in a program that contains the file, for the C function with the local names of the
file. -/
theorem RefinesIn.refines {f : RouteFunction} {file : Clight.ProgramInput} {need : RouteConfig}
    (refines : f.RefinesIn file need) {program : CheckedProgram}
    (contains : program.input.ContainsUpToLocals file)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    {base : MpzGhost → Runtime.Interface} (runtime : RouteRuntime program base f.externs f.contracts)
    {more : RouteConfig} (le : more.Extends need) (tied : (more.drops || more.closures) = true) :
    f.Refines more base program headerIds :=
  f.renameLocals_refl ▸ refines program contains starts base runtime more le tied .refl (.refl _)

/-- **`f` may be called through its closures in every program that contains the C file `file`** up to
local names: its claim (`RefinesIn`), the check of the setters and the deletions of its module
(`inPlace`), and at every code map with the pointers of such a program `lean_apply_n` may call its C
function (`Closing.ClosureCode`), which has some local names there. -/
structure CertifiedIn (f : RouteFunction) (file : Clight.ProgramInput) (need : RouteConfig) :
    Prop where
  refines : f.RefinesIn file need
  declared : f.declaration ∈ f.P
  isCode : f.declaration.value = .code f.code
  inPlace : CertiLean.Runtime.declsInPlace f.P = true
  closureCode :
    ∀ program : CheckedProgram, program.input.ContainsUpToLocals file →
      ∀ codes, CodePointers program f.context codes →
        ∃ names : Clight.Renaming, names.Fixes program.input ∧
          Closing.ClosureCode program Runtime.Interface.empty codes f.declaration
            (f.function.renameLocals names)

/-- In a program that contains the file the function is certified, at every tie with its switches. -/
theorem CertifiedIn.certified {f : RouteFunction} {file : Clight.ProgramInput} {need : RouteConfig}
    (certified : f.CertifiedIn file need) {program : CheckedProgram}
    (contains : program.input.ContainsUpToLocals file)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    {base : MpzGhost → Runtime.Interface} (runtime : RouteRuntime program base f.externs f.contracts)
    {more : RouteConfig} (le : more.Extends need) (tied : (more.drops || more.closures) = true) :
    f.Certified more base program headerIds where
  refines := certified.refines.refines contains starts runtime le tied
  declared := certified.declared
  isCode := certified.isCode
  inPlace := certified.inPlace
  closureCode := certified.closureCode program contains

/-- **The claim of `f` over all worlds of `program`**, over the base runtimes `base` and at the tie
`more`. Take any world `w` of certified functions of this program that is closed: it has every
function that the modules of its functions partially apply, and also those that the module of `f`
partially applies (`applied`). Then at every code map with the pointers of the program for `f` and
for all functions of `w` (one map for all of them, `World.Named`) and every nesting depth, from all
callers where `warm` holds and where the arguments, the closed terms of `f`, those of the functions
of `w` and the values that other threads store (`World.Roots`) reach only closures of functions of `w`
(`State.ClosuresOf`), every terminating
run of the body of `f` is a run of its C function under the counts and the tie. The source runs are
those over the calls of the world and any calls `foreign` of functions outside it, so no run is left
out because of the functions whose closures it applies.

The claim is silent where the source model has no run. An application has one only with exactly the
arguments that the closure still needs, at most 16 in all, and not of a closure that is shared
between threads with a single reference left. A callback runs with the primitives of its own
certificate (`RouteFunction.primitives`): one with `smallTags` has a run only where its `cases` read
tags below `2 ^ 32`, also when `f` has no such bound. -/
def RefinesOverWorldsOf (f : RouteFunction) (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (more : RouteConfig) : Prop :=
  ∀ w : World more base program headerIds, w.Closed →
    (∀ name ∈ modulePaps f.P, w.Names name) →
      ∀ codes, w.Named codes → CodePointers program f.context codes →
        ∀ warm : (Block → Prop) → BlockAllocation → Memory.State → Prop,
          WarmTransport warm → WarmMono warm →
            (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
              f.Tables program reserved allocation memory) →
              (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
                w.Tables reserved allocation memory) →
                ∀ foreign : Nat → SourceCalls,
                  (∀ depth ⦃name arguments state later result⦄,
                    foreign depth name arguments state later result → ¬ w.Names name) →
                    ∀ depth,
                      RouteWarmModuleCallRefinesFrom
                        (fun arguments state => state.ClosuresOf (w.Roots f arguments) w.Names)
                        codes f.globals more (nestedRouteBase program base (depth + 1))
                        (f.primitives.withApplyClosure
                          (MatchedApplyClosure
                            (gradedCalls f.primitives f.globals f.P f.built (w.callsWith foreign)
                              depth)))
                        warm program headerIds f.P f.function f.declaration f.code

/-- **The claim of `f` over all worlds**: in every program that contains the C file `file` of `f` up
to local names and has an initial memory, over all base runtimes with the layers of the route and at
every tie with the switches `need`, `f` refines over all closed worlds of certified functions of the
program (`RefinesOverWorldsOf`). It is the claim of the C function of `f` under all local names
`names` that are not names of definitions of the program, so also of the one that the program has. -/
def RefinesOverWorlds (f : RouteFunction) (file : Clight.ProgramInput) (need : RouteConfig) : Prop :=
  ∀ program : CheckedProgram, program.input.ContainsUpToLocals file →
    (∃ memory, Global.initialMemory program.input = some memory) →
      ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base f.externs f.contracts →
        ∀ more : RouteConfig, more.Extends need →
          ∀ names : Clight.Renaming, names.Fixes program.input →
            (f.renameLocals names).RefinesOverWorldsOf program base more

/-- **A function with its claim in every program that contains its C file has its claim over all
worlds** (`World.refines_reached`). -/
theorem RefinesIn.overWorlds {f : RouteFunction} {file : Clight.ProgramInput} {need : RouteConfig}
    (refines : f.RefinesIn file need) (declared : f.declaration ∈ f.P)
    (isCode : f.declaration.value = .code f.code) : f.RefinesOverWorlds file need :=
  fun program contains starts base runtime more le names fixed w closed applied _ named codePointers _
      transport mono own tables _ apart depth =>
    w.refines_reached (f := f.renameLocals names) closed named
      (refines program contains starts base runtime more le w.tied names fixed) declared isCode
      applied codePointers transport mono own tables apart depth

/-- The claim over all worlds of a program that contains the file, for the C function with the local
names of the file. -/
theorem RefinesOverWorlds.refines {f : RouteFunction} {file : Clight.ProgramInput}
    {need : RouteConfig} (refines : f.RefinesOverWorlds file need) {program : CheckedProgram}
    (contains : program.input.ContainsUpToLocals file)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    {base : MpzGhost → Runtime.Interface} (runtime : RouteRuntime program base f.externs f.contracts)
    {more : RouteConfig} (le : more.Extends need) : f.RefinesOverWorldsOf program base more :=
  f.renameLocals_refl ▸ refines program contains starts base runtime more le .refl (.refl _)

end RouteFunction

/-- **Certified functions of the C files of a program are a world of the program**: the functions
`functions`, each with a C file that the program contains up to local names and with switches that
the tie `more` of the world has, over base runtimes with the contracts of the tables of standard
externs. The foreign calls of all these functions have the answers of the base runtimes (`answers`),
which have the contracts that the claims of the functions ask for (`contracts`).
Two of these files may have the same function under other local names. -/
def World.ofFiles {program : CheckedProgram}
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    {base : MpzGhost → Runtime.Interface} {externs : Source.Model.Externs}
    {asked : List Contract.Entry} (runtime : RouteRuntime program base externs asked)
    {more : RouteConfig} (tied : (more.drops || more.closures) = true)
    (functions : RouteFunction → Prop)
    (answers : ∀ ⦃f⦄, functions f → f.externs.on = true → externs = f.externs)
    (certified :
      ∀ ⦃f⦄, functions f → ∃ file need, f.CertifiedIn file need ∧
        program.input.ContainsUpToLocals file ∧ more.Extends need)
    (contracts :
      ∀ ⦃f⦄, functions f → ∀ ⦃entry⦄, entry ∈ f.contracts → entry ∈ asked := by member_contracts) :
    World more base program headerIds where
  functions := functions
  certified f member :=
    have ⟨_, _, certified, contains, le⟩ := certified member
    certified.certified contains starts (runtime.any (answers member) (contracts member)) le tied
  tied := tied
  silent := runtime.silent

/-! ## The facts of a C file in the programs that contain it -/

namespace Closing

/-- The composite environment of a program is the one of every file that is linked into it. -/
theorem composites_of_links {larger smaller : CheckedProgram} {own : Clight.Function → Bool}
    (links : smaller.input.LinksInto larger.input own) : larger.composites = smaller.composites :=
  Except.ok.inj (larger.compositeCheck.symm.trans
    (links.compositeTypes ▸ smaller.compositeCheck))

section Targets

variable {larger smaller : CheckedProgram} {functions : Name → Option Clight.Function}

/-- A function that `lean_apply_n` can call initializes no module: its parameters are objects. -/
theorem not_initializer_of_type {function : Clight.Function} {arity : Nat}
    (type : ClightSemantics.functionType function =
      ClosureApplicationRuntimeLayer.calleeFunctionType arity) :
    Program.isModuleInitializer function = false := by
  unfold Program.isModuleInitializer
  split
  · next same =>
    rw [ClightSemantics.functionType, ClosureApplicationRuntimeLayer.calleeFunctionType,
      same] at type
    match arity, (Clight.CType.function.inj type).1 with
    | _ + 1, parameters => exact Clight.CType.noConfusion (List.cons.inj parameters).1
  · rfl

/-- A call target of a C file in a program that contains it, when it initializes no module. -/
def _root_.CertiLean.CompCert.V318.Concrete.Runtime.CallTarget.within
    (target : CallTarget smaller functions) (contains : larger.input.Contains smaller.input)
    (ordinary : Program.isModuleInitializer target.function = false) :
    CallTarget larger functions :=
  { target with
    member := contains.mem target.member (.internal ordinary)
    definitionNamesNodup := contains.nodup }

/-- A once cell of a C file in a program that contains it. -/
def _root_.CertiLean.CompCert.V318.Concrete.Runtime.OnceTarget.within (target : OnceTarget smaller)
    (contains : larger.input.Contains smaller.input) : OnceTarget larger :=
  { target with
    onceMember := contains.mem target.onceMember (.inl rfl)
    stateOffset := composites_of_links contains.toLinksInto ▸ target.stateOffset
    initDefined := contains.name_mem target.initDefined }

/-- The call table of a C file in a program that contains it. The targets are those that initialize no
module, and no generated call has another. -/
def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.within
    (module : BodyModule smaller functions) (contains : larger.input.Contains smaller.input) :
    BodyModule larger functions where
  targets := module.targets.filterMap fun target =>
    if ordinary : Program.isModuleInitializer target.function = false then
      some (target.within contains ordinary)
    else none
  statics := module.statics
  onces := module.onces.map (·.within contains)

end Targets

namespace Input

variable {input : Input} {members : List Input}

section Entry

variable {whole : Clight.ProgramInput}

/-- The entry facts of a callee do not depend on its program. -/
theorem CalleeEntryReady.within (ready : input.CalleeEntryReady)
    (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory) :
    (input.within whole contains starts).CalleeEntryReady :=
  ⟨ready.value, ready.function, ready.entry, ready.namesNodup, ready.localNamesNodup,
    ready.notExtern, ready.parametersNodup, ready.voidTypes⟩

/-- The entry facts of a callee of the counted route do not depend on its program. -/
theorem RouteCalleeReady.within (ready : input.RouteCalleeReady)
    (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory) :
    (input.within whole contains starts).RouteCalleeReady :=
  { ready.toCalleeEntryReady.within contains starts with
    body := ready.body
    selfCalls := ready.selfCalls }

/-- The callee of a body of the counted route in the program `whole`. -/
noncomputable def RouteCalleeReady.calleeWithin (ready : input.RouteCalleeReady)
    (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory)
    (runtime : Runtime.Interface) :
    JoinedCallee (input.within whole contains starts).program runtime :=
  (ready.within contains starts).callee _ runtime

/-- A member of a module with a checked body in the program `whole` gives the premise of the module
theorem at its declaration (`ClosureCalleeReady`). -/
theorem RouteCalleeReady.closureCallee (ready : input.RouteCalleeReady) (mem : input ∈ members)
    {contains : whole.Contains input.whole}
    {starts : ∃ memory, Global.initialMemory whole = some memory} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
    {smallTags closures : Bool} {globals : GlobalInfo}
    {functions : Name → Option Clight.Function} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {excluded : List Name}
    {checked : List (Decl .impure)}
    (lookup : functions input.declaration.name = some input.function)
    (staticChecked : input.staticTableCheck pointers = true)
    (cellsChecked : input.onceCellsCheck cells = true)
    (bodyReady :
      RouteBodyReady (input.within whole contains starts).programCertificate
        (input.within whole contains starts).program runtime projectionIds
        (members.map Input.declaration)
        ((Source.Model.primsAt smallTags).withPartialApply globals) functions
        (ready.calleeWithin contains starts runtime) pointers cells true (joinsOf input.declaration)
        need.drops need.tags need.scalars closures excluded checked JoinEnv.empty
        (ready.calleeWithin contains starts runtime).code) :
    ClosureCalleeReady (input.within whole contains starts) members runtime projectionIds need
      smallTags globals functions pointers cells excluded checked input.declaration closures :=
  ⟨ready.calleeWithin contains starts runtime, rfl, rfl, lookup, ⟨input, mem, rfl⟩,
    (of_staticTableCheck staticChecked).2, (of_onceCellsCheck cellsChecked).2, bodyReady⟩

end Entry

/-! ### The check of a body with the program as a variable -/

section Body

/-- The lowered C file of the input defines the wrapper `lean_obj_tag_nat` of `lean_obj_tag`, the C
function of `getObjTagNat`. -/
def DefinesObjectTag (input : Input) : Prop :=
  input.evaluation.lowered.definitions.lookup
      (LP64ClightContext.sourceIdentifier "lean_obj_tag_nat") =
    some (.function (.internal
      (ObjectTagNatClight.objectTagNatFunction LP64ClightContext.sourceIdentifier)))

/-- The profile of the check of a body of the C file of `input` in the program `whole`:
`RouteProfile.closuresAt`, with the calls of `getObjTagNat` when the file defines its C function
(`objectTag`), and with the natural literals of 64 bits when the program of `input` has the function
that they call (`words`). -/
noncomputable def profileWithin (input : Input) (inline : input.inlineClosure = true)
    (globals : GlobalInfo) (objectTag : Option (PLift input.DefinesObjectTag))
    (words : Option (PLift input.DefinesWords))
    {whole : Clight.ProgramInput} (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory) {runtime : Runtime.Interface}
    {ghost : MpzGhost} {externs : Bool}
    (layers : RouteLayers (input.within whole contains starts).program runtime ghost externs)
    (smallTags : Bool) :
    RouteProfile (input.within whole contains starts).program runtime headerIds
      (input.within whole contains starts).header
      ((Source.Model.primsAt smallTags).withPartialApply globals) :=
  let profile := RouteProfile.closuresAt (input.within whole contains starts) inline globals layers
    contains.nodup smallTags
  let profile := match words with
    | none => profile
    | some ⟨words⟩ => profile.withWords (words.within contains starts)
  match objectTag with
  | none => profile
  | some ⟨wrapper⟩ =>
      RouteProfile.withObjectTag (input.within whole contains starts) inline contains.nodup wrapper
        profile

/-- The check of a node of a body of the C file of `input` in the program `whole`
(`RouteWitness.check`): with the call table of the C file, at the switches `need` and `closures` and
under the join declarations `env`. The kernel evaluates it with `whole` as a variable, since the
check reads the program only at the C file. -/
noncomputable def RouteCalleeReady.checkWithin (ready : input.RouteCalleeReady)
    (inline : input.inlineClosure = true) (globals : GlobalInfo)
    (objectTag : Option (PLift input.DefinesObjectTag)) (words : Option (PLift input.DefinesWords))
    (members : List Input)
    {functions : Name → Option Clight.Function} (module : BodyModule input.program functions)
    (need : RouteConfig) (smallTags closures : Bool) (excluded : List Name)
    (checked : List (Decl .impure)) (witness : RouteWitness) (env : List (FunDecl .impure))
    (code : Code .impure) {whole : Clight.ProgramInput} (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory) {runtime : Runtime.Interface}
    {ghost : MpzGhost} {externs : Bool}
    (layers : RouteLayers (input.within whole contains starts).program runtime ghost externs) :
    Bool :=
  witness.check
    (input.profileWithin inline globals objectTag words contains starts layers smallTags)
    (module.within (larger := (input.within whole contains starts).program) contains)
    (members.map Input.declaration)
    (ready.calleeWithin contains starts runtime) true (joinsOf input.declaration) need.drops
    need.tags need.scalars closures excluded checked env code

/-- **The body of `input` is checked in every program that contains `input.whole`**, over every
runtime with the layers of the route: each node is one that the route simulates (`RouteBodyReady`).
-/
def RouteCalleeReady.BodyEverywhere (ready : input.RouteCalleeReady) (members : List Input)
    (need : RouteConfig) (externs smallTags closures : Bool) (globals : GlobalInfo)
    (functions : Name → Option Clight.Function) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (excluded : List Name)
    (checked : List (Decl .impure)) : Prop :=
  ∀ (whole : Clight.ProgramInput) (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory) (runtime : Runtime.Interface)
    (ghost : MpzGhost),
    RouteLayers (input.within whole contains starts).program runtime ghost externs →
      RouteBodyReady (input.within whole contains starts).programCertificate
        (input.within whole contains starts).program runtime headerIds
        (members.map Input.declaration) ((Source.Model.primsAt smallTags).withPartialApply globals)
        functions (ready.calleeWithin contains starts runtime) pointers cells true
        (joinsOf input.declaration) need.drops need.tags need.scalars closures excluded checked
        JoinEnv.empty (ready.calleeWithin contains starts runtime).code

/-- One evaluation of the check with the program, the runtime and the ghost as variables gives the
body in every program that contains `input.whole`. -/
theorem RouteCalleeReady.bodyEverywhere (ready : input.RouteCalleeReady)
    (inline : input.inlineClosure = true) (globals : GlobalInfo)
    (objectTag : Option (PLift input.DefinesObjectTag)) (words : Option (PLift input.DefinesWords))
    (members : List Input)
    {functions : Name → Option Clight.Function} (module : BodyModule input.program functions)
    (need : RouteConfig) (externs smallTags closures : Bool) (excluded : List Name)
    (checked : List (Decl .impure)) (witness : RouteWitness)
    (passes :
      ∀ (whole : Clight.ProgramInput) (contains : whole.Contains input.whole)
        (starts : ∃ memory, Global.initialMemory whole = some memory)
        (runtime : Runtime.Interface) (ghost : MpzGhost)
        (layers : RouteLayers (input.within whole contains starts).program runtime ghost externs),
        ready.checkWithin inline globals objectTag words members module need smallTags closures
          excluded checked witness [] input.code contains starts layers = true) :
    ready.BodyEverywhere members need externs smallTags closures globals functions module.statics
      module.cells excluded checked := by
  intro whole contains starts runtime ghost layers
  have body := RouteWitness.check_sound
    (certified := (input.within whole contains starts).programCertificate) witness [] input.code
    (passes whole contains starts runtime ghost layers)
  have cells :
      (module.within (larger := (input.within whole contains starts).program) contains).cells =
        module.cells := by
    simp only [BodyModule.cells, BodyModule.within, List.map_map]
    rfl
  rw [cells] at body
  exact body

/-- The body in the program of the input itself. -/
theorem RouteCalleeReady.BodyEverywhere.own {ready : input.RouteCalleeReady}
    {need : RouteConfig} {externs smallTags closures : Bool} {globals : GlobalInfo}
    {functions : Name → Option Clight.Function} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {excluded : List Name}
    {checked : List (Decl .impure)}
    (everywhere :
      ready.BodyEverywhere members need externs smallTags closures globals functions pointers cells
        excluded checked) {runtime : Runtime.Interface} {ghost : MpzGhost}
    (layers : RouteLayers input.program runtime ghost externs) :
    RouteBodyReady input.programCertificate input.program runtime headerIds
      (members.map Input.declaration) ((Source.Model.primsAt smallTags).withPartialApply globals)
      functions (ready.callee input.program runtime) pointers cells true (joinsOf input.declaration)
      need.drops need.tags need.scalars closures excluded checked JoinEnv.empty
      (ready.callee input.program runtime).code :=
  everywhere input.whole (.refl input.contains.nodup) input.starts runtime ghost layers

end Body

/-- **The bodies of a module are checked in every program that contains `input.whole`**, over
every runtime with the layers of the route, at the switches of `need` and `closures`. -/
def CalleesEverywhere (input : Input) (members : List Input) (need : RouteConfig)
    (externs smallTags closures : Bool) (globals : GlobalInfo)
    (functions : Name → Option Clight.Function) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (excluded : List Name)
    (checked : List (Decl .impure)) : Prop :=
  ∀ (whole : Clight.ProgramInput) (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory) (runtime : Runtime.Interface)
    (ghost : MpzGhost),
    RouteLayers (input.within whole contains starts).program runtime ghost externs →
      ∀ d ∈ members.map Input.declaration,
        ClosureCalleeReady (input.within whole contains starts) members runtime headerIds need
          smallTags globals functions pointers cells excluded checked d closures

/-- **The function map `functions` is one of the route in every program that contains
`input.whole`** (`RouteFunctions`), over every base runtime with the layers of the route and the
contracts `contracts`, and at every tie. -/
def FunctionsEverywhere (input : Input) (members : List Input) (externs : Source.Model.Externs)
    (contracts : List Contract.Entry) (excluded : List Name) (functions : Name → Option Clight.Function) : Prop :=
  ∀ (whole : Clight.ProgramInput) (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory)
    (base : MpzGhost → Runtime.Interface) (need : RouteConfig),
    RouteRuntime (input.within whole contains starts).program base externs contracts →
      (externs.on = true →
        ExternsUnit externs.gives need base (input.within whole contains starts) members excluded) →
        RouteFunctions need externs.on (input.within whole contains starts).program base headerIds
          (members.map Input.declaration) functions

/-- The function map of a module with the comparisons of the registry, the conversions and the Nat and
the `Int` arithmetic is one in every program that contains `input.whole`
(`CalleeEntryReady.routeFunctions`): a larger program keeps the slices. It asks for the contracts of
these functions (`selectedContracts`). -/
theorem CalleeEntryReady.functionsEverywhere (ready : input.CalleeEntryReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    {externs : Source.Model.Externs} {excluded : List Name}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    FunctionsEverywhere input members externs
      (selectedContracts selection intSelected natSelected arithSelected) excluded
      (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
        natSelected arithSelected pointers cells) :=
  fun _ contains starts _ _ runtime tables =>
    (ready.within contains starts).routeFunctions links linked
      (fun ghost => (runtime.layers ghost).data.isScalar) (sliced.within contains)
      (fun on => (intSliced on).within contains) (fun kind mem => (natSliced kind mem).within contains)
      (fun kind mem => (arithSliced kind mem).within contains) runtime.contracts tables notExtern
      pointers cells

/-- A map without functions of `lean.h` that call the runtime for big numbers asks for no contract. -/
theorem FunctionsEverywhere.unused {externs : Source.Model.Externs} {selection : ContractSelection}
    {intSelected : Bool} {natSelected : List NatArithClight.Kind}
    {arithSelected : List IntArithClight.Kind} {excluded : List Name}
    {functions : Name → Option Clight.Function}
    (none : selection.usesNone intSelected natSelected arithSelected = true)
    (map :
      FunctionsEverywhere input members externs
        (selectedContracts selection intSelected natSelected arithSelected) excluded functions) :
    FunctionsEverywhere input members externs [] excluded functions :=
  selectedContracts_nil none ▸ map

/-- The function map with `lean_nat_abs` is one in every program that contains `input.whole`
(`CalleeEntryReady.routeFunctions_natAbs`). -/
theorem CalleeEntryReady.functionsEverywhere_natAbs (ready : input.CalleeEntryReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    {gives : Source.Model.ForeignAnswers} {excluded : List Name}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets input.program ids boxIds compareIds) :
    FunctionsEverywhere input members (.tables gives)
      (selectedContracts selection intSelected natSelected arithSelected) excluded
      (input.natAbsIntFunctions members links selection intSelected intIds natSelected arithSelected
        ids) :=
  fun _ contains starts _ _ runtime tables =>
    (ready.within contains starts).routeFunctions_natAbs links linked
      (fun ghost => (runtime.layers ghost).data.isScalar) (sliced.within contains)
      (fun on => (intSliced on).within contains) (fun kind mem => (natSliced kind mem).within contains)
      (fun kind mem => (arithSliced kind mem).within contains) runtime.contracts (tables rfl) notExtern
      (fun ghost => (runtime.layers ghost).data.refCount) (targets.within contains)

/-- A map of the route without the names of the closed terms is one in the same programs. -/
theorem FunctionsEverywhere.withoutTables {externs : Source.Model.Externs}
    {contracts : List Contract.Entry} {excluded : List Name}
    {functions : Name → Option Clight.Function}
    (map : FunctionsEverywhere input members externs contracts excluded functions)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    FunctionsEverywhere input members externs contracts excluded
      (Closing.withoutTables functions pointers cells) :=
  fun whole contains starts base need runtime tables =>
    (map whole contains starts base need runtime tables).withoutTables pointers cells

/-- A map of the route joined with the `ofBitVec` conversions that the C file defines
(`RouteFunctions.withConversions`) is one in the same programs: the facts of the conversions
(`slices`) are facts of the file. The conversions use the contracts of the registry. -/
theorem FunctionsEverywhere.withConversions {externs : Source.Model.Externs}
    {contracts : List Contract.Entry} {excluded : List Name}
    {functions : Name → Option Clight.Function}
    (map : FunctionsEverywhere input members externs contracts excluded functions)
    {selected : Source.ScalarKind → Bool}
    (slices : ∀ kind, selected kind = true → Contract.OfBitVec.MkSlice input.program kind
      (Contract.OfBitVec.lp64Identifiers kind) (Contract.OfBitVec.lp64MkIdentifiers kind)
      Contract.OfBitVec.externalDec)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    FunctionsEverywhere input members externs (contracts ++ Contract.registry) excluded
      (Closing.withConversions functions selected pointers cells) :=
  fun whole contains starts base need runtime tables =>
    (map whole contains starts base need
      (runtime.any (fun _ => rfl) fun _ => List.mem_append_left _) tables).withConversions
      (fun kind on => (slices kind on).within contains (by kept_definition))
      (fun ghost => (runtime.layers ghost).data.isScalar)
      (fun ghost => (runtime.layers ghost).data.refCount)
      (fun ghost => (runtime.contracts ghost).mono fun _ => List.mem_append_right _)
      notExtern pointers cells

/-- Whether the lowered C file of `input`, or its header, has a definition at the C name of every
standard extern of the function table of `input`. -/
noncomputable def externsCheck (input : Input) : Bool :=
  input.resolved.functions.entries.all fun info =>
    match info.callMode with
    | .standardExtern cName =>
        let number := (LP64ClightContext.sourceIdentifier cName).number
        (input.evaluation.lowered.definitions.any fun entry => entry.1.number == number) ||
          input.file.definitions.any fun entry => entry.1.number == number
    | _ => true

/-- A program that contains a C file which passes `externsCheck` declares the standard externs of
its function table. -/
theorem of_externsCheck (checked : input.externsCheck = true) {program : CheckedProgram}
    (contains : program.input.Contains input.file) :
    DeclaresExterns program (input.resolved.context input.runtime).functionInfo := by
  intro name info cName identifier found mode named
  rw [Resolve.FunctionSection.context_functionInfo] at found
  have listed := List.mem_of_find?_eq_some found
  have entry := List.all_eq_true.mp checked info listed
  rw [mode] at entry
  obtain rfl := Option.some.inj named.symm
  have at_ {definitions : List (Clight.Ident × Clight.GlobDef)}
      (hit : (definitions.any fun entry =>
        entry.1.number == (LP64ClightContext.sourceIdentifier cName).number) = true) :
      ∃ definition, (LP64ClightContext.sourceIdentifier cName, definition) ∈ definitions := by
    obtain ⟨⟨identifier, definition⟩, member, equal⟩ := List.any_eq_true.mp hit
    have equal : identifier = LP64ClightContext.sourceIdentifier cName :=
      Clight.Positive.toNat_injective (by simpa [Clight.Positive.number_eq_toNat] using equal)
    exact ⟨definition, equal ▸ member⟩
  have ⟨_, member⟩ : ∃ definition,
      (LP64ClightContext.sourceIdentifier cName, definition) ∈ input.file.definitions := by
    rcases Bool.or_eq_true_iff.mp entry with lowered | whole
    · have ⟨definition, member⟩ := at_ lowered
      exact ⟨definition, Program.mem_assembled_of_mem_lowered member⟩
    · exact at_ whole
  have ⟨definition, member, _⟩ := contains.definitions _ member
  exact ⟨definition, member⟩

/-- **What a C file with calls of the tables of standard externs gives to its claims** in every
program that contains it: its definitions at the C names of the operations are the ones that the
contracts describe (`defined`), it declares the standard externs of its function table
(`declares`), and no member declares the name of an operation (`outside`). -/
structure TablesFile (need : RouteConfig) (input : Input) (members : List Input)
    (excluded : List Name) : Prop where
  defined : TablesDefined need input.program excluded
  declares : DeclaresExterns input.program (input.resolved.context input.runtime).functionInfo
  outside : declaresTable (input :: members) = false

/-- A module without such calls has nothing to give. -/
theorem TablesFile.none {need : RouteConfig} {excluded : List Name} (never : false = true) :
    TablesFile need input members excluded :=
  absurd never Bool.false_ne_true

/-- The facts of the C file from those of the program of the input (`ExternsReady`) and from one
check by the kernel. -/
theorem TablesFile.of_ready {gives : Source.Model.ForeignAnswers} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {excluded : List Name}
    (ready : ExternsReady gives need input.program base (input :: members) excluded)
    (checked : input.externsCheck = true) :
    TablesFile need input members excluded :=
  { defined := ready.defined
    declares := of_externsCheck checked input.contains
    outside := ready.outside }

/-- The facts of the C file give the premise of the claims in a program that contains it
(`ExternsUnit`), at every tie with the switches of the file. -/
theorem TablesFile.unit {gives : Source.Model.ForeignAnswers} {need more : RouteConfig}
    {excluded : List Name} (file : TablesFile need input members excluded) (le : more.Extends need)
    {whole : Clight.ProgramInput} (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory)
    {base : MpzGhost → Runtime.Interface}
    (contracts : ∀ ghost, ContractLayer.IncludesOf (routeTableEntries gives) (base ghost) ghost)
    (arrays : ∀ ghost, ContractLayer.IncludesOf tableRunEntries (base ghost) ghost) :
    ExternsUnit gives more base (input.within whole contains starts) members excluded :=
  ⟨contracts, arrays, (file.defined.raise le).within contains file.declares, file.outside⟩

/-- **The functions `built` of a module have C functions that `lean_apply_n` may call in every program
that contains `input.whole`** (`BuiltCode`). -/
def BuiltEverywhere (input : Input) (members : List Input)
    (functions : Name → Option Clight.Function) (built : List Name) : Prop :=
  ∀ program : CheckedProgram, program.input.Contains input.whole →
    ∀ codes, CodePointers program (input.resolved.context input.runtime) codes →
      BuiltCode program Runtime.Interface.empty functions (members.map Input.declaration) codes built

/-- `BuiltEverywhere` from the checks of `BuiltCode.of_checks` at the C file. -/
theorem BuiltEverywhere.of_checks {functions : Name → Option Clight.Function} {built : List Name}
    (checks :
      ∀ member ∈ members, member.declaration.name ∈ built →
        ∃ target : CallTarget input.program functions,
          target.name = member.declaration.name ∧
            builtCheck (input.resolved.context input.runtime) member.declaration
                target.identifier = true ∧
              ClightSemantics.functionType target.function =
                ClosureApplicationRuntimeLayer.calleeFunctionType
                  member.declaration.params.toList.length) :
    BuiltEverywhere input members functions built :=
  fun _ contains _ pointers => .of_checks pointers fun member mem listed =>
    have ⟨target, named, checked, type⟩ := checks member mem listed
    ⟨target.within contains (not_initializer_of_type type), named, checked, type⟩

/-- A module that builds no closure of its own functions has nothing to check. -/
theorem BuiltEverywhere.nil {functions : Name → Option Clight.Function} :
    BuiltEverywhere input members functions [] :=
  fun _ _ _ _ _ _ listed => absurd listed List.not_mem_nil

/-- The bodies of a module at the switches `need` are ready at every tie with these switches, for
bodies that apply closures, when they fill their wide constructors or `need` has the scalar fields
(`wide`). -/
theorem ClosureCalleeReady.raise {runtime : Runtime.Interface} {ghost : MpzGhost} {externs : Bool}
    (inline : input.inlineClosure = true)
    (layers : RouteLayers input.program runtime ghost externs)
    {need more : RouteConfig} (le : more.Extends need) {smallTags closures : Bool}
    {globals : GlobalInfo} {functions : Name → Option Clight.Function}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {excluded : List Name}
    {checked : List (Decl .impure)} {d : Decl .impure}
    (wide : (need.scalars || RouteWitness.wideChecks [d]) = true)
    (ready :
      ClosureCalleeReady input members runtime headerIds need smallTags globals functions pointers
        cells excluded checked d closures) :
    ClosureCalleeReady input members runtime headerIds more smallTags globals functions pointers
      cells excluded checked d := by
  obtain ⟨callee, rfl, context, lookup, holder, statics, onces, body⟩ := ready
  refine ⟨callee, rfl, context, lookup, holder, statics, onces, ?_⟩
  obtain ⟨constructors, header, layer, setters, little⟩ :=
    RouteProfile.closuresAt_setters input inline globals layers input.contains.nodup smallTags
  have cover : WideCovered input.program runtime headerIds input.header
      ((Source.Model.primsAt smallTags).withPartialApply globals)
      { need.toRouteNeeds with closures := closures } { more.toRouteNeeds with closures := true }
      callee.code := by
    rcases Bool.or_eq_true_iff.mp wide with on | wide
    · exact .unchanged fun _ => on
    · exact .of_wideCheck _ constructors header layer setters little
        (by simpa [RouteWitness.wideChecks, callee.value] using wide)
  exact RouteBodyReady.mono
    (need := { need.toRouteNeeds with closures := closures })
    (more := { more.toRouteNeeds with closures := true })
    { le.toExtends with closures := fun _ => rfl } cover body

/-- **A module of the counted route has its claims in every program that contains `input.whole`**,
the program of the input: its C file, or a program that contains it (`Input.withWords`). They ask the
base runtimes for the contracts of the function map (`contracts`). The
premises are the checks of the module at the C file of `input`, at its own switches `need`: the
facts of the tables of standard externs (`tables`) when it calls them (`externs`), its names,
declarations and entries, the function map (`map`), the disjoint tables of closed terms, the C
functions of the closures that it builds (`builtCode`), the bodies (`callees`), and the setters of
its wide constructors when it reads no scalar field (`wide`). Then the function of every declaration
of the module has `RefinesIn`, at every value of its closed terms. It holds for every module. -/
theorem refinesIn (inline : input.inlineClosure = true) {need : RouteConfig}
    {externs : Source.Model.Externs} {smallTags closures : Bool} {excluded : List Name}
    (tables : externs.on = true → TablesFile need input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlace (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function} {contracts : List Contract.Entry}
    (map : FunctionsEverywhere input members externs contracts excluded functions)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (disjoint : tablesUnmapped functions pointers cells = true)
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    {globals : GlobalInfo} {built : List Name}
    (builtCode : BuiltEverywhere input members functions built) {checked : List (Decl .impure)}
    (callees :
      CalleesEverywhere input members need externs.on smallTags closures globals functions pointers
        cells excluded checked)
    (wide : (need.scalars || RouteWitness.wideChecks (members.map Input.declaration)) = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    RouteFunction.RefinesIn
      { context := input.resolved.context input.runtime, members, pointers, cells, value, globals,
        built, P := members.map Input.declaration, function, declaration, code, externs, smallTags,
        contracts }
      input.whole need := by
  refine .of_contains fun program contains starts base runtime more le tied => ?_
  have same := within_program (input := input) contains starts
  have runtime : RouteRuntime (input.within program.input contains starts).program base externs
      contracts := same.symm ▸ runtime
  refine (congrArg (fun program => RouteClosuresModuleCallRefines more base program
    (input.resolved.context input.runtime) headerIds members pointers cells value globals built
    (members.map Input.declaration) function declaration code externs smallTags) same).mp ?_
  have unit := fun on : externs.on = true =>
    (tables on).unit le contains starts (runtime.tables on) (runtime.arrays on)
  exact routeClosuresModuleCallRefines (input := input.within program.input contains starts)
    (fun ghost => (runtime.layers ghost).data.isScalar) runtime.silent tied unit notExtern nodups
    recorded entries inPlace (map program.input contains starts base more runtime unit) disjoint
    undeclared (builtCode _ contains)
    (fun depth entry entryHeap d mem =>
      have layers := RouteLayers.nested runtime.layers (depth + 1)
        (MpzGhost.withMalloc entry entryHeap).headed
      ClosureCalleeReady.raise (input := input.within program.input contains starts) inline layers le
        (Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp wide).imp_right fun wide =>
          List.all_eq_true.mpr fun _ found =>
            List.mem_singleton.mp found ▸ List.all_eq_true.mp wide d mem))
        (callees program.input contains starts _ _ layers d mem))
    value valueTyped member isCode mapped

/-- **A function with its claim may be called through its closures in every program that contains its C
file** (`RouteFunction.CertifiedIn`), from the check of the setters and the deletions of its module
(`inPlace`) and the checks of `ClosureCode.of_check` at the C file of `input`: the emitter's function
table has its C name (`checked`), and its C function has the type through which `lean_apply_n` calls
it (`type`). -/
theorem certifiedIn {f : RouteFunction} {need : RouteConfig}
    (refines : f.RefinesIn input.whole need) (declared : f.declaration ∈ f.P)
    (isCode : f.declaration.value = .code f.code)
    (inPlace : CertiLean.Runtime.declsInPlace f.P = true)
    {functions : Name → Option Clight.Function} (target : CallTarget input.program functions)
    (same : target.function = f.function)
    (checked : builtCheck f.context f.declaration target.identifier = true)
    (type :
      ClightSemantics.functionType target.function =
        ClosureApplicationRuntimeLayer.calleeFunctionType f.declaration.params.toList.length) :
    f.CertifiedIn input.whole need where
  refines := refines
  declared := declared
  isCode := isCode
  inPlace := inPlace
  closureCode _ := fun ⟨_, fixes, contains⟩ _ pointers =>
    ClosureCode.of_renameLocals fixes <| same ▸ .of_check (pointers.congr (.renameLocals fixes))
      (target.within contains (not_initializer_of_type type)) checked type

end Input

end Closing

end CertiLean.EndToEnd
