/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.Everywhere

/-!
# Every closed world

The claim of a function `f` over all worlds (`RouteFunction.RefinesOverWorlds`) is about the closed
worlds that have the functions which the module of `f` partially applies. When the C file of `f`
certifies these functions too, they can be added to every closed world, and the world stays closed.
So `f` then refines over every closed world of certified functions, also over the one without
functions, and nothing about its closures is left as a premise:

* `World.union`: the functions of two worlds of a program are a world, and it is closed when both
  are (`World.Closed.union`);
* `RouteFunction.CertifiesBuilt f file need`: each function that the module of `f` partially applies
  may be called through its closures in every program that contains the C file `file`
  (`RouteFunction.CertifiedIn`). `Closing.Input.certifiesBuilt` gives it for a certified module that
  passes `Closing.builtOwnCheck`: every such function is one of the module with a C function that
  `lean_apply_n` may call;
* `RouteFunction.Certifies f names file need`: the same for the functions `names`, which can be more,
  as the functions of the closures that a closed term can hold;
* `RouteFunction.RefinesBesideOf`, `RouteFunction.RefinesOverWorlds.beside`: the claim over every closed
  world beside such functions `names`, for a class of callers. `RefinesOverEveryWorld` and the claim with
  computed closed terms (`Closing.Closure.ClosedTerms`) are its two cases;
* `RouteFunction.RefinesOverEveryWorld`: **the claim of `f` over every closed world**. The callers
  are those where the arguments, the closed terms of `f` and those of the functions of the world reach
  only closures of functions of the world and of functions that the module of `f` partially applies;
* `RouteFunction.RefinesOverWorlds.everyWorld`: the claim over all worlds and `CertifiesBuilt` give
  it.

A function whose module partially applies one that its C file does not certify has no such claim: a
closed world then has to get that function from another certificate.

The condition on the callers is also on the closed terms of `f`, because these can hold closures.
A module that reads no closed terms has none (`RouteFunction.not_stored`), and then the condition is
on the arguments and on the closed terms of the functions of the world.

All results are for every program and every closed world (compiler IR → C refinement).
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

/-- The projection identifiers of the inline-closure header. -/
local notation "headerIds" => Program.GeneratedMainInlineHeader.identifiers.projection

/-! ## The union of two worlds -/

namespace World

variable {need : RouteConfig} {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {w other : World need base program projectionIds}

/-- **The functions of two worlds of a program are a world.** -/
def union (w other : World need base program projectionIds) :
    World need base program projectionIds where
  functions f := w.functions f ∨ other.functions f
  certified _ member := member.elim (w.certified ·) (other.certified ·)
  tied := w.tied
  silent := w.silent

theorem names_union {name : Name} :
    (w.union other).Names name ↔ w.Names name ∨ other.Names name := by
  simp only [Names, union, or_and_right, exists_or]

/-- **The union of two closed worlds is closed.** -/
theorem Closed.union (closed : w.Closed) (others : other.Closed) : (w.union other).Closed := by
  rintro _ (member | member) name applied
  · exact names_union.mpr (.inl (closed member name applied))
  · exact names_union.mpr (.inr (others member name applied))

end World

namespace RouteFunction

/-! ## The functions that a module builds closures of -/

/-- The source runs of a function of the module of `f` with a name in `names`: `source` is a
declaration of this module with its body, over the primitives and the arities of the module. -/
def ModuleSource (f : RouteFunction) (names : List Name) (source : SourceFunction) : Prop :=
  ∃ declaration ∈ f.P, declaration.name ∈ names ∧
    ∃ code, declaration.value = .code code ∧ source = { f.source with declaration, code }

/-- The source runs of a function that the module of `f` partially applies (`ModuleSource`). -/
abbrev BuiltSource (f : RouteFunction) (source : SourceFunction) : Prop :=
  f.ModuleSource (modulePaps f.P) source

/-- **The C file `file` certifies the functions `names`** of the module of `f`: each is a function of
this module, and it may be called through its closures in every program that contains the file
(`RouteFunction.CertifiedIn`). The declarations of the module have distinct names. -/
structure Certifies (f : RouteFunction) (names : List Name) (file : Clight.ProgramInput)
    (need : RouteConfig) : Prop where
  nodup : (f.P.map (·.name)).Nodup
  certified :
    ∀ name ∈ names, ∃ function declaration code, declaration.name = name ∧
      CertifiedIn { f with function, declaration, code } file need

/-- **The C file `file` certifies every function that the module of `f` partially applies**
(`Certifies`). -/
abbrev CertifiesBuilt (f : RouteFunction) (file : Clight.ProgramInput) (need : RouteConfig) : Prop :=
  f.Certifies (modulePaps f.P) file need

/-- It is a fact about the module, the same for each of its functions. -/
theorem Certifies.member {f : RouteFunction} {names : List Name} {file : Clight.ProgramInput}
    {need : RouteConfig} (certifies : f.Certifies names file need) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) :
    Certifies { f with function, declaration, code } names file need :=
  ⟨certifies.nodup, certifies.certified⟩

/-- The function `declaration` of the module of `f`, which may be called through its closures, by its
name. -/
theorem CertifiedIn.named {f : RouteFunction} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {file : Clight.ProgramInput}
    {need : RouteConfig} (certified : CertifiedIn { f with function, declaration, code } file need)
    {name : Name} (same : declaration.name = name) :
    ∃ function declaration code, declaration.name = name ∧
      CertifiedIn { f with function, declaration, code } file need :=
  ⟨function, declaration, code, same, certified⟩

/-- With more functions of the module that may be called through their closures. -/
theorem Certifies.append {f : RouteFunction} {names more : List Name} {file : Clight.ProgramInput}
    {need : RouteConfig} (certifies : f.Certifies names file need)
    (others : ∀ name ∈ more, ∃ function declaration code, declaration.name = name ∧
      CertifiedIn { f with function, declaration, code } file need) :
    f.Certifies (names ++ more) file need :=
  ⟨certifies.nodup, fun name member =>
    (List.mem_append.mp member).elim (certifies.certified name) (others name)⟩

/-- The module of a function without closed terms stores no value. -/
theorem not_stored {f : RouteFunction} (pointers : f.pointers = []) (cells : f.cells = [])
    {value : SourceValue} : ¬ f.Stored value := by
  rintro ⟨_, stored⟩
  rw [pointers, cells] at stored
  cases stored

end RouteFunction

/-- **The source runs of closures of the functions of the world `w` and of the functions `names` of
the module of `f`**, by default those that it partially applies, at each nesting depth, with the calls
`foreign` of other functions beside them (`worldCalls`). -/
def World.callsBeside {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    (w : World need base program projectionIds) (f : RouteFunction) (foreign : Nat → SourceCalls)
    (names : List Name := modulePaps f.P) : Nat → SourceCalls :=
  worldCalls (fun source => (∃ g, w.functions g ∧ g.source = source) ∨ f.ModuleSource names source)
    foreign

namespace RouteFunction

/-! ## The claim over every closed world -/

/-- **The claim of `f` over every closed world of `program`, beside the functions `names` of its own
module, for the callers `callers`**, over the base runtimes `base` and at the tie `more`. Take any
closed world `w` of certified functions of this program, also the one without functions. At every
code map with the pointers of the program for `f` and for all functions of `w` and every nesting
depth, take a caller where `warm` holds and whose arguments and source state are in `callers w`. From
there every terminating run of the body of `f` is a run of its C function under the counts and the
tie. The source runs have the calls of the functions `names` beside those of the world
(`World.callsBeside`), and any calls `foreign` of all other functions. -/
def RefinesBesideOf (f : RouteFunction) (names : List Name) (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (more : RouteConfig)
    (callers :
      World more base program headerIds → List SourceValue → CertiLean.Runtime.State → Prop) :
    Prop :=
  ∀ w : World more base program headerIds, w.Closed →
    ∀ codes, w.Named codes → CodePointers program f.context codes →
      ∀ warm : (Block → Prop) → BlockAllocation → Memory.State → Prop,
        WarmTransport warm → WarmMono warm →
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            f.Tables program reserved allocation memory) →
            (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
              w.Tables reserved allocation memory) →
              ∀ foreign : Nat → SourceCalls,
                (∀ depth ⦃name arguments state later result⦄,
                  foreign depth name arguments state later result →
                    ¬ (w.Names name ∨ name ∈ names)) →
                  ∀ depth,
                    RouteWarmModuleCallRefinesFrom (callers w) codes f.globals more
                      (nestedRouteBase program base (depth + 1))
                      (f.primitives.withApplyClosure
                        (MatchedApplyClosure
                          (gradedCalls f.primitives f.globals f.P f.built
                            (w.callsBeside f foreign names) depth)))
                      warm program headerIds f.P f.function f.declaration f.code

/-- **The claim of `f` over every closed world of `program`**, over the base runtimes `base` and at
the tie `more` (`RefinesBesideOf`): beside the functions that its module partially applies, for the
callers where the arguments, the closed terms of `f` and those of the functions of the world
(`World.Roots`) reach only closures of functions of the world and of these.

It is `RefinesOverWorldsOf` without the premise that the world has the functions which the module of
`f` partially applies. What it says about the source model, and where it is silent, is the same. -/
def RefinesOverEveryWorldOf (f : RouteFunction) (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (more : RouteConfig) : Prop :=
  f.RefinesBesideOf (modulePaps f.P) program base more fun w arguments state =>
    state.ClosuresOf (w.Roots f arguments) fun name => w.Names name ∨ name ∈ modulePaps f.P

/-- **The claim of `f` over every closed world**: in every program that contains the C file `file` of
`f` up to local names and has an initial memory, over all base runtimes with the layers of the route
and at every tie with the switches `need`, `f` refines over every closed world of certified
functions of the program (`RefinesOverEveryWorldOf`). It is the claim of the C function of `f` under
all local names `names` that are not names of definitions of the program. -/
def RefinesOverEveryWorld (f : RouteFunction) (file : Clight.ProgramInput) (need : RouteConfig) :
    Prop :=
  ∀ program : CheckedProgram, program.input.ContainsUpToLocals file →
    (∃ memory, Global.initialMemory program.input = some memory) →
      ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base f.externs →
        ∀ more : RouteConfig, more.Extends need →
          ∀ names : Clight.Renaming, names.Fixes program.input →
            (f.renameLocals names).RefinesOverEveryWorldOf program base more

/-- **A function whose C file certifies functions `names`, among them all that its module partially
applies, has its claim over every closed world beside them.** These functions are a closed world, so
with them every closed world stays closed (`World.Closed.union`) and has what the claim over all
worlds asks for. The callers may be any for which the arguments, the closed terms of `f` and those of
the functions of the world reach only closures of functions of the world and of `names`. -/
theorem RefinesOverWorlds.beside {f : RouteFunction} {file : Clight.ProgramInput}
    {need : RouteConfig} (refines : f.RefinesOverWorlds file need) {names : List Name}
    (certifies : f.Certifies names file need) (built : ∀ name ∈ modulePaps f.P, name ∈ names)
    {program : CheckedProgram} (contains : program.input.ContainsUpToLocals file)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    {base : MpzGhost → Runtime.Interface} (runtime : RouteRuntime program base f.externs)
    {more : RouteConfig} (le : more.Extends need) {locals : Clight.Renaming}
    (fixed : locals.Fixes program.input)
    {callers :
      World more base program headerIds → List SourceValue → CertiLean.Runtime.State → Prop}
    (reach : ∀ w arguments state, callers w arguments state →
      state.ClosuresOf (w.Roots f arguments) fun name => w.Names name ∨ name ∈ names) :
    (f.renameLocals locals).RefinesBesideOf names program base more callers := by
  intro w closed codes named codePointers warm transport mono own tables foreign apart depth
  let mine : World more base program headerIds :=
    { functions := fun g => ∃ function declaration code,
        g = { f with function, declaration, code } ∧ declaration.name ∈ names ∧
          CertifiedIn { f with function, declaration, code } file need
      certified := by
        rintro _ ⟨_, _, _, rfl, _, certified⟩
        exact certified.certified contains starts runtime le w.tied
      tied := w.tied
      silent := w.silent }
  have ofNames : ∀ name ∈ names, mine.Names name := fun name listed =>
    have ⟨_, _, _, same, certified⟩ := certifies.certified name listed
    ⟨_, ⟨_, _, _, rfl, same.symm ▸ listed, certified⟩, same⟩
  have mine_names : ∀ name, mine.Names name ↔ name ∈ names := fun name =>
    ⟨by rintro ⟨_, ⟨_, _, _, rfl, listed, _⟩, rfl⟩; exact listed, ofNames name⟩
  have mine_closed : mine.Closed := by
    rintro _ ⟨_, _, _, rfl, _⟩ name applied
    exact ofNames name (built name applied)
  have names_eq : (w.union mine).Names = fun name => w.Names name ∨ name ∈ names :=
    funext fun name => propext (World.names_union.trans (or_congr .rfl (mine_names name)))
  have roots_eq (arguments : List SourceValue) :
      (w.union mine).Roots (f.renameLocals locals) arguments = w.Roots f arguments := by
    funext value
    refine propext (or_congr .rfl ⟨?_, .imp_right fun ⟨g, member, stored⟩ => ⟨g, .inl member, stored⟩⟩)
    rintro (stored | ⟨g, member | ⟨_, _, _, rfl, _⟩, stored⟩)
    · exact .inl stored
    · exact .inr ⟨g, member, stored⟩
    · exact .inl stored
  have calls_eq :
      (w.union mine).callsWith foreign = w.callsBeside (f.renameLocals locals) foreign names := by
    refine congrArg (worldCalls · foreign) (funext fun source => propext ⟨?_, ?_⟩)
    · rintro ⟨g, member | ⟨_, _, _, rfl, listed, certified⟩, rfl⟩
      · exact .inl ⟨g, member, rfl⟩
      · exact .inr ⟨_, certified.declared, listed, _, certified.isCode, rfl⟩
    · rintro (⟨g, member, rfl⟩ | ⟨declaration, declared, listed, code, isCode, rfl⟩)
      · exact ⟨g, .inl member, rfl⟩
      · obtain ⟨function, found, body, same, certified⟩ := certifies.certified _ listed
        obtain rfl := Source.eq_of_mem_of_name_eq certifies.nodup certified.declared declared same
        obtain rfl := DeclValue.code.inj (certified.isCode.symm.trans isCode)
        exact ⟨_, .inr ⟨function, _, _, rfl, listed, certified⟩, rfl⟩
  have claim := refines program contains starts base runtime more le locals fixed (w.union mine)
    (closed.union mine_closed)
    (fun name applied => World.names_union.mpr (.inr (ofNames name (built name applied))))
    codes
    (by
      rintro _ (member | ⟨_, _, _, rfl, _⟩)
      · exact named member
      · exact codePointers)
    codePointers warm transport mono own
    (by
      rintro _ _ _ held _ (member | ⟨_, _, _, rfl, _⟩)
      · exact tables held member
      · exact own held)
    foreign (by rw [names_eq]; exact apart) depth
  intro entry entryHeap arguments state entryState result bodyState caller
  rw [← calls_eq]
  refine claim entry entryHeap arguments state entryState result bodyState ?_
  show state.ClosuresOf ((w.union mine).Roots (f.renameLocals locals) arguments) (w.union mine).Names
  rw [names_eq, roots_eq]
  exact reach w arguments state caller

/-- **A function whose C file certifies every function that its module partially applies has its
claim over every closed world** (`RefinesOverWorlds.beside`). -/
theorem RefinesOverWorlds.everyWorld {f : RouteFunction} {file : Clight.ProgramInput}
    {need : RouteConfig} (refines : f.RefinesOverWorlds file need)
    (built : f.CertifiesBuilt file need) : f.RefinesOverEveryWorld file need :=
  fun _ contains starts _ runtime _ le _ fixed =>
    refines.beside built (fun _ applied => applied) contains starts runtime le fixed
      fun _ _ _ closures => closures

/-- The claim over every closed world of a program that contains the file, for the C function with
the local names of the file. -/
theorem RefinesOverEveryWorld.refines {f : RouteFunction} {file : Clight.ProgramInput}
    {need : RouteConfig} (refines : f.RefinesOverEveryWorld file need) {program : CheckedProgram}
    (contains : program.input.ContainsUpToLocals file)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    {base : MpzGhost → Runtime.Interface} (runtime : RouteRuntime program base f.externs)
    {more : RouteConfig} (le : more.Extends need) : f.RefinesOverEveryWorldOf program base more :=
  f.renameLocals_refl ▸ refines program contains starts base runtime more le .refl (.refl _)

end RouteFunction

/-! ## The functions that a certified module builds closures of -/

namespace Closing

/-- Whether every function that the module `P` partially applies is one of its declarations, with a
body, and is in `built`. -/
def builtOwnCheck (P : List (Decl .impure)) (built : List Name) : Bool :=
  (modulePaps P).all fun name =>
    built.contains name &&
      P.any fun declaration => declaration.name == name &&
        match declaration.value with
        | .code _ => true
        | .extern _ => false

theorem of_builtOwnCheck {P : List (Decl .impure)} {built : List Name}
    (checked : builtOwnCheck P built = true) :
    ∀ name ∈ modulePaps P, name ∈ built ∧
      ∃ declaration ∈ P, declaration.name = name ∧ ∃ code, declaration.value = .code code := by
  intro name applied
  have ⟨listed, declared⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked name applied)
  obtain ⟨declaration, member, found⟩ := List.any_eq_true.mp declared
  have ⟨same, isCode⟩ := Bool.and_eq_true_iff.mp found
  refine ⟨List.contains_iff_mem.mp listed, declaration, member, eq_of_beq same, ?_⟩
  split at isCode
  · next code value => exact ⟨code, value⟩
  · cases isCode

/-- **A certified module certifies the functions that it partially applies** when all are among its
functions `built` with a C function that `lean_apply_n` may call (`checked`): every declaration of
the module has its claim in every program that contains the C file (`claims`), and the functions
`built` have their C functions there (`builtCode`). -/
theorem Input.certifiesBuilt {input : Input} {members : List Input} {f : RouteFunction}
    (context : f.context = input.resolved.context input.runtime)
    (module : f.P = members.map Input.declaration)
    (nodups : (members.map fun member => member.declaration.name).Nodup) {need : RouteConfig}
    {functions : Name → Option Clight.Function}
    (claims :
      ∀ declaration ∈ f.P, ∀ {code : Code .impure}, declaration.value = .code code →
        ∀ {function : Clight.Function}, functions declaration.name = some function →
          RouteFunction.RefinesIn { f with function, declaration, code } input.whole need)
    (builtCode : BuiltEverywhere input members functions f.built)
    (checked : builtOwnCheck f.P f.built = true) : f.CertifiesBuilt input.whole need := by
  refine ⟨by rw [module, List.map_map]; exact nodups, fun name applied => ?_⟩
  obtain ⟨listed, declaration, declared, rfl, code, isCode⟩ := of_builtOwnCheck checked name applied
  have target := fun program contains codes pointers =>
    builtCode program contains codes pointers declaration (module ▸ declared) listed
  obtain ⟨function, mapped, -⟩ := target input.program (.refl input.contains.nodup) _
    (codePointers_codePointerMap _ _ fun _ => .undefined)
  refine ⟨function, declaration, code, rfl, claims declaration declared isCode mapped, declared,
    isCode, fun program ⟨renamings, fixes, contains⟩ codes pointers => ?_⟩
  obtain ⟨other, found, code⟩ := target (program.renameLocals renamings) contains codes
    (context ▸ pointers.congr (.renameLocals fixes))
  obtain rfl := Option.some.inj (found.symm.trans mapped)
  exact ClosureCode.of_renameLocals fixes code

end Closing

end CertiLean.EndToEnd
