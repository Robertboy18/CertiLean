/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.DropsMembers
public import CertiLean.Contract.Counted.DropsModule
public import CertiLean.Contract.Deep.SetsTail
public import CertiLean.Contract.FieldsModule

/-!
# The members of a module with self tail calls and checked drops, from big arguments

`Closing.Input.countedDropsModuleTailsCallRefinesOver`: `CountedDropsContractModuleCallRefinesOver`
for a module whose bodies are certified with self tail calls (`tails = true`), at the premises of
`Closing.Input.countedDropsModuleCallRefinesOver` and distinct names and parameter names: the
function that the map gives the name of a declaration of the module refines its body from big
arguments at the parameters that it drops or passes to a call of the module. At every entry world
and entry heap the callees of the declarations are a list of `SelfTailCallee`s
(`exists_preimages`), and the claim is `SelfTailCallee.countedDropsMembersCallRefinesAt` at them,
whose calls of the names outside the module are primitive calls (`Source.closedCall_cases`). It
holds for every program and every framed ghost.

`Closing.Input.countedDropsModuleTailsCallRefinesOverNats`: the same over the source primitives
with the calls of the table of the exported `Nat` runtime functions
(`CountedDropsModuleCallRefinesAtPrims Source.Model.prims.withNatCalls`), for a function map with
no name of the table whose calls of the table refine (`NatCallsRefineAt`), by
`SelfTailCallee.countedDropsMembersCallRefinesAtCalls`. It holds for every program and every
framed ghost.

`Closing.Input.deepSetsModuleTailsCallRefinesOver`: the same from arguments at the deep sets of a
module that passes `deepSetsModule` (`DeepSetsContractModuleCallRefinesOver`), by
`SelfTailCallee.deepSetsMembersCallRefinesAt` with the premises of `deepSetsModule_sound`. It holds
for every program, every framed ghost and every `sets`. The first and the third are
`Closing.Input.moduleTailsCallRefinesOn`, which builds the list of callees and the facts that the
members theorems share, at their precondition; the second is
`Closing.Input.moduleTailsCallRefinesOnCalls`, the same over a table of calls
(`ContractModuleCallRefinesOnPrims`).

`Closing.Input.deepSetsModuleTailsCallRefinesOverNats`: the third over the source primitives with
the calls of the table, by `SelfTailCallee.deepSetsMembersCallRefinesAtCalls`, at calls of the
table that refine at every closed call relation (`Closing.Input.NatCallsRefineOver`). It holds for
every program, every framed ghost and every `sets`. The second and the fourth reach the calls of
`Source.Model.prims` by `Closing.Input.callsRefineOn_withNatCalls` and
`Closing.Input.withNatCalls_stuck`.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- Every element of `P` that is the image under `f` of an element with the property `p` makes
`P` the image under `f` of a list of elements with `p`. -/
theorem exists_preimages {α β : Type _} {f : α → β} {p : α → Prop} {P : List β}
    (each : ∀ b ∈ P, ∃ a, f a = b ∧ p a) : ∃ as : List α, as.map f = P ∧ ∀ a ∈ as, p a := by
  induction P with
  | nil => exact ⟨[], rfl, fun _ found => nomatch found⟩
  | cons b P ih =>
    obtain ⟨a, rfl, holds⟩ := each _ List.mem_cons_self
    obtain ⟨as, rfl, all⟩ := ih fun b found => each b (List.mem_cons_of_mem _ found)
    exact ⟨a :: as, rfl, fun a' found =>
      (List.mem_cons.1 found).elim (fun same => same ▸ holds) (all a')⟩

namespace Closing

namespace Input

variable {input : Input}

/-- `ContractModuleCallRefinesOn` at the source primitives `primitives`: every terminating run of the
body `code` of `declaration` over the closed calls of `P` at `primitives`, from a state at which
`pre declaration.name` holds of the arguments, is a run of `function` from the entries of the
arguments at the parameters that are not void (`nonvoidEntries`) under the counts and the tie,
both at the headed ghost `(ghostOf entry entryHeap).headed` of the ghost `ghostOf entry entryHeap`
of the entry world and entry heap. `ContractModuleCallRefinesOn` is its instance at
`Source.Model.prims`, `CountedDropsModuleCallRefinesAtPrims` its instance at the precondition
`countedBigArguments P`. -/
def ContractModuleCallRefinesOnPrims (primitives : CertiLean.Runtime.Primitives)
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (base : MpzGhost → Runtime.Interface)
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    pre declaration.name arguments state →
    bindParams (CertiLean.Runtime.model (primitives.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
      program
      (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
        (ghostOf entry entryHeap).headed) projectionIds function
      (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
      state (Source.Model.leave state bodyState) result

/--
**The members of a module with self tail calls refine over a table of calls from the calls of a
precondition, from a knot at their callees.** At the premises of `moduleTailsCallRefinesOn` with a
table `calls` in place of the calls of the source primitives, whose calls refine from the calls of
`pre` (`primitives`) and which has no call of a name that the map gives a function (`stuck`): if
the knot holds at the closed calls of `P` over `calls` (`knot`), the function that `functions`
gives the name of a declaration of `P` refines its body over the closed calls of `P` at the source
primitives with the calls `calls` (`ContractModuleCallRefinesOnPrims`).

The list is `exists_preimages` at the callees; a call of a name that no declaration of `P` has is
a call of `calls` (`Source.closedCall_cases`), which refines by `primitives`. It holds for every
program, every ghost, every precondition and every table of calls.
-/
theorem moduleTailsCallRefinesOnCalls
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (unique : ∀ d ∈ P, ∀ e ∈ P, d.name = e.name → d = e)
    (primitives :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn pre (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
          input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions calls)
    {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
              [] [] true drops callee.code)
    (parameterNamesNodup :
      ∀ d ∈ P, (d.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (stuck :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        ∀ arguments state finalState result, ¬ calls d.name arguments state finalState result)
    (knot :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
        (fs : List (SelfTailCallee input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed))),
        fs.map (·.callee.declaration) = P →
        (∀ d ∈ P, ∀ g ∈ fs, d.name = g.callee.declaration.name → d = g.callee.declaration) →
        (∀ g ∈ fs, g.callee.baseContext = input.resolved.context input.runtime) →
        (∀ g ∈ fs,
          CalleeBodyReadyWith input.programCertificate input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed) projectionIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions g.callee true
            [] [] true drops g.callee.code) →
        (∀ g ∈ fs, ContractLine.checkCountedWith drops excluded checked g.callee.code = true) →
        (∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body) →
        (∀ g ∈ fs, ∀ arguments state finalState result,
          ¬ calls g.callee.declaration.name arguments state finalState result) →
        (∀ R : Source.CallRel
            (CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))),
          (∀ name arguments state finalState result, R name arguments state finalState result →
            Source.closedCall
              (rt := CertiLean.Runtime.model
                (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
              P calls Source.Model.enter Source.Model.leave name arguments state finalState
              result) →
            ∀ g ∈ fs,
              CallsRefineOn pre (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
                input.program
                (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                  (ghostOf entry entryHeap).headed) projectionIds P functions
                (fun name arguments state finalState result =>
                  R name arguments state finalState result ∧ ∀ d ∈ P, d.name ≠ name)) →
        (∀ g ∈ fs, ∀ h ∈ fs, ∀ function, functions h.callee.declaration.name = some function →
          function = h.callee.lowered.function) →
        ∀ g ∈ fs, ∀ (arguments : List CertiLean.Runtime.Value)
          (state entryState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value)
          (bodyState : CertiLean.Runtime.State),
          ParametersTyped g.callee.declaration.params.toList arguments →
          pre g.callee.declaration.name arguments state →
          bindParams
              (CertiLean.Runtime.model
                (CertiLean.Runtime.Primitives.closeCalls P { Source.Model.prims with call := calls }))
              g.callee.declaration.params.toList arguments (Source.Model.enter state) =
            some entryState →
          Exec
              (CertiLean.Runtime.model
                (CertiLean.Runtime.Primitives.closeCalls P { Source.Model.prims with call := calls }))
              .empty entryState g.callee.code (.returned result bodyState) →
          ClightCallRunAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
            input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed) projectionIds g.callee.lowered.function
            (GeneratedValueType · g.callee.declaration.type)
            (nonvoidEntries g.callee.declaration.params.toList arguments) state
            (Source.Model.leave state bodyState) result)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ContractModuleCallRefinesOnPrims { Source.Model.prims with call := calls } pre base ghostOf
      input.program projectionIds P function declaration code := by
  intro entry entryHeap
  obtain ⟨fs, rfl, each⟩ :=
    exists_preimages
      (f := fun g : SelfTailCallee input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed) => g.callee.declaration)
      (p := fun g =>
        g.callee.baseContext = input.resolved.context input.runtime ∧
          functions g.callee.declaration.name = some g.callee.lowered.function ∧
          CalleeBodyReadyWith input.programCertificate input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed) projectionIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions g.callee true
            [] [] true drops g.callee.code)
      (fun d found => by
        obtain ⟨callee, rfl, baseContext_eq, lookup, ready⟩ := callees entry entryHeap d found
        exact ⟨⟨callee, parameterNamesNodup _ found, notExtern _ found⟩, rfl, baseContext_eq,
          lookup, ready⟩)
  obtain ⟨g, gMember, rfl⟩ := List.mem_map.1 member
  have function_eq : function = g.callee.lowered.function :=
    Option.some.inj (mapped.symm.trans (each g gMember).2.1)
  subst function_eq
  have code_eq : code = g.callee.code := by
    have same := value.symm.trans g.callee.value
    injection same
  subst code_eq
  exact knot entry entryHeap fs rfl
    (fun d found _ hMember named => unique d found _ (List.mem_map_of_mem hMember) named)
    (fun g' found => (each g' found).1) (fun g' found => (each g' found).2.2)
    (fun g' found => lines _ (List.mem_map_of_mem found) _ g'.callee.value)
    (fun d found body value_eq =>
      ContractLine.checkCountedWith_delFree (lines d found body value_eq))
    (fun g' found => stuck _ (List.mem_map_of_mem found) _ (each g' found).2.1)
    (fun R closedR _ _ name arguments state finalState result typed =>
      primitives entry entryHeap name arguments state finalState result
        ⟨typed.1, (Source.closedCall_cases (closedR _ _ _ _ _ typed.2.1)).resolve_right
          fun ⟨d, found, named, _⟩ => typed.2.2 d found named⟩)
    (fun _ _ h hMember _ lookup => Option.some.inj (lookup.symm.trans (each h hMember).2.1))
    g gMember

/--
**The members of a module with self tail calls refine from the calls of a precondition, from a
knot at their callees.** For a module `P` whose declarations have distinct names (`unique`), a
generated callee certified with self tail calls at every entry world and entry heap (`callees` at
`tails = true`), parameters with distinct names (`parameterNamesNodup`), bodies that pass
`ContractLine.checkCountedWith drops excluded checked` (`lines`) and no name of a modeled extern
(`notExtern`), and primitive calls that refine from the calls of `pre` (`primitives`): if at every
list `fs` of `SelfTailCallee`s with `fs.map (·.callee.declaration) = P` the bodies of the members
refine from the calls of `pre` (`knot`) whenever the names of `P` are those of distinct members,
the members have the base context of the input and certified bodies, pass the line check and
delete nothing, no primitive answers their names, the calls of the names outside `P` refine from
the calls of `pre` under every call relation of closed calls of `P`, and the map gives each member
its function, then the function that `functions` gives the name of a declaration of `P` refines its
body from the calls of `pre` (`ContractModuleCallRefinesOn`).

It is `moduleTailsCallRefinesOnCalls` at the calls of the source primitives, which answer no name
of `P` (`notExtern`, `Source.Model.Prim.mem_primNames`). It holds for every program, every ghost
and every precondition.
-/
theorem moduleTailsCallRefinesOn
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (unique : ∀ d ∈ P, ∀ e ∈ P, d.name = e.name → d = e)
    (primitives :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn pre (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
          input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions Source.Model.prims.call)
    {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
              [] [] true drops callee.code)
    (parameterNamesNodup :
      ∀ d ∈ P, (d.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (knot :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
        (fs : List (SelfTailCallee input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed))),
        fs.map (·.callee.declaration) = P →
        (∀ d ∈ P, ∀ g ∈ fs, d.name = g.callee.declaration.name → d = g.callee.declaration) →
        (∀ g ∈ fs, g.callee.baseContext = input.resolved.context input.runtime) →
        (∀ g ∈ fs,
          CalleeBodyReadyWith input.programCertificate input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed) projectionIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions g.callee true
            [] [] true drops g.callee.code) →
        (∀ g ∈ fs, ContractLine.checkCountedWith drops excluded checked g.callee.code = true) →
        (∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body) →
        (∀ g ∈ fs, ∀ arguments state finalState result,
          ¬ (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
            g.callee.declaration.name arguments state finalState result) →
        (∀ R : Source.CallRel
            (CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))),
          (∀ name arguments state finalState result, R name arguments state finalState result →
            Source.closedCall
              (rt := CertiLean.Runtime.model
                (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
              P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call
              Source.Model.enter Source.Model.leave name arguments state finalState result) →
            ∀ g ∈ fs,
              CallsRefineOn pre (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
                input.program
                (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                  (ghostOf entry entryHeap).headed) projectionIds P functions
                (fun name arguments state finalState result =>
                  R name arguments state finalState result ∧ ∀ d ∈ P, d.name ≠ name)) →
        (∀ g ∈ fs, ∀ h ∈ fs, ∀ function, functions h.callee.declaration.name = some function →
          function = h.callee.lowered.function) →
        ∀ g ∈ fs, ∀ (arguments : List CertiLean.Runtime.Value)
          (state entryState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value)
          (bodyState : CertiLean.Runtime.State),
          ParametersTyped g.callee.declaration.params.toList arguments →
          pre g.callee.declaration.name arguments state →
          bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
              g.callee.declaration.params.toList arguments (Source.Model.enter state) =
            some entryState →
          Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty entryState
              g.callee.code (.returned result bodyState) →
          ClightCallRunAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
            input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed) projectionIds g.callee.lowered.function
            (GeneratedValueType · g.callee.declaration.type)
            (nonvoidEntries g.callee.declaration.params.toList arguments) state
            (Source.Model.leave state bodyState) result)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ContractModuleCallRefinesOn pre base ghostOf input.program projectionIds P function declaration
      code :=
  moduleTailsCallRefinesOnCalls (calls := Source.Model.prims.call) unique primitives callees
    parameterNamesNodup lines notExtern
    (fun d found _ _ _ _ _ _ primitive => notExtern d found (Source.Model.Prim.mem_primNames primitive))
    knot member value mapped

/--
**The members of a module with self tail calls and checked drops refine from big arguments at
the dropped parameters.** At the premises of `countedDropsModuleCallRefinesOver` with the bodies
certified with self tail calls (`callees` at `tails = true`), for a module whose declarations have
distinct names (`unique`) and parameters with distinct names (`parameterNamesNodup`): the
function that `functions` gives the name of a declaration of `P` refines its body from arguments
that are big numbers at the parameters that it drops or passes to a call of `P`
(`CountedDropsContractModuleCallRefinesOver`).

At every entry world and entry heap the callees of `P` are the `SelfTailCallee`s of a list `fs`
with `fs.map (·.callee.declaration) = P` (`exists_preimages`), and the claim is
`SelfTailCallee.countedDropsMembersCallRefinesAt` at `fs` and the tie of the headed ghost
(`MpzGhost.Framed.dropsKeeps`, `MpzGhost.Framed.keepsJump`), with the `let`s of
`bigLets_of_results`; a call of a name that no declaration of `P` has is a primitive call
(`Source.closedCall_cases`), which refines by `primitives`. It holds for every program and every
framed ghost.
-/
theorem countedDropsModuleTailsCallRefinesOver {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (unique : ∀ d ∈ P, ∀ e ∈ P, d.name = e.name → d = e)
    (primitives :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn (countedBigArguments P)
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions Source.Model.prims.call)
    {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
              [] [] true drops callee.code)
    (parameterNamesNodup :
      ∀ d ∈ P, (d.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    (bigLets : countedBigLetsModule P names = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedDropsContractModuleCallRefinesOver base ghostOf input.program projectionIds P function
      declaration code :=
  moduleTailsCallRefinesOn unique primitives callees parameterNamesNodup lines notExtern
    (fun entry entryHeap fs same named contexts ready line free notPrimitive refined lookups => by
      subst same
      have headed := (framed entry entryHeap).headed
      exact SelfTailCallee.countedDropsMembersCallRefinesAt fs named
        (certified := input.programCertificate) rfl contexts (headed.dropsKeeps projectionIds entry)
        (ghost := ghostOf entry entryHeap) (fun tied => tied.2) (headed.keepsJump entry)
        (functions := fun _ => functions) (drops := fun _ => drops) ready
        (checked := fun _ => checked) (excluded := fun _ => excluded) line
        Source.Model.prims_keepsBig notPrimitive
        (fun R closedR g' found =>
          bigLets_of_results rfl
            (fun _ _ _ _ _ step bounded _ heap => Source.Model.Prim.bigAt step bounded heap)
            (Source.Model.prims_keepsBig.withPartialApply (GlobalInfo.ofDecls
              (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration))).call
            (Source.Model.prims_keepsBig.withPartialApply _) free bodies
            (countedBigLetsModule_sound bigLets)
            (fun _ _ _ _ _ found _ _ value_eq _ inModule _ argument =>
              mem_countedCallIds found value_eq inModule argument)
            R closedR _ (List.mem_map_of_mem found) _ g'.callee.value)
        refined lookups)
    member value mapped

/-- The calls of the table of the exported `Nat` runtime functions refine at the headed ghost of
every entry world and entry heap (`NatCallsRefineAt`), at every call relation within the closed
calls of `P` over the source primitives with the partial applications of `P` and the calls of the
table. -/
def NatCallsRefineOver (program : CheckedProgram) (base : MpzGhost → Runtime.Interface)
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure)) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    (R : Source.CallRel
      (CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))),
    (∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
        P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).withNatCalls.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) →
    ∀ directContext caller,
      NatCallsRefineAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) program
        (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
          (ghostOf entry entryHeap).headed)
        projectionIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
        directContext caller R

/-- **The calls of the source primitives with the table of the exported `Nat` runtime functions
refine from the calls of a precondition.** If the typed calls of the source primitives refine from
the calls of `pre` (`refines`) at a function map that has no name of the table (`natFunctions`),
the typed calls of `Source.Model.prims.withNatCalls` do: a call of the table has a name that the
map gives no function. It holds for every precondition, every invariant and every module. -/
theorem callsRefineOn_withNatCalls {pre good program runtime projectionIds}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (refines :
      CallsRefineOn pre good program runtime projectionIds P functions Source.Model.prims.call)
    (natFunctions : ∀ op : Source.Model.NatCallOp, functions op.name = none) :
    CallsRefineOn pre good program runtime projectionIds P functions
      Source.Model.prims.withNatCalls.call :=
  fun name arguments state finalState result typedCall function found =>
    typedCall.2.elim
      (fun prim =>
        refines name arguments state finalState result ⟨typedCall.1, prim⟩ function found)
      fun ⟨op, named, _⟩ => by subst named; cases (natFunctions op).symm.trans found

/-- **No declaration with a function is a call of the source primitives with the `Nat` table.** A
declaration of `P` whose name is no primitive name (`notExtern`) and that the function map gives a
function, at a map without names of the table (`natFunctions`), is no call of
`Source.Model.prims.withNatCalls`. It holds for every module. -/
theorem withNatCalls_stuck {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (natFunctions : ∀ op : Source.Model.NatCallOp, functions op.name = none) :
    ∀ d ∈ P, ∀ function, functions d.name = some function →
      ∀ arguments state finalState result,
        ¬ Source.Model.prims.withNatCalls.call d.name arguments state finalState result :=
  fun d found _ lookup _ _ _ _ called =>
    called.elim (fun primitive => notExtern d found (Source.Model.Prim.mem_primNames primitive))
      fun ⟨op, named, _⟩ => by rw [← named] at lookup; cases (natFunctions op).symm.trans lookup

/--
**The members of a module with self tail calls, checked drops and calls of the `Nat` table refine
from big arguments at the dropped parameters.** At the premises of
`countedDropsModuleTailsCallRefinesOver`, for a function map that has no name of the table of the
exported `Nat` runtime functions (`natFunctions`) and whose calls of the table refine at the headed
ghost of every entry world and entry heap, at every call relation within the closed calls of `P`
over the source primitives with the partial applications of `P` and the calls of the table (`nats`,
`NatCallsRefineAt`): the function that `functions` gives the name of a declaration of `P` refines
its body over the closed calls of `P` at the source primitives with the calls of the table
(`CountedDropsModuleCallRefinesAtPrims Source.Model.prims.withNatCalls`).

It is `moduleTailsCallRefinesOnCalls` at the calls of `Source.Model.prims.withNatCalls`, whose knot
at a list of `SelfTailCallee`s is `SelfTailCallee.countedDropsMembersCallRefinesAtCalls` with the
`let`s of `bigLets_of_results` over the calls of the table
(`Source.Model.prims_withNatCalls_bigAt`, `Primitives.KeepsBig.withNatCalls`); a call of the table
has a name that no function of the map has, so a call that the map gives a function is a call of
`Source.Model.prims` (`Source.Model.CallTable.call_of_withTable`), which refines by
`primitives`. It holds for every program and every framed ghost.
-/
theorem countedDropsModuleTailsCallRefinesOverNats {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (unique : ∀ d ∈ P, ∀ e ∈ P, d.name = e.name → d = e)
    (primitives :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn (countedBigArguments P)
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions Source.Model.prims.call)
    {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
              [] [] true drops callee.code)
    (parameterNamesNodup :
      ∀ d ∈ P, (d.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    (bigLets : countedBigLetsModule P names = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (natFunctions : ∀ op : Source.Model.NatCallOp, functions op.name = none)
    (nats :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
        (R : Source.CallRel
          (CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
            P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).withNatCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          NatCallsRefineAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
            input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed)
            projectionIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
            directContext caller R)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedDropsModuleCallRefinesAtPrims Source.Model.prims.withNatCalls base ghostOf
      input.program projectionIds P function declaration code :=
  moduleTailsCallRefinesOnCalls (pre := countedBigArguments P)
    (calls := Source.Model.prims.withNatCalls.call) unique
    (fun entry entryHeap => callsRefineOn_withNatCalls (primitives entry entryHeap) natFunctions)
    callees parameterNamesNodup lines notExtern (withNatCalls_stuck notExtern natFunctions)
    (fun entry entryHeap fs same named contexts ready line free notPrimitive refined lookups => by
      subst same
      have headed := (framed entry entryHeap).headed
      exact SelfTailCallee.countedDropsMembersCallRefinesAtCalls fs named
        (certified := input.programCertificate) rfl contexts (headed.dropsKeeps projectionIds entry)
        (ghost := ghostOf entry entryHeap) (fun tied => tied.2) (headed.keepsJump entry)
        (functions := fun _ => functions) (drops := fun _ => drops) ready
        (checked := fun _ => checked) (excluded := fun _ => excluded) line
        Source.Model.prims_keepsBig (calls := Source.Model.prims.withNatCalls.call)
        (fun _ _ _ _ _ called => called) notPrimitive Source.Model.prims_keepsBig.withNatCalls.call
        (fun R closedR g' found =>
          bigLets_of_results rfl
            (fun _ _ _ _ _ step bounded _ heap =>
              Source.Model.prims_withNatCalls_bigAt step bounded heap)
            (Source.Model.prims_keepsBig.withPartialApply (GlobalInfo.ofDecls
              (fs.map fun h : SelfTailCallee _ _ => h.callee.declaration))).withNatCalls.call
            (Source.Model.prims_keepsBig.withPartialApply _) free bodies
            (countedBigLetsModule_sound bigLets)
            (fun _ _ _ _ _ found _ _ value_eq _ inModule _ argument =>
              mem_countedCallIds found value_eq inModule argument)
            R closedR _ (List.mem_map_of_mem found) _ g'.callee.value)
        refined (fun R closedR _ _ => nats entry entryHeap R closedR _ _)
        (fun _ _ _ _ _ _ _ _ found _ called =>
          Or.inl (Source.Model.CallTable.call_of_withTable (T := Source.Model.NatCallOp.table)
            (fun op same => by subst same; cases (natFunctions op).symm.trans found)
            called))
        lookups)
    member value mapped

/--
**The members of a module with self tail calls and checked drops refine from the arguments at its
deep sets.** At the premises of `deepSetsModuleCallRefinesOver` with the bodies certified with self
tail calls (`callees` at `tails = true`), for a module whose declarations have distinct names
(`unique`) and parameters with distinct names (`parameterNamesNodup`): the function that
`functions` gives the name of a declaration of `P` refines its body from arguments that are
`deepSetsArguments P sets.deep` (`DeepSetsContractModuleCallRefinesOver`).

It is `moduleTailsCallRefinesOn` at the precondition `deepSetsArguments P sets.deep`, whose knot
at a list of `SelfTailCallee`s is `SelfTailCallee.deepSetsMembersCallRefinesAt` at the tie of the
headed ghost (`MpzGhost.Framed.dropsKeeps`, `MpzGhost.Framed.keepsJump`), with the released
locals, the arguments of the calls and the `let`s of `deepSetsModule_sound`,
`deepSetsArguments_of_calls` and `deepSetsModule_deepFieldLets`. It holds for every program, every
framed ghost and every `sets`.
-/
theorem deepSetsModuleTailsCallRefinesOver {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {sets : DeepSets} {functions : Name → Option Clight.Function}
    (unique : ∀ d ∈ P, ∀ e ∈ P, d.name = e.name → d = e)
    (primitives :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn (deepSetsArguments P sets.deep)
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions Source.Model.prims.call)
    {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
              [] [] true drops callee.code)
    (parameterNamesNodup :
      ∀ d ∈ P, (d.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    (fields : deepSetsModule P sets names = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    DeepSetsContractModuleCallRefinesOver base ghostOf input.program projectionIds P sets function
      declaration code :=
  have sound := deepSetsModule_sound fields
  moduleTailsCallRefinesOn unique primitives callees parameterNamesNodup lines notExtern
    (fun entry entryHeap fs same named contexts ready line free notPrimitive refined lookups => by
      subst same
      have headed := (framed entry entryHeap).headed
      exact SelfTailCallee.deepSetsMembersCallRefinesAt fs named
        (certified := input.programCertificate) rfl contexts (headed.dropsKeeps projectionIds entry)
        (ghost := ghostOf entry entryHeap) (fun tied => tied.2) (headed.keepsJump entry)
        (functions := fun _ => functions) (drops := fun _ => drops) ready
        (checked := fun _ => checked) (excluded := fun _ => excluded) line
        Source.Model.prims_keepsBig notPrimitive Source.Model.prims_keepsBigFields
        (deep := sets.deep)
        (fun g' found => sound.1 _ (List.mem_map_of_mem found) _ g'.callee.value)
        (fun g' found _ inLets _ _ value_eq _ _ _ big evaluated =>
          deepSetsArguments_of_calls (sound.2.1 _ (List.mem_map_of_mem found) _ g'.callee.value)
            inLets value_eq big evaluated)
        (fun R closedR g' found =>
          deepSetsModule_deepFieldLets free bodies fields closedR _ (List.mem_map_of_mem found) _
            g'.callee.value)
        refined lookups)
    member value mapped

/--
**The members of a module with self tail calls, checked drops, deep sets and calls of the `Nat`
table refine from the arguments at its deep sets.** At the premises of
`deepSetsModuleTailsCallRefinesOver`, for a function map that has no name of the table of the
exported `Nat` runtime functions (`natFunctions`) and whose calls of the table refine at the headed
ghost of every entry world and entry heap, at every call relation within the closed calls of `P`
over the source primitives with the partial applications of `P` and the calls of the table (`nats`,
`NatCallsRefineOver`): the function that `functions` gives the name of a declaration of `P` refines
its body from arguments that are `deepSetsArguments P sets.deep`, over the closed calls of `P` at
the source primitives with the calls of the table (`ContractModuleCallRefinesOnPrims
Source.Model.prims.withNatCalls`).

It is `moduleTailsCallRefinesOnCalls` at the calls of `Source.Model.prims.withNatCalls`, whose knot
at a list of `SelfTailCallee`s is `SelfTailCallee.deepSetsMembersCallRefinesAtCalls` with the
`let`s of `deepSetsModule_deepFieldLetsWith` over the calls of the table
(`Source.Model.prims_withNatCalls_bigAt`, `Primitives.KeepsBig.withNatCalls`); a call of the table
evaluates a `Nat` literal, which keeps the heap fields (`LiteralEvaluation.fieldsKeptBelow`), and
has a name that no function of the map has, so a call that the map gives a function is a call of
`Source.Model.prims` (`Source.Model.CallTable.call_of_withTable`), which refines by
`primitives` (`callsRefineOn_withNatCalls`, `withNatCalls_stuck`). It holds for every program,
every framed ghost and every `sets`.
-/
theorem deepSetsModuleTailsCallRefinesOverNats {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {sets : DeepSets} {functions : Name → Option Clight.Function}
    (unique : ∀ d ∈ P, ∀ e ∈ P, d.name = e.name → d = e)
    (primitives :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn (deepSetsArguments P sets.deep)
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions Source.Model.prims.call)
    {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
              [] [] true drops callee.code)
    (parameterNamesNodup :
      ∀ d ∈ P, (d.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    (fields : deepSetsModule P sets names = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (natFunctions : ∀ op : Source.Model.NatCallOp, functions op.name = none)
    (nats : NatCallsRefineOver input.program base ghostOf projectionIds P)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ContractModuleCallRefinesOnPrims Source.Model.prims.withNatCalls (deepSetsArguments P sets.deep)
      base ghostOf input.program projectionIds P function declaration code :=
  have sound := deepSetsModule_sound fields
  moduleTailsCallRefinesOnCalls (pre := deepSetsArguments P sets.deep)
    (calls := Source.Model.prims.withNatCalls.call) unique
    (fun entry entryHeap => callsRefineOn_withNatCalls (primitives entry entryHeap) natFunctions)
    callees parameterNamesNodup lines notExtern (withNatCalls_stuck notExtern natFunctions)
    (fun entry entryHeap fs same named contexts ready line free notPrimitive refined lookups => by
      subst same
      have headed := (framed entry entryHeap).headed
      exact SelfTailCallee.deepSetsMembersCallRefinesAtCalls fs named
        (certified := input.programCertificate) rfl contexts (headed.dropsKeeps projectionIds entry)
        (ghost := ghostOf entry entryHeap) (fun tied => tied.2) (headed.keepsJump entry)
        (functions := fun _ => functions) (drops := fun _ => drops) ready
        (checked := fun _ => checked) (excluded := fun _ => excluded) line
        Source.Model.prims_keepsBig (calls := Source.Model.prims.withNatCalls.call)
        (fun _ _ _ _ _ called => called) notPrimitive Source.Model.prims_keepsBigFields
        (fun called =>
          ⟨Source.Model.prims_keepsBig.withNatCalls.call called,
            called.elim Source.Model.prims_keepsBigFields.call
              fun ⟨_, _, _, _, _, evaluation⟩ _ => evaluation.fieldsKeptBelow⟩)
        (deep := sets.deep)
        (fun g' found => sound.1 _ (List.mem_map_of_mem found) _ g'.callee.value)
        (fun g' found _ inLets _ _ value_eq _ _ _ big evaluated =>
          deepSetsArguments_of_calls (sound.2.1 _ (List.mem_map_of_mem found) _ g'.callee.value)
            inLets value_eq big evaluated)
        (fun R closedR g' found =>
          deepSetsModule_deepFieldLetsWith rfl
            (fun _ _ _ _ _ step bounded _ heap =>
              Source.Model.prims_withNatCalls_bigAt step bounded heap)
            Source.Model.prims_keepsBig.withNatCalls.call
            (Source.Model.prims_keepsBig.withPartialApply _) free bodies fields closedR _
            (List.mem_map_of_mem found) _ g'.callee.value)
        refined (fun R closedR _ _ => nats entry entryHeap R closedR _ _)
        (fun _ _ _ _ _ _ _ _ found _ called =>
          Or.inl (Source.Model.CallTable.call_of_withTable (T := Source.Model.NatCallOp.table)
            (fun op same => by subst same; cases (natFunctions op).symm.trans found)
            called))
        lookups)
    member value mapped

end Input

end Closing

end CertiLean.EndToEnd
