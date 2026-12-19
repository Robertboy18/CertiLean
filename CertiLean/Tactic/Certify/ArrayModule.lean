/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Verdict.Steps
import CertiLean.Tactic.Certify.ArraySelfTail
import CertiLean.Tactic.Certify.SelfTail

/-!
# The array module route of `certilean`

The module route (`Module.certify`) certifies the bodies of the members of a module under the
profile of the dispatcher, which has no case for a call of an `Array` extern; the array route
(`Verdict.arrayAttempt`) certifies a body with such calls, but only alone, so a body that calls
another member stays outside both. Lean compiles a definition with erased or unused parameters to a
wrapper that calls `f._redArg` with the others, and the body with the calls goes there: the
wrapper and its `_redArg` are a module of two members, one of which calls the externs.

This route takes such a module. Every member is a body of the line route
(`Closing.Input.LineCalleeReady`) of the contract line with count steps
(`ContractLine.checkCounted [] []`), and one of them calls an operation of the table
(`candidate`). Each member's body is certified under `BodyProfile.array` at every ghost, with one
call target per member, and the claim of `f` is at the module of the members: the claim of the
array route with the calls of the members closed. When every body passes `ContractLine.check [] []`
and the program defines no owned read (`ArrayCall.OwnedDefined`), it is
`EndToEnd.ArrayModuleCallRefines`; otherwise the bodies are certified at `counted = true` and it is
`EndToEnd.CountedArrayModuleCallRefines`, under the counts. When the body of a member projects or
unboxes an object (`headerCandidate`), whose facts `BodyProfile.array` lacks, the module is
evaluated under `Config.lp64InlineClosure` and certified under `BodyProfile.headerArray`, with the
claims `EndToEnd.HeaderArrayModuleCallRefines` and `EndToEnd.HeaderCountedArrayModuleCallRefines`.
When the bodies read closed statics (`moduleReads`, the closed reads of all members together), each
body is certified at those statics, which the kernel checks against the program's table
(`Statics.staticTableCheck`), and the claim is `EndToEnd.ArrayStaticModuleCallRefines`, at every
value of the statics that the caller world places, or `EndToEnd.CountedArrayStaticModuleCallRefines`
under the counts when the bodies are certified at `counted = true`. On the counted route without
statics, a member with a self call in tail position (`SelfTail.tailCalls`), such as the loop of
`Array.map`, has its body certified at `tails = true` on the search's witness with a hole at each
such call (`SelfTail.tailHoles`, `BodyModule.checkAt_sound_selfTails`), and the claim is from
`Closing.countedArraySelfTailMembersCallRunAt`, with one `SelfTailCallee` per such member.

* `Closing.MembersLinked` bundles the facts on the members and their function map that the claims
  share (the `lean.h` links, the bodies, the names), `Closing.MembersLinked.ofModule` gives them at
  no link and `Closing.MembersLinked.names` the premises on names they give.
* `Closing.arrayMembersCallRunAt` and `Closing.countedArrayMembersCallRunAt` are these claims at
  the inputs of the members, at every runtime that includes the contracts of the table and every
  projection naming, from the certified bodies of the members at every ghost and the facts that
  the kernel decides; `Closing.arrayMembersCallRefines` and
  `Closing.countedArrayMembersCallRefines` are them at `arrayRuntime`;
  `Closing.moduleFunctions_unmapped` gives their premises on the names that the function map of
  the module leaves unmapped.
* `Closing.countedArraySelfTailMembersCallRunAt` is `Closing.countedArrayMembersCallRunAt` at a
  module with self tail members, whose bodies are certified with their self tail calls.
* `Closing.arrayStaticMembersCallRefines` is `EndToEnd.ArrayStaticModuleCallRefines` at the inputs
  of members that read statics, or `EndToEnd.CountedArrayStaticModuleCallRefines` with count steps,
  and `Closing.Input.CalleeEntryReady.staticCallee` gives its premise
  on the callees from the certified body of each member.
* `candidate`, `headerCandidate`, `moduleReads`, `memberStatics` and `certify` are the route.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

namespace Closing

/-- The function map `moduleFunctions members` of inputs none of which is named by a modeled
extern (`notExtern`) or by an operation of the `Array` table (`notArray`) maps no such name: the
premises `notExtern` and `notArray` of `arrayModuleCallRefines` and
`countedArrayModuleCallRefines`. -/
theorem moduleFunctions_unmapped {members : List Input}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (notArray : ∀ member ∈ members,
      member.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name) :
    (∀ name ∈ Source.primNames, moduleFunctions members name = none) ∧
      ∀ op : Source.Model.ArrayOp, moduleFunctions members op.name = none :=
  ⟨fun _ modeled => moduleFunctions_eq_none_of_mem_primNames notExtern modeled,
    fun op => moduleFunctions_eq_none fun other otherMem
      (same : other.declaration.name = op.name) =>
        notArray other otherMem (same ▸ List.mem_map_of_mem (Source.Model.ArrayOp.mem_all op))⟩

/-- No declaration of the module of the inputs `members` is named by a modeled extern when no
member is (`notExtern`): the premise `undeclared` of `arrayModuleCallRunAt_linked` and
`countedArrayModuleCallRunAt_linked`. -/
theorem undeclared_of_notExtern {members : List Input}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames) :
    ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := by
  intro d declared
  obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declared
  exact notExtern other otherMem

/-- The facts on the inputs `members` of a module and its function map `functions` that the
members claims of the array module route share: `functions` is `moduleFunctions members` linked with
a list `links` of `lean.h` rows and conversions (`same`, `Header.ExternLink`, `linked`) that names no
operation of the `Array` table (`notLinked`, decided by the kernel), every member's declaration has
the body `member.code` (`values`), and no member is named by a modeled extern (`notExtern`) or by an
operation of the table (`notArray`). `MembersLinked.ofModule` gives them at `links := []`, where
`functions` is `moduleFunctions members`. -/
structure MembersLinked (members : List Input) (functions : Name → Option Clight.Function) where
  /-- The `lean.h` rows and conversions linked after the members. -/
  links : List (Name × Clight.Function)
  same : functions = fun name => (moduleFunctions members name).or (links.lookup name)
  linked : ∀ link ∈ links, Header.ExternLink link.1 link.2
  values : ∀ member ∈ members, member.declaration.value = .code member.code
  notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames
  notArray : ∀ member ∈ members,
    member.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name
  notLinked : (Source.Model.ArrayOp.all.all fun op => (links.lookup op.name).isNone) = true

/-- `MembersLinked` at no link: the function map `moduleFunctions members` of inputs with their
bodies (`values`), none of which is named by a modeled extern (`notExtern`) or by an operation of the
`Array` table (`notArray`). -/
def MembersLinked.ofModule {members : List Input}
    (values : ∀ member ∈ members, member.declaration.value = .code member.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (notArray : ∀ member ∈ members,
      member.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name) :
    MembersLinked members (moduleFunctions members) where
  links := []
  same := by funext name; cases moduleFunctions members name <;> rfl
  linked := fun _ member => nomatch member
  values := values
  notExtern := notExtern
  notArray := notArray
  notLinked := by decide

/-- The premises on the names of the module that `arrayModuleCallRunAt_linked` and
`countedArrayModuleCallRunAt_linked` take, from `MembersLinked members functions`: no declaration of
the module is named by a modeled extern, `moduleFunctions members` maps no such name and no name of
an operation of the `Array` table, and neither do the links. -/
theorem MembersLinked.names {members : List Input} {functions : Name → Option Clight.Function}
    (facts : MembersLinked members functions) :
    (∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames) ∧
      (∀ name ∈ Source.primNames, moduleFunctions members name = none) ∧
      (∀ op : Source.Model.ArrayOp, moduleFunctions members op.name = none) ∧
      ∀ op : Source.Model.ArrayOp, facts.links.lookup op.name = none :=
  ⟨undeclared_of_notExtern facts.notExtern,
    (moduleFunctions_unmapped facts.notExtern facts.notArray).1,
    (moduleFunctions_unmapped facts.notExtern facts.notArray).2,
    Input.notLinked_of_all facts.notLinked⟩

/--
**The members of a module with `Array` calls refine under its closed calls, at every runtime that
includes the contracts of the table.**

`arrayModuleCallRunAt_linked` at the module of the declarations of the inputs `members`, whose
programs and program certificates are those of `input` (as for the inputs of one evaluation), at a
function map `functions` with the facts `MembersLinked members functions` (`facts`: `functions` is
`moduleFunctions members` linked with `lean.h` rows that name no operation of the table, the bodies
`member.code`, no member named by a modeled extern or an operation of the table), at the projection
identifiers `projectionIds` and at a runtime `runtime ghost` for every ghost `ghost` that includes
the contracts of `arrayEntries` at `ghost` (`includes`): let every member's declaration be a
`ReadyCallee` at every ghost at `runtime ghost` and the top-half primitives with the partial
applications at the arities of the module (`callees`), with a body that passes
`ContractLine.check excluded checked` (`lines`, which the kernel's reduction of `List.all` decides),
in a program whose definitions at the C names of the operations are the externals of the table
(`externals`) and that defines no owned read (`notOwned`). Then for every member whose name
`functions` maps to its Clight function (`lookup`), at every ghost, that function refines its body
at the source model with the `Array` calls under the calls of the module
(`ArrayModuleCallRefinesAt`). `arrayMembersCallRefines` is this at `arrayRuntime` and
`dispatcherIds`; at `headerArrayRuntime` and the generated-main projection identifiers it is
`HeaderArrayModuleCallRefines`. The result covers every module of inputs, every list of links and
every such runtime.
-/
theorem arrayMembersCallRunAt {input : Input} {members : List Input}
    {functions : Name → Option Clight.Function} (facts : MembersLinked members functions)
    {runtime : MpzGhost → Runtime.Interface}
    {projectionIds : EmitC.ProjectionHeaderClight.Identifiers}
    (includes :
      ∀ ghost : MpzGhost,
        ContractLayer.IncludesOf Tactic.Certify.ArrayCall.arrayEntries (runtime ghost) ghost)
    (callees :
      ∀ ghost : MpzGhost, ∀ member ∈ members,
        Nonempty
          (ReadyCallee input.programCertificate input.program (runtime ghost)
            projectionIds (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            functions member.declaration))
    {excluded : List Name} {checked : List (Decl .impure)}
    (lines : (members.all fun member => ContractLine.check excluded checked member.code) = true)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined input.program)
    {member : Input} (mem : member ∈ members)
    (lookup : functions member.declaration.name = some member.function) :
    ∀ ghost : MpzGhost,
      ArrayModuleCallRefinesAt input.program (runtime ghost) projectionIds
        (members.map Input.declaration) member.function member.declaration member.code :=
  fun ghost => by
    obtain ⟨undeclared, unmapped, notArray, notLinked⟩ := facts.names
    rw [facts.same] at callees lookup
    obtain ⟨header⟩ := input.headerCertificates.2
    exact arrayModuleCallRunAt_linked (certified := input.programCertificate) rfl header
      facts.linked (List.forall_mem_map.2 (callees ghost))
      (Input.contractModuleLines (List.all_eq_true.mp lines) facts.values) (includes ghost)
      externals.defines notOwned undeclared unmapped notArray notLinked
      (List.mem_map_of_mem mem) (facts.values member mem) lookup

/--
**The members of a module with `Array` calls refine under its closed calls.**

`arrayMembersCallRunAt` at `arrayRuntime` and `dispatcherIds`, at the module of the declarations of
the inputs `members`, whose programs and program certificates are those of `input`, and at a
function map `functions` with the facts `MembersLinked members functions` (`facts`): let every
member's declaration be a `ReadyCallee` at every ghost `ghost`, at the runtime
`arrayRuntime input.program ghost` and the top-half primitives with the partial applications at the
arities of the module (`callees`), with a body that passes `ContractLine.check excluded checked`
(`lines`), in a program whose definitions at the C names of the operations are the externals of the
table (`externals`) and that defines no owned read (`notOwned`). Then for every member whose name
`functions` maps to its Clight function (`lookup`), that function refines its body at the source
model with the `Array` calls under the calls of the module (`ArrayModuleCallRefines`). The result
covers every module of inputs and every list of links.
-/
theorem arrayMembersCallRefines {input : Input} {members : List Input}
    {functions : Name → Option Clight.Function} (facts : MembersLinked members functions)
    (callees :
      ∀ ghost : MpzGhost, ∀ member ∈ members,
        Nonempty
          (ReadyCallee input.programCertificate input.program (arrayRuntime input.program ghost)
            dispatcherIds (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            functions member.declaration))
    {excluded : List Name} {checked : List (Decl .impure)}
    (lines : (members.all fun member => ContractLine.check excluded checked member.code) = true)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined input.program)
    {member : Input} (mem : member ∈ members)
    (lookup : functions member.declaration.name = some member.function) :
    ArrayModuleCallRefines input.program (members.map Input.declaration) member.function
      member.declaration member.code :=
  arrayMembersCallRunAt (runtime := arrayRuntime input.program) facts
    (fun ghost => ContractLayer.includesOf_union Tactic.Certify.ArrayCall.arrayEntries _ ghost)
    callees lines externals notOwned mem lookup

/--
**The members of a module with count steps and `Array` calls refine under its closed calls and
the counts, at every runtime that includes the contracts of the table.**

`countedArrayModuleCallRunAt_linked` at the module of the declarations of the inputs `members`,
whose programs and program certificates are those of `input`, at a function map `functions` with
the facts `MembersLinked members functions` (`facts`), at the projection identifiers
`projectionIds` and at a runtime `runtime ghost` for every ghost `ghost` that includes the contracts
of `arrayEntries` at `ghost` (`includes`): let every member's declaration have at every ghost a
generated callee over `runtime ghost`, emitted in the context of `input`, whose function `functions`
maps the member's name to, with a body certified at `counted = true` over the top-half primitives
with the partial applications at the arities of the module (`CalleeBodyReadyAt … true []`,
`callees`), whose body passes `ContractLine.checkCounted excluded checked` (`lines`, which the
kernel's reduction of `List.all` decides), in a program whose definitions at the C names of the
operations are the externals of the table (`externals`). Then for every member whose name
`functions` maps to its Clight function (`lookup`), at every ghost, that function refines its body
at the source model with the `Array` calls under the calls of the module, the tie and the counts
(`CountedArrayModuleCallRefinesAt`). `countedArrayMembersCallRefines` is this at `arrayRuntime` and
`dispatcherIds`; at `headerArrayRuntime` and the generated-main projection identifiers it is
`HeaderCountedArrayModuleCallRefines`. The program may define an owned read. The result covers every
module of inputs, every list of links and every such runtime.
-/
theorem countedArrayMembersCallRunAt {input : Input} {members : List Input}
    {functions : Name → Option Clight.Function} (facts : MembersLinked members functions)
    {runtime : MpzGhost → Runtime.Interface}
    {projectionIds : EmitC.ProjectionHeaderClight.Identifiers}
    (includes :
      ∀ ghost : MpzGhost,
        ContractLayer.IncludesOf Tactic.Certify.ArrayCall.arrayEntries (runtime ghost) ghost)
    (callees :
      ∀ ghost : MpzGhost, ∀ member ∈ members,
        ∃ callee : GeneratedCallee input.program (runtime ghost),
          callee.declaration = member.declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          functions member.declaration.name = some callee.lowered.function ∧
          CalleeBodyReadyAt input.programCertificate input.program
            (runtime ghost) projectionIds (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            functions callee true [] callee.code)
    {excluded : List Name} {checked : List (Decl .impure)}
    (lines :
      (members.all fun member => ContractLine.checkCounted excluded checked member.code) = true)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    {member : Input} (mem : member ∈ members)
    (lookup : functions member.declaration.name = some member.function) :
    ∀ ghost : MpzGhost,
      CountedArrayModuleCallRefinesAt input.program (runtime ghost) projectionIds
        (members.map Input.declaration) member.function member.declaration member.code :=
  fun ghost => by
    obtain ⟨undeclared, unmapped, notArray, notLinked⟩ := facts.names
    rw [facts.same] at callees lookup
    obtain ⟨header⟩ := input.headerCertificates.2
    exact countedArrayModuleCallRunAt_linked (certified := input.programCertificate) rfl header
      facts.linked (List.forall_mem_map.2 (callees ghost))
      (Input.contractModuleLines (List.all_eq_true.mp lines) facts.values) (includes ghost)
      externals.defines undeclared unmapped notArray notLinked
      (List.mem_map_of_mem mem) (facts.values member mem) lookup

/--
**The members of a module with count steps and `Array` calls refine under its closed calls and
the counts.**

`countedArrayMembersCallRunAt` at `arrayRuntime` and `dispatcherIds`, at the module of the
declarations of the inputs `members`, whose programs and program certificates are those of `input`,
and at a function map `functions` with the facts `MembersLinked members functions` (`facts`): let
every member's declaration have at every ghost `ghost` a generated callee over the runtime
`arrayRuntime input.program ghost`, emitted in the context of `input`, whose function `functions`
maps the member's name to, with a body certified at `counted = true` over the top-half primitives
with the partial applications at the arities of the module (`CalleeBodyReadyAt … true []`,
`callees`, which `Input.CalleeEntryReady.countedCallee` gives), whose body passes
`ContractLine.checkCounted excluded checked` (`lines`), in a program whose definitions at the C
names of the operations are the externals of the table (`externals`). Then for every member whose
name `functions` maps to its Clight function (`lookup`), that function refines its body at the
source model with the `Array` calls under the calls of the module, the tie and the counts
(`CountedArrayModuleCallRefines`). The program may define an owned read. The result covers every
module of inputs and every list of links.
-/
theorem countedArrayMembersCallRefines {input : Input} {members : List Input}
    {functions : Name → Option Clight.Function} (facts : MembersLinked members functions)
    (callees :
      ∀ ghost : MpzGhost, ∀ member ∈ members,
        ∃ callee : GeneratedCallee input.program (arrayRuntime input.program ghost),
          callee.declaration = member.declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          functions member.declaration.name = some callee.lowered.function ∧
          CalleeBodyReadyAt input.programCertificate input.program
            (arrayRuntime input.program ghost) dispatcherIds (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            functions callee true [] callee.code)
    {excluded : List Name} {checked : List (Decl .impure)}
    (lines :
      (members.all fun member => ContractLine.checkCounted excluded checked member.code) = true)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    {member : Input} (mem : member ∈ members)
    (lookup : functions member.declaration.name = some member.function) :
    CountedArrayModuleCallRefines input.program (members.map Input.declaration) member.function
      member.declaration member.code :=
  countedArrayMembersCallRunAt (runtime := arrayRuntime input.program) facts
    (fun ghost => ContractLayer.includesOf_union Tactic.Certify.ArrayCall.arrayEntries _ ghost)
    callees lines externals mem lookup

/--
**The members of a module with count steps, `Array` calls and self tail members refine under its
closed calls and the counts, at every runtime that includes the contracts of the table.**

`countedArraySelfTailModuleCallRunAt_linked` at the module of the declarations of the inputs
`members` with distinct names (`namesNodup`), whose programs and program certificates are those of
`input`, at a function map `functions` with the facts `MembersLinked members functions` (`facts`),
at the projection identifiers `projectionIds` and at a runtime `runtime ghost` for every ghost
`ghost` that includes the contracts of `arrayEntries` at `ghost` (`includes`). At every ghost, the
members split into the self tail callees `tails ghost` (`tailsMember`), each emitted in the context
of `input`, mapped by `functions` to its function and with a body certified with its self tail
calls at `counted = true` (`CalleeBodyReadyWith … true [] [] true false`, `tailsReady`), and the
other members, each with a generated callee as in `countedArrayMembersCallRunAt` (`callees`). Let
every body pass `ContractLine.checkCounted excluded checked` (`lines`), in a program whose
definitions at the C names of the operations are the externals of the table (`externals`). Then
for every member whose name `functions` maps to its Clight function (`lookup`), at every ghost, that
function refines its body at the source model with the `Array` calls under the calls of the module,
the tie and the counts (`CountedArrayModuleCallRefinesAt`). At `tails = fun _ => []` its premises
are those of `countedArrayMembersCallRunAt`. The result covers every module of inputs, every list
of self tail callees, every list of links and every such runtime.
-/
theorem countedArraySelfTailMembersCallRunAt {input : Input} {members : List Input}
    {functions : Name → Option Clight.Function} (facts : MembersLinked members functions)
    {runtime : MpzGhost → Runtime.Interface}
    {projectionIds : EmitC.ProjectionHeaderClight.Identifiers}
    (includes :
      ∀ ghost : MpzGhost,
        ContractLayer.IncludesOf Tactic.Certify.ArrayCall.arrayEntries (runtime ghost) ghost)
    (namesNodup : ((members.map Input.declaration).map (·.name)).Nodup)
    (tails : ∀ ghost : MpzGhost, List (SelfTailCallee input.program (runtime ghost)))
    (tailsMember :
      ∀ ghost : MpzGhost, ∀ g ∈ tails ghost, g.callee.declaration ∈ members.map Input.declaration)
    (tailsReady :
      ∀ ghost : MpzGhost, ∀ g ∈ tails ghost,
        g.callee.baseContext = input.resolved.context input.runtime ∧
        functions g.callee.declaration.name = some g.callee.lowered.function ∧
        CalleeBodyReadyWith input.programCertificate input.program (runtime ghost) projectionIds
          (members.map Input.declaration)
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
          functions g.callee true [] [] true false g.callee.code)
    (callees :
      ∀ ghost : MpzGhost, ∀ member ∈ members,
        (∀ g ∈ tails ghost, member.declaration.name ≠ g.callee.declaration.name) →
        ∃ callee : GeneratedCallee input.program (runtime ghost),
          callee.declaration = member.declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          functions member.declaration.name = some callee.lowered.function ∧
          CalleeBodyReadyAt input.programCertificate input.program
            (runtime ghost) projectionIds (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            functions callee true [] callee.code)
    {excluded : List Name} {checked : List (Decl .impure)}
    (lines :
      (members.all fun member => ContractLine.checkCounted excluded checked member.code) = true)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    {member : Input} (mem : member ∈ members)
    (lookup : functions member.declaration.name = some member.function) :
    ∀ ghost : MpzGhost,
      CountedArrayModuleCallRefinesAt input.program (runtime ghost) projectionIds
        (members.map Input.declaration) member.function member.declaration member.code :=
  fun ghost => by
    obtain ⟨undeclared, unmapped, notArray, notLinked⟩ := facts.names
    rw [facts.same] at tailsReady callees lookup
    obtain ⟨header⟩ := input.headerCertificates.2
    exact countedArraySelfTailModuleCallRunAt_linked (certified := input.programCertificate) rfl
      header facts.linked namesNodup (tails ghost) (tailsMember ghost) (tailsReady ghost)
      (List.forall_mem_map.2 (callees ghost))
      (Input.contractModuleLines (List.all_eq_true.mp lines) facts.values) (includes ghost)
      externals.defines undeclared unmapped notArray notLinked
      (List.mem_map_of_mem mem) (facts.values member mem) lookup

/-- A member certified at a table of statics `pointers` at `counted` gives the premise
`callees` of `arrayStaticMembersCallRefines` at its declaration: the callee
`CalleeEntryReady.calleeWith` of the input, whose body is certified at the table (`bodyReady`) over
a function map that maps the declaration to the function of the input (`lookup`). -/
theorem Input.CalleeEntryReady.staticCallee {input : Input} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {program : CheckedProgram} {runtime : Runtime.Interface}
    (partialApplicationsReady :
      Nonempty
        (EmitC.Simulation.PartialApplicationReadiness.CodeReady (clightModel program runtime)
          input.directContext EmitC.LP64ClightContext.context input.code))
    {projectionIds : EmitC.ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (lookup : functions input.declaration.name = some input.function) {counted : Bool}
    {pointers : List (Name × Clight.Ident)}
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate program runtime projectionIds P primitives
        functions (ready.calleeWith body program runtime partialApplicationsReady) counted pointers
        input.code) :
    ∃ callee : GeneratedCallee program runtime, callee.declaration = input.declaration ∧
      callee.baseContext = input.resolved.context input.runtime ∧
      functions input.declaration.name = some callee.lowered.function ∧
      CalleeBodyReadyAt input.programCertificate program runtime projectionIds P primitives
        functions callee counted pointers callee.code :=
  ⟨ready.calleeWith body program runtime partialApplicationsReady, rfl, rfl, lookup, bodyReady⟩

open Tactic.Certify.ArrayCall (ArrayCountedTie CountedTie StringsDefined) in
/--
**The first member of a module with `Array` calls that reads statics refines under the closed calls
of the module.**

`arrayStaticModuleRunAt` at `arrayRuntime` and `dispatcherIds`, at the module of the declarations
of the inputs `members`, whose programs and program certificates are those of `input` (as for the
inputs of one evaluation), at the function map `moduleFunctions members` and at the direct context
of `input`: let every member's declaration have at every ghost `ghost` a generated callee over the
runtime `arrayRuntime input.program ghost`, emitted in the context of `input`, whose function
`moduleFunctions members` maps the member's name to, with a body certified at `counted` at the
table `pointers` over the top-half primitives with the partial applications at the arities of the
module (`CalleeBodyReadyAt … counted pointers`, `callees`, which
`Input.CalleeEntryReady.staticCallee` gives), let the body `member.code` of each member (`values`)
pass `ContractLine.checkCounted excluded checked` with count steps and `ContractLine.check excluded
checked` without (`lines`), let no member be named by a modeled extern (`notExtern`) or by an
operation of the table (`notArray`), in a program whose definitions at the C names of the
operations are the externals of the table (`externals`) and that without count steps defines no
owned read (`owned`), and let the table pass `staticTableCheck` at every member (`tables`, which the
kernel's reduction of `List.all` decides) and have no name of an operation (`apart`). Then if
`input` is a member (`mem`) whose name `moduleFunctions members` maps to its Clight function
(`lookup`), for every source value `value` of each name of the table, that function refines its
body over the table with those values and the `Array` calls under the calls of the module from
every caller world that places the table at the signatures of the context of `input`: under the
tie of the array route without count steps (`ArrayStaticModuleCallRefines`, by
`RouteTie.arrayCallsRefineAt`), and under the tie and the counts with them
(`CountedArrayStaticModuleCallRefines`: `arrayStaticModuleRunAt` at `ArrayCountedTie`, whose
`WithCounts 0` is `CountedTie True` by `ArrayCountedTie.withCounts_eq`, with the calls of the
operations of `CountedTie.arrayCallsRefineAt`). The context of each callee has the signatures of
that context, `staticTableCheck` at `input` gives that it calls no name of the table as a standard
extern, and at every member that no name of the table is the member's, so `moduleFunctions
members` maps none. The result covers every module of inputs and every table.
-/
theorem arrayStaticMembersCallRefines {input : Input} {members : List Input}
    {pointers : List (Name × Clight.Ident)} {counted : Bool}
    (callees :
      ∀ ghost : MpzGhost, ∀ member ∈ members,
        ∃ callee : GeneratedCallee input.program (arrayRuntime input.program ghost),
          callee.declaration = member.declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          moduleFunctions members member.declaration.name = some callee.lowered.function ∧
          CalleeBodyReadyAt input.programCertificate input.program
            (arrayRuntime input.program ghost) dispatcherIds (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleFunctions members) callee counted pointers callee.code)
    (values : ∀ member ∈ members, member.declaration.value = .code member.code)
    {excluded : List Name} {checked : List (Decl .impure)}
    (lines :
      (members.all fun member =>
        bif counted then ContractLine.checkCounted excluded checked member.code
          else ContractLine.check excluded checked member.code) = true)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (owned : bif counted then True else ¬ Tactic.Certify.ArrayCall.OwnedDefined input.program)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (notArray : ∀ member ∈ members,
      member.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (tables : (members.all fun member => member.staticTableCheck pointers) = true)
    (apart :
      ∀ entry ∈ pointers, entry.1 ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (mem : input ∈ members)
    (lookup : moduleFunctions members input.declaration.name = some input.function)
    (value : Name → SourceValue) :
    bif counted then
      CountedArrayStaticModuleCallRefines input.program input.directContext ⟨pointers, value⟩
        (members.map Input.declaration) input.function input.declaration input.code
    else
      ArrayStaticModuleCallRefines input.program input.directContext ⟨pointers, value⟩
        (members.map Input.declaration) input.function input.declaration input.code := by
  have unmapped := moduleFunctions_unmapped notExtern notArray
  have externs := (Input.of_staticTableCheck (List.all_eq_true.mp tables input mem)).2
  have unmappedStatic : ∀ entry ∈ pointers, moduleFunctions members entry.1 = none :=
    fun entry entryMem => moduleFunctions_eq_none fun other otherMem same =>
      (Input.of_staticTableCheck (List.all_eq_true.mp tables other otherMem)).1 entry entryMem
        same.symm
  cases counted with
  | false =>
    exact fun ghost => arrayStaticModuleCallRunAt (certified := input.programCertificate) rfl rfl
      (fun _ declared => by
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declared
        exact callees ghost other otherMem)
      (Input.contractModuleLines (List.all_eq_true.mp lines) values)
      (ContractLayer.includesOf_union Tactic.Certify.ArrayCall.arrayEntries _ ghost)
      externals.defines owned unmapped.1 unmapped.2 externs unmappedStatic apart value
      (List.mem_map_of_mem mem) (values input mem) lookup
  | true =>
    intro ghost
    have run := arrayStaticModuleRunAt (certified := input.programCertificate) (counted := true)
      (good := ArrayCountedTie (StringsDefined input.program)) rfl rfl
      (fun _ declared => by
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declared
        exact callees ghost other otherMem)
      (Input.contractModuleLines (List.all_eq_true.mp lines) values)
      (ArrayCountedTie.keeps _ _)
      (fun _ => ⟨ArrayCountedTie.keepsIncrementZero _, ArrayCountedTie.keepsReplaceStore _,
        ArrayCountedTie.keepsPreserveTarget _⟩)
      (fun _ _ closed _ _ => by
        rw [cond_true, ArrayCountedTie.withCounts_eq]
        exact CountedTie.arrayCallsRefineAt
          (ContractLayer.includesOf_union Tactic.Certify.ArrayCall.arrayEntries _ ghost)
          externals.defines closed fun _ => trivial)
      unmapped.1 unmapped.2 externs unmappedStatic apart value (List.mem_map_of_mem mem)
      (values input mem) lookup
    rw [cond_true, ArrayCountedTie.withCounts_eq] at run
    exact run

end Closing

end CertiLean.EndToEnd

namespace CertiLean.Tactic.Certify.ArrayModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The bodies of the definitions at the indices `members` of the evaluation that have one. -/
def bodies (evaluation : Evaluation) (members : List Nat) : List (Code .impure) :=
  members.filterMap fun j => evaluation.definitions[j]?.bind fun definition =>
    match definition.declaration.value with
    | .code code => some code
    | _ => none

/-- Whether the array module route may take the module of the definitions at the indices
`members` of the evaluation: a module of several definitions with bodies, each of which passes
`ContractLine.checkCounted [] []`, and one of which calls an operation of the `Array` table
(`Source.Model.ArrayOp.ofName?`). -/
def candidate (evaluation : Evaluation) (members : List Nat) : Bool :=
  let codes := bodies evaluation members
  members.length > 1 && codes.length == members.length &&
    codes.all (ContractLine.checkCounted [] []) &&
    codes.any fun code =>
      (Module.codeCalls code).any fun name => (Source.Model.ArrayOp.ofName? name).isSome

/-- Whether `certilean` evaluates `f` under `Config.lp64InlineClosure` for the array module
route at the inline-closure header, from its evaluation under `Config.lp64` (`lp64Compiled?`): the
module of `f` (`Module.members?`) is a `candidate`, and the body of a member projects or unboxes an
object (`Module.projects`), whose facts `BodyProfile.array` lacks. -/
def headerCandidate (lp64Compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name) :
    Bool :=
  match lp64Compiled? with
  | some (.ok evaluation) =>
    match evaluation.definitions.findIdx? (·.declaration.name == f) with
    | some index =>
      match Module.members? evaluation index (Module.callsItself evaluation index) with
      | some members =>
        candidate evaluation members && (bodies evaluation members).any Module.projects
      | none => false
    | none => false
  | _ => false

/-- The context `context` at the header rows `headers` that the bodies of the module call
(`Calls.lineHeaders`), whose links are the constant `linksName` with the proof `linked` of
`Calls.headerLinks`: the names and call targets of the rows after the members' and the links of
`Closing.moduleLinkedFunctions` (`Calls.externLinked`); at no header row, `context` itself. -/
def withHeaders (context : Module.Context) (headers : List Calls.HeaderNode) (linksName : Name)
    (linked : Expr) : Module.Context :=
  if headers.isEmpty then context else
    { context with
      headerNames := (headers.map fun header => some header.row.function).toArray
      headerTargets := fun program functions namesNodup =>
        headers.map (·.target program functions namesNodup)
      links? := some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linked) }

/-- The ground statics that the bodies `codes` of a module read (`Statics.staticReads`), each once,
closed under the fields of their constructor statics (`Statics.closeReads`) at the declarations
`declarations` of the recording, by the function table of `evaluation`: `Verdict.closedReads` at
the bodies of the members. -/
def moduleReads (evaluation : Evaluation) (declarations : Array (Decl .impure))
    (codes : List (Code .impure)) : Array (Name × String) :=
  Statics.closeReads evaluation.functions declarations <|
    codes.foldl (fun reads code => (Statics.staticReads evaluation.functions code).foldl
      (fun reads read => if reads.any (·.1 == read.1) then reads else reads.push read) reads) #[]

/-- The names of the ground statics that the member bodies of `module` read
(`Statics.staticReads`), which the hole search that leaves a module to this route reads beside
those of the body (`uncheckedHoleRejection?`); none without an evaluation. -/
def memberStatics {ε α : Type} (compiled : Except ε Evaluation)
    (module : Option (α × List (Code .impure))) : Array Name :=
  match compiled, module with
  | .ok evaluation, some (_, bodies) =>
      bodies.foldl (fun names code => (Statics.staticReads evaluation.functions code).foldl
        (fun names read => if names.contains read.1 then names else names.push read.1) names) #[]
  | _, _ => #[]

/--
The array module route for `f` (see the module docstring). With the header rows of the context
(`Module.Context.links?`, `headerTargets`, `headerNames`) the members are certified over the
function map `Closing.moduleLinkedFunctions` with the header targets after the members'; without,
over `Closing.moduleFunctions` (the links `[]`).
It adds the inputs and readiness theorems of the members other than `f` (`Module.addMembers`),
for every member the theorem `bodyReady` of its body over its generated callee at every ghost
(`CalleeBodyReady` at `arrayRuntime`, one kernel evaluation of `BodyModule.validate` under
`BodyProfile.array` on the witness of `Body.search` with node checks, `BodyModule.validate_sound`),
and `f.certified.refines` (`EndToEnd.ArrayModuleCallRefines`, `Closing.arrayMembersCallRefines`).
The route is counted when a body fails `ContractLine.check [] []` (it has count steps) or the
program defines the C function of an owned operation (`ArrayCall.OwnedDefined`, decided by the
kernel's reduction of `ArrayCall.definesOps ArrayCall.ownedOp`): then `bodyReady` is `CalleeBodyReadyAt` at
`counted = true` (`BodyModule.validateAt`, `BodyModule.validateAt_sound`) and the claim is
`EndToEnd.CountedArrayModuleCallRefines` (`Closing.countedArrayMembersCallRefines`). At the
inline-closure header (`header`, `headerCandidate`, for an evaluation under
`Config.lp64InlineClosure`) the inputs of the members are evaluated with that header, the runtime
is `EndToEnd.headerArrayRuntime`, the profile `BodyProfile.headerArray`, which takes the
projections, the projection identifiers those of the generated-main inline header, and the claim
`EndToEnd.HeaderArrayModuleCallRefines` (`Closing.arrayMembersCallRunAt`) or
`EndToEnd.HeaderCountedArrayModuleCallRefines` (`Closing.countedArrayMembersCallRunAt`). It
returns the names of the theorems with the kernel's heartbeats, whether the route is counted, and
the notes of the verdict on the source steps of `Array.replicate`, `Array.pop`, `Array.swap` and
`Thunk.get` (`Verdict.replicateNote`, `Verdict.popNote`, `Verdict.swapNote` and
`Verdict.thunkGetNote` of the proof of `ArrayCallees.Externals`). It throws when a member is not
of the line route or when the search leaves a hole.

Away from the header and from header rows, when the bodies read ground statics (`moduleReads` at the declarations
`declarations` of the recording), the route adds their table `f.certified.statics`, which must pass
the kernel's check `Closing.Input.staticTableCheck` at every member, searches every body with it
(`BodyModule.mk targets statics []`), and `bodyReady` is `CalleeBodyReadyAt` at the table and
`counted`; the claim is `EndToEnd.ArrayStaticModuleCallRefines`, or with count steps
`EndToEnd.CountedArrayStaticModuleCallRefines`, at every source value of the statics, from the
caller worlds that place the table at the signatures of the context of `f`
(`Closing.arrayStaticMembersCallRefines`). The last component of the result says whether the bodies
read statics.

On the counted route without statics, the `bodyReady` of a member with a self call in tail position
(`SelfTail.tailCalls`) is `CalleeBodyReadyWith` at `counted = true` and `tails = true`, from one
kernel evaluation of `BodyModule.checkAt` on the search's witness with a hole at each such call
(`SelfTail.tailHoles`) and one of `BodyProfile.checkSelfTails` at its holes
(`BodyModule.checkAt_sound_selfTails`), and the claim is from
`Closing.countedArraySelfTailMembersCallRunAt`, with the kernel's decision that the names of the
members are distinct.
-/
def certify (hooks : Module.Hooks) (context : Module.Context) (header : Bool := false)
    (declarations : Array (Decl .impure) := #[]) (entryName? : Option Name := none) :
    TermElabM (Array (Name × Nat) × Bool × String × Bool) := do
  let ns := certileanNamespace (← getEnv) context.f
  let inputType := mkConst ``Closing.Input
  let programE := mkConst (ns ++ `program)
  let counted := !(bodies context.evaluation context.members).all (ContractLine.check [] []) ||
    (← Body.kernelTrue (mkApp2 (mkConst ``ArrayCall.definesOps) (mkConst ``ArrayCall.ownedOp)
      programE))
  let statics := if header || context.links?.isSome then #[]
    else moduleReads context.evaluation declarations (bodies context.evaluation context.members)
  let (callees, calleeCosts) ← Module.addMembers hooks context header
  let mut costs : Array (Name × Nat) := calleeCosts
  let members : Array Module.Member :=
    #[{ name := entryName?.getD context.f, input := mkConst (ns ++ `input), ready := mkConst (ns ++ `ready),
        bodyReady := ns ++ `body_ready }] ++ callees
  let first := members[0]!
  -- The members with a self call in tail position (`SelfTail.tailCalls`). On the counted route
  -- without statics their bodies are certified at `tails = true` and the claim is
  -- `Closing.countedArraySelfTailMembersCallRunAt`.
  let tailFlags := context.members.toArray.map (SelfTail.tailCalls context.evaluation)
  let selfTails := counted && statics.isEmpty && tailFlags.any id
  if selfTails && tailFlags.size != members.size then
    throwError "the array module route: {tailFlags.size} definitions for {members.size} members"
  let membersE ← mkListLit inputType (members.toList.map (·.input))
  let declarationsE ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersE]
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
  let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
    (mkConst ``CertiLean.Source.Model.prims) globalsE
  -- At header rows (`Module.Context.links?`) the function map of the members is linked with the
  -- functions of their `lean.h` rows (`Closing.moduleLinkedFunctions`); without, the links are
  -- `[]` and the map is `Closing.moduleFunctions`. `sameE` relates the map to the links.
  let (linksE, linkedE) := context.links?.getD
    (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
  let functionsE := match context.links? with
    | some (links, _) => mkApp2 (mkConst ``Closing.moduleLinkedFunctions) membersE links
    | none => mkApp (mkConst ``Closing.moduleFunctions) membersE
  let linkedSameE := mkApp2 (mkConst ``Closing.moduleLinkedFunctions_eq_or) membersE linksE
  let sameE ← if context.links?.isSome then pure linkedSameE else
      mkEqTrans (← mkEqSymm (mkApp (mkConst ``Closing.moduleLinkedFunctions_nil) membersE))
        linkedSameE
  let trueEq := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  -- `∀ member ∈ members, member.declaration.value = .code member.code`, from the entry facts.
  let valueP ← withLocalDeclD `member inputType fun member => do
    let declaration := mkApp (mkConst ``Closing.Input.declaration) member
    mkLambdaFVars #[member] (← mkEq (← mkAppM ``Decl.value #[declaration])
      (mkApp2 (mkConst ``DeclValue.code) (mkConst ``Purity.impure)
        (mkApp (mkConst ``Closing.Input.code) member)))
  let valuesE ← Module.forallMem inputType valueP (← members.toList.mapM fun member => do
    return (member.input, ← mkAppM ``Closing.Input.CalleeEntryReady.value
      #[← mkAppM ``Closing.Input.LineCalleeReady.toCalleeEntryReady #[member.ready]]))
  -- `notExtern` and `notArray`, decided by the kernel, and `notLinked` by `rfl`.
  let notIn (names : Expr) : MetaM Expr :=
    withLocalDeclD `member inputType fun member => do
      let name ← mkAppM ``Signature.name
        #[← mkAppM ``Decl.toSignature #[mkApp (mkConst ``Closing.Input.declaration) member]]
      mkLambdaFVars #[member] (mkNot (← mkAppM ``Membership.mem #[names, name]))
  let notExternE ← mkDecideProof (← Module.forallMemType inputType
    (← notIn (mkConst ``Source.primNames)) membersE)
  let opNames ← mkAppM ``List.map
    #[mkConst ``Source.Model.ArrayOp.name, mkConst ``Source.Model.ArrayOp.all]
  let notArrayE ← mkDecideProof (← Module.forallMemType inputType (← notIn opNames) membersE)
  let factsE := mkAppN (mkConst ``Closing.MembersLinked.mk)
    #[membersE, functionsE, linksE, sameE, linkedE, valuesE, notExternE, notArrayE, trueEq]
  let claimPrefix := #[first.input, membersE, functionsE, factsE]
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) first.input
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  let memberTargetsOf ← Module.memberTargets members functionsE namesNodupE
  let targetNames := members.map (fun member => some member.name) ++ context.headerNames
  let idsE ← if header then
      mkProjection
        (mkConst ``CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers)
        `projection
    else pure (mkConst ``EndToEnd.dispatcherIds)
  let runtimeName := if header then ``EndToEnd.headerArrayRuntime else ``EndToEnd.arrayRuntime
  let profileText := if header then "BodyProfile.headerArray" else "BodyProfile.array"
  let ghostType := mkConst ``MpzGhost
  let noPointers ← mkListLit (← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]) []
  -- At ground statics: the table `f.certified.statics`, checked by the kernel at every member.
  let staticsE? ← if statics.isEmpty then pure none else do
    let staticsName := ns ++ `statics
    let staticsE ← Statics.staticsExpr statics
    hooks.addDefinition staticsName (← inferType staticsE) staticsE
      s!"The ground statics that the bodies of the module of `{context.f}` read \
        (`Statics.staticReads`): each simple ground declaration or ordinary constant of the unit \
        with the LP64 identifier of the C name of its global."
    let checkFn ← withLocalDeclD `member inputType fun member => do
      mkLambdaFVars #[member]
        (mkApp2 (mkConst ``Closing.Input.staticTableCheck) member (mkConst staticsName))
    let tablesE ← mkExpectedTypeHint trueEq
      (← mkEq (← mkAppM ``List.all #[membersE, checkFn]) (mkConst ``Bool.true))
    unless ← Body.kernelTrue (← mkAppM ``List.all #[membersE, checkFn]) do
      throwError "the statics {staticsName} fail Closing.Input.staticTableCheck at a member"
    pure (some (mkConst staticsName, tablesE))
  for (member, k) in members.toList.zipIdx do
    let tail := selfTails && tailFlags[k]!
    -- The member's program, runtime and certificate: those of `f` up to unfolding.
    let memberProgramE := mkApp (mkConst ``Closing.Input.program) member.input
    let memberCertificateE := mkApp (mkConst ``Closing.Input.programCertificate) member.input
    let targetType := mkApp2 (mkConst ``CallTarget) memberProgramE functionsE
    let targetsE ← mkListLit targetType (memberTargetsOf memberProgramE ++
      context.headerTargets memberProgramE functionsE namesNodupE)
    let moduleE := match staticsE? with
      | some (staticsE, _) => mkApp5 (mkConst ``BodyModule.mk) memberProgramE functionsE targetsE
          staticsE
          (mkApp (mkConst ``List.nil [.zero]) (mkApp (mkConst ``OnceTarget) memberProgramE))
      | none => mkApp3 (mkConst ``BodyModule.ofTargets) memberProgramE functionsE targetsE
    let codeE := mkApp (mkConst ``Closing.Input.code) member.input
    let (type, value, witnessText) ← withLocalDeclD `ghost ghostType fun ghost => do
      let runtimeE := mkApp2 (mkConst runtimeName) memberProgramE ghost
      let calleeE ← Module.generatedCalleeE true member.input member.ready memberProgramE
        runtimeE
      -- At the header the profile is stated at the header of the input's certificate itself.
      let profileE ← if header then
          pure (mkAppN (mkConst ``BodyProfile.headerArray)
            #[member.input, trueEq, globalsE, ghost, namesNodupE])
        else
          Module.profileAtInput member.input
            (mkAppN (mkConst ``BodyProfile.array) #[memberProgramE, globalsE, ghost, namesNodupE])
      let searchContext : Body.SearchContext :=
        { profile := profileE, module := moduleE, P := declarationsE, callee := calleeE,
          targetNames, checkNodes := true, counted }
      let (searched, holes) ← (Body.search searchContext codeE).run #[]
      if tail then
        -- A hole at each self call in tail position (`SelfTail.tailHoles`), certified by one
        -- kernel evaluation of `BodyProfile.checkSelfTails` (`BodyModule.checkAt_sound_selfTails`).
        let some definition := context.evaluation.definitions[context.members[k]!]?
          | throwError "no definition of the member {member.name} in the evaluation"
        let .code code := definition.declaration.value
          | throwError "the member {member.name} has no impure body"
        let witness := SelfTail.tailHoles member.name searched code
        let witnessE ← Body.witnessExpr witness
        let trueProof (check : Expr) : MetaM Expr := do
          mkExpectedTypeHint trueEq (← mkEq check (mkConst ``Bool.true))
        let checked ← mkAppM ``BodyModule.checkAt
          #[profileE, moduleE, declarationsE, calleeE, mkConst ``Bool.true, witnessE, codeE]
        let tailsChecked ← mkAppM ``BodyProfile.checkSelfTails #[profileE, calleeE, witnessE, codeE]
        unless ← Body.kernelTrue tailsChecked do
          throwError "a body under a hole of the witness {Body.witnessFormat witness} of the \
            member {member.name} under {profileText} is not a self call in tail position"
        -- `CalleeBodyReadyAt … true [] code` unfolded, at `tails = true`.
        let readyType ← mkAppM ``CalleeBodyReadyAt
          #[memberCertificateE, memberProgramE, runtimeE, idsE, declarationsE, primitivesE,
            functionsE, calleeE, mkConst ``Bool.true, noPointers, codeE]
        let some unfolded ← unfoldDefinition? readyType
          | throwError "cannot unfold{indentExpr readyType}"
        let unfolded ← whnfR unfolded
        unless unfolded.isAppOfArity ``CalleeBodyReadyWith 21 do
          throwError "unexpected statement{indentExpr unfolded}"
        let type := mkAppN unfolded.getAppFn (unfolded.getAppArgs.set! 18 (mkConst ``Bool.true))
        let goal ← mkFreshExprMVar type
        Body.applyWith goal.mvarId! ``BodyModule.checkAt_sound_selfTails
          #[← trueProof checked, ← trueProof tailsChecked]
        let value ← instantiateMVars goal
        return (← mkForallFVars #[ghost] type, ← mkLambdaFVars #[ghost] value,
          toString (Body.witnessFormat witness))
      let witness := searched
      unless holes.isEmpty do
        throwError "the witness {Body.witnessFormat witness} of the member {member.name} under \
          {profileText} has holes"
      let witnessE ← Body.witnessExpr witness
      let valid ← if counted then
          mkAppM ``BodyModule.validateAt
            #[profileE, moduleE, declarationsE, calleeE, mkConst ``Bool.true, witnessE, codeE]
        else
          mkAppM ``BodyModule.validate #[profileE, moduleE, declarationsE, calleeE, witnessE, codeE]
      let type ← if counted || staticsE?.isSome then
          mkAppM ``CalleeBodyReadyAt
            #[memberCertificateE, memberProgramE, runtimeE, idsE, declarationsE, primitivesE,
              functionsE, calleeE, toExpr counted, (staticsE?.map (·.1)).getD noPointers, codeE]
        else
          mkAppM ``CalleeBodyReady
            #[memberCertificateE, memberProgramE, runtimeE, idsE, declarationsE, primitivesE,
              functionsE, calleeE, codeE]
      let goal ← mkFreshExprMVar type
      Body.applyWith goal.mvarId!
        (if counted then ``BodyModule.validateAt_sound else ``BodyModule.validate_sound)
        #[← mkExpectedTypeHint trueEq (← mkEq valid (mkConst ``Bool.true))]
      let value ← instantiateMVars goal
      return (← mkForallFVars #[ghost] type, ← mkLambdaFVars #[ghost] value,
        toString (Body.witnessFormat witness))
    let filtered ← Module.inputFiltered member.input
    let heartbeats ← hooks.addTheorem member.bodyReady type value
      (if tail then
        s!"The body of `{member.name}`, a member of the module of `{context.f}`, is certified \
          with its self calls in tail position over its generated callee \
          (`CalleeBodyReadyWith` at `counted = true` and `tails = true`), at every ghost `ghost`, \
          for the runtime \
          `EndToEnd.{if header then "headerArrayRuntime" else "arrayRuntime"}` of the program \
          at `ghost`, in the module of the members: one kernel evaluation of \
          `BodyModule.checkAt` at `counted = true` under the profile `{profileText}` on the \
          witness `{witnessText}` and one of `BodyProfile.checkSelfTails` at its holes \
          (`BodyModule.checkAt_sound_selfTails`)." ++
          (if header then "" else Module.profileDoc filtered profileText)
      else
      s!"The body of `{member.name}`, a member of the module of `{context.f}`, is certified \
        over its generated callee ({if counted then "`CalleeBodyReadyAt` at `counted = true`"
          else if staticsE?.isSome then s!"`CalleeBodyReadyAt` at the statics `{ns ++ `statics}`"
          else "`CalleeBodyReady`"}), at every ghost `ghost`, for the runtime \
        `EndToEnd.{if header then "headerArrayRuntime" else "arrayRuntime"}` of the program \
        at `ghost`, in the module of the members with the function map \
        `{if context.links?.isSome then "Closing.moduleLinkedFunctions"
          else "Closing.moduleFunctions"}`: one kernel evaluation of \
        {if counted then "`BodyModule.validateAt` at `counted = true`"
          else "`BodyModule.validate`"} under the profile `{profileText}` on the witness \
        `{witnessText}` ({if counted then "`BodyModule.validateAt_sound`"
          else "`BodyModule.validate_sound`"})." ++
        (if header then "" else Module.profileDoc filtered profileText))
    costs := costs.push (member.bodyReady, heartbeats)
  -- `fun ghost => ∀ member ∈ members, Nonempty (ReadyCallee ... member.declaration)` over the
  -- program of `f`, or on the counted route the premise `callees` of
  -- `Closing.countedArrayMembersCallRefines`, from `CalleeEntryReady.countedCallee` of each member.
  let firstProgramE := mkApp (mkConst ``Closing.Input.program) first.input
  -- At the header: the runtime of the claim at every ghost and the premise `includes`.
  let runtimeFamilyE := mkApp (mkConst ``EndToEnd.headerArrayRuntime) firstProgramE
  let includesE ← withLocalDeclD `ghost ghostType fun ghost => do
    let baseE := mkApp3 (mkConst ``DataRuntime) (mkConst ``dispatcherBase) firstProgramE idsE
    mkLambdaFVars #[ghost] (mkApp3 (mkConst ``ContractLayer.includesOf_union)
      (mkConst ``ArrayCall.arrayEntries) baseE ghost)
  let calleesE ← if let some (staticsE, _) := staticsE? then
      -- The premise `callees` of `Closing.arrayStaticMembersCallRefines`, from
      -- `CalleeEntryReady.staticCallee` of each member.
      withLocalDeclD `ghost ghostType fun ghost => do
        let claimType ← Meta.inferType (mkAppN (mkConst ``Closing.arrayStaticMembersCallRefines)
          #[first.input, membersE, staticsE, toExpr counted])
        let .forallE _ calleesType _ _ := claimType
          | throwError "unexpected statement {claimType}"
        let .forallE memberName memberType (.forallE _ _ calleeType _) _ ←
            Meta.instantiateForall calleesType #[ghost]
          | throwError "unexpected premise {calleesType}"
        if calleeType.hasLooseBVar 0 then
          throwError "unexpected premise {calleesType}"
        let p := Expr.lam memberName memberType (calleeType.lowerLooseBVars 1 1) .default
        let elements ← members.toList.mapM fun member => do
          let memberProgramE := mkApp (mkConst ``Closing.Input.program) member.input
          return (member.input, ← mkAppOptM ``Closing.Input.CalleeEntryReady.staticCallee
            #[none,
              some (mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady)
                member.input member.ready),
              some (mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) member.input
                member.ready),
              some memberProgramE,
              some (mkApp2 (mkConst runtimeName) memberProgramE ghost), none,
              some idsE, some declarationsE, some primitivesE, some functionsE,
              some (Module.lookupOf member), some (toExpr counted), some staticsE,
              some (mkApp (mkConst member.bodyReady) ghost)])
        mkLambdaFVars #[ghost] (← Module.forallMem inputType p elements)
    else if selfTails then
      -- Unused: the claim with self tail members builds its premises below (`selfTailProof?`).
      pure (mkConst ``True.intro)
    else if counted then
      withLocalDeclD `ghost ghostType fun ghost => do
        let claimType ← if header then
            Meta.instantiateForall
              (← Meta.inferType (mkAppN (mkConst ``Closing.countedArrayMembersCallRunAt)
                (claimPrefix ++ #[runtimeFamilyE, idsE]))) #[includesE]
          else
            Meta.inferType
              (mkAppN (mkConst ``Closing.countedArrayMembersCallRefines) claimPrefix)
        let .forallE _ calleesType _ _ := claimType
          | throwError "unexpected statement {claimType}"
        let .forallE memberName memberType (.forallE _ _ calleeType _) _ ←
            Meta.instantiateForall calleesType #[ghost]
          | throwError "unexpected premise {calleesType}"
        if calleeType.hasLooseBVar 0 then
          throwError "unexpected premise {calleesType}"
        let p := Expr.lam memberName memberType (calleeType.lowerLooseBVars 1 1) .default
        let elements ← members.toList.mapM fun member => do
          let memberProgramE := mkApp (mkConst ``Closing.Input.program) member.input
          return (member.input, ← mkAppOptM ``Closing.Input.CalleeEntryReady.countedCallee
            #[none,
              some (mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady)
                member.input member.ready),
              some (mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) member.input
                member.ready),
              some memberProgramE,
              some (mkApp2 (mkConst runtimeName) memberProgramE ghost), none,
              some idsE, some declarationsE, some primitivesE, some functionsE,
              some (Module.lookupOf member), none,
              some (mkApp (mkConst member.bodyReady) ghost)])
        mkLambdaFVars #[ghost] (← Module.forallMem inputType p elements)
    else
      withLocalDeclD `ghost ghostType fun ghost => do
        let readyCalleeType (declaration : Expr) : MetaM Expr :=
          mkAppM ``ReadyCallee
            #[certificateE, firstProgramE,
              mkApp2 (mkConst runtimeName) firstProgramE ghost, idsE, declarationsE,
              primitivesE, functionsE, declaration]
        let p ← withLocalDeclD `member inputType fun member => do
          mkLambdaFVars #[member] (mkApp (mkConst ``Nonempty [1])
            (← readyCalleeType (mkApp (mkConst ``Closing.Input.declaration) member)))
        let elements ← members.toList.mapM fun member => do
          let memberProgramE := mkApp (mkConst ``Closing.Input.program) member.input
          let readyCallee := mkAppN (mkConst ``Closing.Input.LineCalleeReady.readyCallee)
            #[member.input, member.ready, memberProgramE,
              mkApp2 (mkConst runtimeName) memberProgramE ghost, idsE, declarationsE,
              primitivesE, functionsE, Module.lookupOf member,
              mkApp (mkConst member.bodyReady) ghost]
          let type ← readyCalleeType (mkApp (mkConst ``Closing.Input.declaration) member.input)
          return (member.input, mkApp2 (mkConst ``Nonempty.intro [1]) type readyCallee)
        mkLambdaFVars #[ghost] (← Module.forallMem inputType p elements)
  -- `lines`, decided by the kernel.
  let excludedE := mkApp (mkConst ``List.nil [0]) (mkConst ``Name)
  let checkedE := mkApp (mkConst ``List.nil [0])
    (mkApp (mkConst ``Decl) (mkConst ``Purity.impure))
  let lineFn ← withLocalDeclD `member inputType fun member => do
    mkLambdaFVars #[member] (← mkAppM
      (if counted then ``ContractLine.checkCounted else ``ContractLine.check)
      #[excludedE, checkedE, mkApp (mkConst ``Closing.Input.code) member])
  let linesE ← mkExpectedTypeHint trueEq
    (← mkEq (← mkAppM ``List.all #[membersE, lineFn]) (mkConst ``Bool.true))
  let externalsE ← Verdict.arrayExternals programE namesNodupE
  let notOwnedE := mkApp2 (mkConst ``ArrayCall.not_ownedDefined) programE
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false))
  let tail ← mkListLit inputType (members.toList.tail.map (·.input))
  let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) inputType first.input tail
  -- With self tail members: `Closing.countedArraySelfTailMembersCallRunAt` at the runtime family
  -- of the route, with one `SelfTailCallee` per member with a self call in tail position.
  let selfTailProof? : Option Expr ← if !selfTails then pure none else do
    let familyE := mkApp (mkConst runtimeName) firstProgramE
    let includesAllE ← if header then pure includesE else
      withLocalDeclD `ghost ghostType fun ghost => do
        mkLambdaFVars #[ghost] (mkApp3 (mkConst ``ContractLayer.includesOf_union)
          (mkConst ``ArrayCall.arrayEntries) (mkApp (mkConst ``EndToEnd.dispatcher) firstProgramE)
          ghost)
    let claim := mkAppN (mkConst ``Closing.countedArraySelfTailMembersCallRunAt)
      (claimPrefix ++ #[familyE, idsE, includesAllE])
    let claimType ← inferType claim
    let .forallE _ declarationNamesType _ _ := claimType
      | throwError "unexpected statement{indentExpr claimType}"
    let declarationNamesE ← mkDecideProof declarationNamesType
    let memberInputs := members.toList.map (·.input)
    let tailIndices := (List.range members.size).filter (tailFlags[·]!)
    let tailTypeAt (ghost : Expr) : Expr :=
      mkApp2 (mkConst ``SelfTailCallee) firstProgramE (mkApp familyE ghost)
    let tailsAt (ghost : Expr) : MetaM (List Expr) :=
      tailIndices.mapM fun t => Module.selfTailCalleeE members[t]! firstProgramE (mkApp familyE ghost)
    let tailsE ← withLocalDeclD `ghost ghostType fun ghost => do
      mkLambdaFVars #[ghost] (← mkListLit (tailTypeAt ghost) (← tailsAt ghost))
    let reflAt (type : Expr) : MetaM Expr := do
      let some (_, lhs, _) := type.eq? | throwError "unexpected premise{indentExpr type}"
      mkExpectedTypeHint (← mkEqRefl lhs) type
    -- A proof of a premise `∀ ghost, ∀ tail ∈ tails ghost, p tail` from a proof of each `p tail`.
    let overTails (premise : Expr) (proofOf : Expr → Nat → Expr → MetaM Expr) : MetaM Expr :=
      withLocalDeclD `ghost ghostType fun ghost => do
        let p ← Module.memPredicate (← Meta.instantiateForall premise #[ghost])
        let elements ← ((← tailsAt ghost).zip tailIndices).mapM fun (tailE, t) => do
          return (tailE, ← proofOf ghost t (mkApp p tailE).headBeta)
        mkLambdaFVars #[ghost] (← Module.forallMem (tailTypeAt ghost) p elements)
    let afterTails ← Meta.instantiateForall claimType #[declarationNamesE, tailsE]
    let .forallE _ tailsMemberType _ _ := afterTails
      | throwError "unexpected statement{indentExpr afterTails}"
    let declarationType := mkApp (mkConst ``Decl) (mkConst ``Purity.impure)
    let tailsMemberE ← overTails tailsMemberType fun _ t type => do
      mkExpectedTypeHint (mkAppN (mkConst ``List.mem_map_of_mem [0, 0])
        #[inputType, declarationType, membersE, memberInputs[t]!,
          mkConst ``Closing.Input.declaration, ← Module.memAt inputType memberInputs t]) type
    let afterMember ← Meta.instantiateForall afterTails #[tailsMemberE]
    let .forallE _ tailsReadyType _ _ := afterMember
      | throwError "unexpected statement{indentExpr afterMember}"
    let tailsReadyE ← overTails tailsReadyType fun ghost t type => do
      let some (baseEq, rest) := type.app2? ``And | throwError "unexpected premise{indentExpr type}"
      let some (lookupEq, ready) := rest.app2? ``And
        | throwError "unexpected premise{indentExpr rest}"
      return mkApp4 (mkConst ``And.intro) baseEq rest (← reflAt baseEq)
        (mkApp4 (mkConst ``And.intro) lookupEq ready (← reflAt lookupEq)
          (mkApp (mkConst members[t]!.bodyReady) ghost))
    let afterReady ← Meta.instantiateForall afterMember #[tailsReadyE]
    let .forallE _ calleesType _ _ := afterReady
      | throwError "unexpected statement{indentExpr afterReady}"
    -- `fun member => (∀ tail ∈ tails ghost, member.declaration.name ≠ tail's name) → ∃ callee, …`:
    -- the counted callee of a member without a self call in tail position, vacuous at the others.
    let calleesE ← withLocalDeclD `ghost ghostType fun ghost => do
      let p ← Module.memPredicate (← Meta.instantiateForall calleesType #[ghost])
      let tails ← tailsAt ghost
      let elements ← members.toList.zipIdx.mapM fun (member, k) => do
        let .forallE _ distinct conclusion _ := (mkApp p member.input).headBeta
          | throwError "unexpected premise of the member {member.name}"
        match tailIndices.idxOf? k with
        | some t => do
          return (member.input, ← Module.tailAbsurd distinct conclusion (tailTypeAt ghost) tails t)
        | none => do
          let memberProgramE := mkApp (mkConst ``Closing.Input.program) member.input
          let callee ← mkAppOptM ``Closing.Input.CalleeEntryReady.countedCallee
            #[none,
              some (mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady)
                member.input member.ready),
              some (mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) member.input
                member.ready),
              some memberProgramE,
              some (mkApp2 (mkConst runtimeName) memberProgramE ghost), none,
              some idsE, some declarationsE, some primitivesE, some functionsE,
              some (Module.lookupOf member), none,
              some (mkApp (mkConst member.bodyReady) ghost)]
          return (member.input, mkLambda `distinct .default distinct callee)
      mkLambdaFVars #[ghost] (← Module.forallMem inputType p elements)
    pure (some (mkAppN claim
      #[declarationNamesE, tailsE, tailsMemberE, tailsReadyE, calleesE, excludedE, checkedE,
        linesE, namesNodupE, externalsE, first.input, mem, Module.lookupOf first]))
  let codeE := mkConst (ns ++ `code)
  let refinesName := ns ++ `refines
  let claimName := if staticsE?.isSome then
      if counted then ``CountedArrayStaticModuleCallRefines else ``ArrayStaticModuleCallRefines
    else
    match counted, header with
    | false, false => ``ArrayModuleCallRefines
    | false, true => ``HeaderArrayModuleCallRefines
    | true, false => ``CountedArrayModuleCallRefines
    | true, true => ``HeaderCountedArrayModuleCallRefines
  let proofE := if let some selfTailProof := selfTailProof? then selfTailProof
    else if header then
      if counted then
        mkAppN (mkConst ``Closing.countedArrayMembersCallRunAt) (claimPrefix ++
          #[runtimeFamilyE, idsE, includesE, calleesE, excludedE, checkedE, linesE,
            namesNodupE, externalsE, first.input, mem, Module.lookupOf first])
      else
        mkAppN (mkConst ``Closing.arrayMembersCallRunAt) (claimPrefix ++
          #[runtimeFamilyE, idsE, includesE, calleesE, excludedE, checkedE, linesE,
            namesNodupE, externalsE, notOwnedE, first.input, mem, Module.lookupOf first])
    else if counted then
      mkAppN (mkConst ``Closing.countedArrayMembersCallRefines) (claimPrefix ++
        #[calleesE, excludedE, checkedE, linesE, namesNodupE, externalsE, first.input, mem,
          Module.lookupOf first])
    else
      mkAppN (mkConst ``Closing.arrayMembersCallRefines) (claimPrefix ++
        #[calleesE, excludedE, checkedE, linesE, namesNodupE, externalsE, notOwnedE,
          first.input, mem, Module.lookupOf first])
  let (type, proof) ← if let some (staticsE, tablesE) := staticsE? then
      -- At every source value of the statics, from the caller worlds that place the table at the
      -- signatures of the context of `f`.
      let entryType ← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]
      let apartType ← withLocalDeclD `entry entryType fun entry => do
        mkForallFVars #[entry] (← mkArrow (← mkAppM ``Membership.mem #[staticsE, entry])
          (mkNot (← mkAppM ``Membership.mem #[opNames, ← mkAppM ``Prod.fst #[entry]])))
      let apartE ← mkDecideProof apartType
      withLocalDeclD `value (← mkArrow (mkConst ``Name) (mkConst ``SourceValue)) fun value => do
        let type := mkAppN (mkConst claimName)
          #[programE, mkApp (mkConst ``Closing.Input.directContext) first.input,
            mkApp2 (mkConst ``StaticValues.mk) staticsE value, declarationsE,
            mkConst (ns ++ `function), mkConst (ns ++ `declaration), codeE]
        -- `owned`: no owned read without count steps, `True` with them.
        let ownedE := if counted then mkConst ``True.intro else notOwnedE
        let proof := mkAppN (mkConst ``Closing.arrayStaticMembersCallRefines)
          #[first.input, membersE, staticsE, toExpr counted, calleesE, valuesE, excludedE,
            checkedE, linesE, namesNodupE, externalsE, ownedE, notExternE, notArrayE, tablesE,
            apartE, mem, Module.lookupOf first, value]
        return (← mkForallFVars #[value] type, ← mkLambdaFVars #[value] proof)
    else pure (mkAppN (mkConst claimName)
      #[programE, declarationsE, mkConst (ns ++ `function), mkConst (ns ++ `declaration), codeE],
      proofE)
  let heartbeats ← hooks.addTheorem refinesName type proof
    s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the \
      impure LCNF body `{ns ++ `code}` of the declaration of `{context.f}` at the source model \
      with the `Array` calls under the calls of the module of `{context.f}` closed and the array \
      tie{if counted then " and the counts" else ""} \
      (`{claimName.replacePrefix `CertiLean .anonymous}`): at every ghost, in the model of \
      the top-half primitives with the calls of the `Array` table whose calls of a member run its \
      body, every terminating run of the body entered with arguments of the parameter types is a \
      {if counted && staticsE?.isSome then
        s!"`ClightCallRunAtWarm (CountedTie True (StringsDefined _))`, at every source value of \
          the statics `{ns ++ `statics}`, from every caller world with the count of every heap \
          object in its block (`CountsReady 0`) that places them at the signatures of the context \
          of the declaration (`StaticValues.PlacedAt`),"
        else if counted then
          "`ClightCallRunAt (GatedCountedTie True (StringsDefined _) (ThunksDefined _))`, from \
          every caller world with the count of every heap object in its block (`CountsReady 0`),"
        else if staticsE?.isSome then s!"`ClightCallRunAtWarm (RouteTie (StringsDefined _))`, \
          at every source value of the statics `{ns ++ `statics}`, from every caller world that \
          places them at the signatures of the context of the declaration \
          (`StaticValues.PlacedAt`),"
        else "`ClightCallRunAt (GatedRouteTie (StringsDefined _) (ThunksDefined _))`"} of the \
      function in \
      `clightModel {ns ++ `program} \
      (EndToEnd.{if header then "headerArrayRuntime" else "arrayRuntime"} {ns ++ `program} ghost)` \
      whose result \
      has the generated type of the declaration's result type. The definitions of the program \
      at the C names of the operations are the externals of the table \
      (`ArrayCallees.Externals`, by kernel reduction). The source steps of the operations \
      restrict the runs the claim covers (`Source.Model.ArrayOp.Step`): `Array.push` steps only \
      in place, on an array object with the single-threaded count one and `size < capacity`; \
      `Array.replicate` steps on a boxed scalar size and a boxed scalar element, or on a heap \
      element at 1 to 65,537 copies, which it increments once less than the size; a call with no \
      copies of a heap element, which releases it in C, has no source step."
  costs := costs.push (refinesName, heartbeats)
  return (costs, counted, (← Verdict.replicateNote externalsE) ++
    (← Verdict.popNote externalsE) ++ (← Verdict.swapNote externalsE) ++
    (← Verdict.thunkGetNote externalsE), staticsE?.isSome)

end CertiLean.Tactic.Certify.ArrayModule
