/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Verdict.Steps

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

* `Closing.arrayMembersCallRunAt` and `Closing.countedArrayMembersCallRunAt` are these claims at
  the inputs of the members, at every runtime that includes the contracts of the table and every
  projection naming, from the certified bodies of the members at every ghost and the facts that
  the kernel decides; `Closing.arrayMembersCallRefines` and
  `Closing.countedArrayMembersCallRefines` are them at `arrayRuntime`;
  `Closing.moduleFunctions_unmapped` gives their premises on the names that the function map of
  the module leaves unmapped.
* `candidate`, `headerCandidate` and `certify` are the route.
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

/--
**The members of a module with `Array` calls refine under its closed calls, at every runtime that
includes the contracts of the table.**

`arrayModuleCallRunAt` at the module of the declarations of the inputs `members`, whose programs and
program certificates are those of `input` (as for the inputs of one evaluation), at the function map
`moduleFunctions members`, at the projection identifiers `projectionIds` and at a runtime
`runtime ghost` for every ghost `ghost` that includes the contracts of `arrayEntries` at `ghost`
(`includes`): let every member's declaration be a `ReadyCallee` at every ghost at `runtime ghost`
and the top-half primitives with the partial applications at the arities of the module (`callees`),
with the body `member.code` (`values`) that passes `ContractLine.check excluded checked` (`lines`,
which the kernel's reduction of `List.all` decides), and let no member be named by a modeled extern
(`notExtern`) or by an operation of the table (`notArray`), in a program whose definitions at the C
names of the operations are the externals of the table (`externals`) and that defines no owned read
(`notOwned`). Then for every member whose name `moduleFunctions members` maps to its Clight function
(`lookup`), at every ghost, that function refines its body at the source model with the `Array`
calls under the calls of the module (`ArrayModuleCallRefinesAt`). `arrayMembersCallRefines` is this
at `arrayRuntime` and `dispatcherIds`; at `headerArrayRuntime` and the generated-main projection
identifiers it is `HeaderArrayModuleCallRefines`. The result covers every module of inputs and every
such runtime.
-/
theorem arrayMembersCallRunAt {input : Input} {members : List Input}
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
            (moduleFunctions members) member.declaration))
    (values : ∀ member ∈ members, member.declaration.value = .code member.code)
    {excluded : List Name} {checked : List (Decl .impure)}
    (lines : (members.all fun member => ContractLine.check excluded checked member.code) = true)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined input.program)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (notArray : ∀ member ∈ members,
      member.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {member : Input} (mem : member ∈ members)
    (lookup : moduleFunctions members member.declaration.name = some member.function) :
    ∀ ghost : MpzGhost,
      ArrayModuleCallRefinesAt input.program (runtime ghost) projectionIds
        (members.map Input.declaration) member.function member.declaration member.code :=
  fun ghost =>
    arrayModuleCallRunAt (certified := input.programCertificate) rfl
      (fun _ declared => by
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declared
        exact callees ghost other otherMem)
      (Input.contractModuleLines (List.all_eq_true.mp lines) values) (includes ghost)
      externals.defines notOwned (moduleFunctions_unmapped notExtern notArray).1
      (moduleFunctions_unmapped notExtern notArray).2 (List.mem_map_of_mem mem) (values member mem)
      lookup

/--
**The members of a module with `Array` calls refine under its closed calls.**

`arrayMembersCallRunAt` at `arrayRuntime` and `dispatcherIds`, at the module of the declarations of
the inputs `members`, whose programs and program certificates are those of `input` (as for the
inputs of one evaluation), and at the function map `moduleFunctions members`: let every member's
declaration be a `ReadyCallee` at every ghost `ghost`, at the runtime
`arrayRuntime input.program ghost` and the top-half primitives with the partial applications at the
arities of the module (`callees`), with the body `member.code` (`values`) that passes
`ContractLine.check excluded checked` (`lines`, which the kernel's reduction of `List.all` decides),
and let no member be named by a modeled extern (`notExtern`) or by an operation of the table
(`notArray`), in a program whose definitions at the C names of the operations are the externals of
the table (`externals`) and that defines no owned read (`notOwned`). Then for every member whose
name `moduleFunctions members` maps to its Clight function (`lookup`), that function refines its
body at the source model with the `Array` calls under the calls of the module
(`ArrayModuleCallRefines`). The result covers every module of inputs.
-/
theorem arrayMembersCallRefines {input : Input} {members : List Input}
    (callees :
      ∀ ghost : MpzGhost, ∀ member ∈ members,
        Nonempty
          (ReadyCallee input.programCertificate input.program (arrayRuntime input.program ghost)
            dispatcherIds (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleFunctions members) member.declaration))
    (values : ∀ member ∈ members, member.declaration.value = .code member.code)
    {excluded : List Name} {checked : List (Decl .impure)}
    (lines : (members.all fun member => ContractLine.check excluded checked member.code) = true)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined input.program)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (notArray : ∀ member ∈ members,
      member.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {member : Input} (mem : member ∈ members)
    (lookup : moduleFunctions members member.declaration.name = some member.function) :
    ArrayModuleCallRefines input.program (members.map Input.declaration) member.function
      member.declaration member.code :=
  arrayMembersCallRunAt (runtime := arrayRuntime input.program)
    (fun ghost => ContractLayer.includesOf_union Tactic.Certify.ArrayCall.arrayEntries _ ghost)
    callees values lines externals notOwned notExtern notArray mem lookup

/--
**The members of a module with count steps and `Array` calls refine under its closed calls and
the counts, at every runtime that includes the contracts of the table.**

`countedArrayModuleCallRunAt` at the module of the declarations of the inputs `members`, whose
programs and program certificates are those of `input` (as for the inputs of one evaluation), at the
function map `moduleFunctions members`, at the projection identifiers `projectionIds` and at a
runtime `runtime ghost` for every ghost `ghost` that includes the contracts of `arrayEntries` at
`ghost` (`includes`): let every member's declaration have at every ghost a generated callee over
`runtime ghost`, emitted in the context of `input`, whose function `moduleFunctions members` maps
the member's name to, with a body certified at `counted = true` over the top-half primitives with
the partial applications at the arities of the module (`CalleeBodyReadyAt … true []`, `callees`),
let the body `member.code` of each member (`values`) pass
`ContractLine.checkCounted excluded checked` (`lines`, which the kernel's reduction of `List.all`
decides), and let no member be named by a modeled extern (`notExtern`) or by an operation of the
table (`notArray`), in a program whose definitions at the C names of the operations are the
externals of the table (`externals`). Then for every member whose name `moduleFunctions members`
maps to its Clight function (`lookup`), at every ghost, that function refines its body at the source
model with the `Array` calls under the calls of the module, the tie and the counts
(`CountedArrayModuleCallRefinesAt`). `countedArrayMembersCallRefines` is this at `arrayRuntime` and
`dispatcherIds`; at `headerArrayRuntime` and the generated-main projection identifiers it is
`HeaderCountedArrayModuleCallRefines`. The program may define an owned read. The result covers every
module of inputs and every such runtime.
-/
theorem countedArrayMembersCallRunAt {input : Input} {members : List Input}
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
          moduleFunctions members member.declaration.name = some callee.lowered.function ∧
          CalleeBodyReadyAt input.programCertificate input.program
            (runtime ghost) projectionIds (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleFunctions members) callee true [] callee.code)
    (values : ∀ member ∈ members, member.declaration.value = .code member.code)
    {excluded : List Name} {checked : List (Decl .impure)}
    (lines :
      (members.all fun member => ContractLine.checkCounted excluded checked member.code) = true)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (notArray : ∀ member ∈ members,
      member.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {member : Input} (mem : member ∈ members)
    (lookup : moduleFunctions members member.declaration.name = some member.function) :
    ∀ ghost : MpzGhost,
      CountedArrayModuleCallRefinesAt input.program (runtime ghost) projectionIds
        (members.map Input.declaration) member.function member.declaration member.code :=
  fun ghost =>
    countedArrayModuleCallRunAt (certified := input.programCertificate) rfl
      (fun _ declared => by
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declared
        exact callees ghost other otherMem)
      (Input.contractModuleLines (List.all_eq_true.mp lines) values) (includes ghost)
      externals.defines (moduleFunctions_unmapped notExtern notArray).1
      (moduleFunctions_unmapped notExtern notArray).2 (List.mem_map_of_mem mem) (values member mem)
      lookup

/--
**The members of a module with count steps and `Array` calls refine under its closed calls and
the counts.**

`countedArrayMembersCallRunAt` at `arrayRuntime` and `dispatcherIds`, at the module of the
declarations of the inputs `members`, whose programs and program certificates are those of `input`
(as for the inputs of one evaluation), and at the function map `moduleFunctions members`: let every
member's declaration have at every ghost `ghost` a generated callee over the runtime
`arrayRuntime input.program ghost`, emitted in the context of `input`, whose function
`moduleFunctions members` maps the member's name to, with a body certified at `counted = true` over
the top-half primitives with the partial applications at the arities of the module
(`CalleeBodyReadyAt … true []`, `callees`, which `Input.CalleeEntryReady.countedCallee` gives), let
the body `member.code` of each member (`values`) pass `ContractLine.checkCounted excluded checked`
(`lines`, which the kernel's reduction of `List.all` decides), and let no member be named by a
modeled extern (`notExtern`) or by an operation of the table (`notArray`), in a program whose
definitions at the C names of the operations are the externals of the table (`externals`). Then for
every member whose name `moduleFunctions members` maps to its Clight function (`lookup`), that
function refines its body at the source model with the `Array` calls under the calls of the module,
the tie and the counts (`CountedArrayModuleCallRefines`). The program may define an owned read. The
result covers every module of inputs.
-/
theorem countedArrayMembersCallRefines {input : Input} {members : List Input}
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
            (moduleFunctions members) callee true [] callee.code)
    (values : ∀ member ∈ members, member.declaration.value = .code member.code)
    {excluded : List Name} {checked : List (Decl .impure)}
    (lines :
      (members.all fun member => ContractLine.checkCounted excluded checked member.code) = true)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (notArray : ∀ member ∈ members,
      member.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {member : Input} (mem : member ∈ members)
    (lookup : moduleFunctions members member.declaration.name = some member.function) :
    CountedArrayModuleCallRefines input.program (members.map Input.declaration) member.function
      member.declaration member.code :=
  countedArrayMembersCallRunAt (runtime := arrayRuntime input.program)
    (fun ghost => ContractLayer.includesOf_union Tactic.Certify.ArrayCall.arrayEntries _ ghost)
    callees values lines externals notExtern notArray mem lookup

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

/--
The array module route for `f` (see the module docstring), for a module without header targets.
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
-/
def certify (hooks : Module.Hooks) (context : Module.Context) (header : Bool := false) :
    TermElabM (Array (Name × Nat) × Bool × String) := do
  let ns := context.f ++ `certified
  let inputType := mkConst ``Closing.Input
  let programE := mkConst (ns ++ `program)
  let counted := !(bodies context.evaluation context.members).all (ContractLine.check [] []) ||
    (← Body.kernelTrue (mkApp2 (mkConst ``ArrayCall.definesOps) (mkConst ``ArrayCall.ownedOp)
      programE))
  let (callees, calleeCosts) ← Module.addMembers hooks context header
  let mut costs : Array (Name × Nat) := calleeCosts
  let members : Array Module.Member :=
    #[{ name := context.f, input := mkConst (ns ++ `input), ready := mkConst (ns ++ `ready),
        bodyReady := ns ++ `body_ready }] ++ callees
  let first := members[0]!
  let membersE ← mkListLit inputType (members.toList.map (·.input))
  let declarationsE ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersE]
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
  let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
    (mkConst ``CertiLean.Source.Model.prims) globalsE
  let functionsE := mkApp (mkConst ``Closing.moduleFunctions) membersE
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) first.input
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  let memberTargetsOf ← Module.memberTargets members functionsE namesNodupE
  let targetNames := members.map fun member => some member.name
  let idsE ← if header then
      mkProjection
        (mkConst ``CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers)
        `projection
    else pure (mkConst ``EndToEnd.dispatcherIds)
  let runtimeName := if header then ``EndToEnd.headerArrayRuntime else ``EndToEnd.arrayRuntime
  let profileText := if header then "BodyProfile.headerArray" else "BodyProfile.array"
  let ghostType := mkConst ``MpzGhost
  let trueEq := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let noPointers ← mkListLit (← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]) []
  for member in members do
    -- The member's program, runtime and certificate: those of `f` up to unfolding.
    let memberProgramE := mkApp (mkConst ``Closing.Input.program) member.input
    let memberCertificateE := mkApp (mkConst ``Closing.Input.programCertificate) member.input
    let targetType := mkApp2 (mkConst ``CallTarget) memberProgramE functionsE
    let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) memberProgramE functionsE
      (← mkListLit targetType (memberTargetsOf memberProgramE))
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
      let (witness, holes) ← (Body.search searchContext codeE).run #[]
      unless holes.isEmpty do
        throwError "the witness {Body.witnessFormat witness} of the member {member.name} under \
          {profileText} has holes"
      let witnessE ← Body.witnessExpr witness
      let valid ← if counted then
          mkAppM ``BodyModule.validateAt
            #[profileE, moduleE, declarationsE, calleeE, mkConst ``Bool.true, witnessE, codeE]
        else
          mkAppM ``BodyModule.validate #[profileE, moduleE, declarationsE, calleeE, witnessE, codeE]
      let type ← if counted then
          mkAppM ``CalleeBodyReadyAt
            #[memberCertificateE, memberProgramE, runtimeE, idsE, declarationsE, primitivesE,
              functionsE, calleeE, mkConst ``Bool.true, noPointers, codeE]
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
      (s!"The body of `{member.name}`, a member of the module of `{context.f}`, is certified \
        over its generated callee ({if counted then "`CalleeBodyReadyAt` at `counted = true`"
          else "`CalleeBodyReady`"}), at every ghost `ghost`, for the runtime \
        `EndToEnd.{if header then "headerArrayRuntime" else "arrayRuntime"}` of the program \
        at `ghost`, in the module of the members with the function map \
        `Closing.moduleFunctions`: one kernel evaluation of \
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
  let calleesE ← if counted then
      withLocalDeclD `ghost ghostType fun ghost => do
        let claimType ← if header then
            Meta.instantiateForall
              (← Meta.inferType (mkAppN (mkConst ``Closing.countedArrayMembersCallRunAt)
                #[first.input, membersE, runtimeFamilyE, idsE])) #[includesE]
          else
            Meta.inferType
              (mkApp2 (mkConst ``Closing.countedArrayMembersCallRefines) first.input membersE)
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
  -- `∀ member ∈ members, member.declaration.value = .code member.code`, from the entry facts.
  let valueP ← withLocalDeclD `member inputType fun member => do
    let declaration := mkApp (mkConst ``Closing.Input.declaration) member
    mkLambdaFVars #[member] (← mkEq (← mkAppM ``Decl.value #[declaration])
      (mkApp2 (mkConst ``DeclValue.code) (mkConst ``Purity.impure)
        (mkApp (mkConst ``Closing.Input.code) member)))
  let valuesE ← Module.forallMem inputType valueP (← members.toList.mapM fun member => do
    return (member.input, ← mkAppM ``Closing.Input.CalleeEntryReady.value
      #[← mkAppM ``Closing.Input.LineCalleeReady.toCalleeEntryReady #[member.ready]]))
  -- `lines`, `notExtern` and `notArray`, decided by the kernel.
  let excludedE := mkApp (mkConst ``List.nil [0]) (mkConst ``Name)
  let checkedE := mkApp (mkConst ``List.nil [0])
    (mkApp (mkConst ``Decl) (mkConst ``Purity.impure))
  let lineFn ← withLocalDeclD `member inputType fun member => do
    mkLambdaFVars #[member] (← mkAppM
      (if counted then ``ContractLine.checkCounted else ``ContractLine.check)
      #[excludedE, checkedE, mkApp (mkConst ``Closing.Input.code) member])
  let linesE ← mkExpectedTypeHint trueEq
    (← mkEq (← mkAppM ``List.all #[membersE, lineFn]) (mkConst ``Bool.true))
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
  let externalsE ← Verdict.arrayExternals programE namesNodupE
  let notOwnedE := mkApp2 (mkConst ``ArrayCall.not_ownedDefined) programE
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false))
  let tail ← mkListLit inputType (members.toList.tail.map (·.input))
  let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) inputType first.input tail
  let codeE := mkConst (ns ++ `code)
  let refinesName := ns ++ `refines
  let claimName := match counted, header with
    | false, false => ``ArrayModuleCallRefines
    | false, true => ``HeaderArrayModuleCallRefines
    | true, false => ``CountedArrayModuleCallRefines
    | true, true => ``HeaderCountedArrayModuleCallRefines
  let type := mkAppN (mkConst claimName)
    #[programE, declarationsE, mkConst (ns ++ `function), mkConst (ns ++ `declaration), codeE]
  let proof := if header then
      if counted then
        mkAppN (mkConst ``Closing.countedArrayMembersCallRunAt)
          #[first.input, membersE, runtimeFamilyE, idsE, includesE, calleesE, valuesE, excludedE,
            checkedE, linesE, namesNodupE, externalsE, notExternE, notArrayE, first.input, mem,
            Module.lookupOf first]
      else
        mkAppN (mkConst ``Closing.arrayMembersCallRunAt)
          #[first.input, membersE, runtimeFamilyE, idsE, includesE, calleesE, valuesE, excludedE,
            checkedE, linesE, namesNodupE, externalsE, notOwnedE, notExternE, notArrayE,
            first.input, mem, Module.lookupOf first]
    else if counted then
      mkAppN (mkConst ``Closing.countedArrayMembersCallRefines)
        #[first.input, membersE, calleesE, valuesE, excludedE, checkedE, linesE, namesNodupE,
          externalsE, notExternE, notArrayE, first.input, mem, Module.lookupOf first]
    else
      mkAppN (mkConst ``Closing.arrayMembersCallRefines)
        #[first.input, membersE, calleesE, valuesE, excludedE, checkedE, linesE, namesNodupE,
          externalsE, notOwnedE, notExternE, notArrayE, first.input, mem, Module.lookupOf first]
  let heartbeats ← hooks.addTheorem refinesName type proof
    s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the \
      impure LCNF body `{ns ++ `code}` of the declaration of `{context.f}` at the source model \
      with the `Array` calls under the calls of the module of `{context.f}` closed and the array \
      tie{if counted then " and the counts" else ""} \
      (`{claimName.replacePrefix `CertiLean .anonymous}`): at every ghost, in the model of \
      the top-half primitives with the calls of the `Array` table whose calls of a member run its \
      body, every terminating run of the body entered with arguments of the parameter types is a \
      {if counted then "`ClightCallRunAt (CountedTie True (StringsDefined _))`, from every caller \
        world with the count of every heap object in its block (`CountsReady 0`),"
        else "`ClightCallRunAt (RouteTie (StringsDefined _))`"} of the function in \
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
    (← Verdict.thunkGetNote externalsE))

end CertiLean.Tactic.Certify.ArrayModule
