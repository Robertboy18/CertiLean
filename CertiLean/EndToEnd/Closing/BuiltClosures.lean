/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.NestedRuns
public import CertiLean.Simulation.Concrete.Layers.ClosureDepth

/-!
# The calls of the closures that a module builds, from the certificates of its members

`moduleEntryMatchedRefinesAt` takes the runs of every closure as a premise (`CalleesRun`). For a
function that the module partially applies itself, its own body is certified in the same module.
This module derives the runs of these functions from the claims of the members and leaves only the
closures that come from the arguments (`ArgumentClosuresRun`) as a premise.

The derivation is by induction on the depth of the nesting of closure calls:

* `closureRuntime program base depth` (`Layers/ClosureDepth.lean`): the base runtime with `depth`
  layers of the rules of `lean_apply_n`; the callee of a closure in one layer runs in the layer
  below;
* `nestedCalls` (`Simulation/Concrete/Closure/NestedCalls.lean`): the calls of closures at that
  depth, over the primitives of the source model;
* `calleesRun_nestedCallsAt`: at every depth these calls are runs of the functions that the code map
  points to (`CalleesRun`), when those of `call` outside `built` are, and the module claim holds at
  each depth for the declarations of `built`. `calleesRun_nestedCalls` (`NestedRuns.lean`) is the
  rule for the claims with a premise on the entry of the body and inside root frames;
* `moduleEntryBuiltRefinesAt`: the module claim at every depth, with no premise on the functions of
  `built` but the check of their C types and code pointers (`BuiltCode`);
* `moduleEntryBuiltChecked`: that claim with `BuiltCode` from its checks, and with the functions
  that the module partially applies but does not have as members (`outside`) as a premise of its own
  (`BuiltClosuresRun`).

The results hold for every program, base runtime with one trace, module and depth. Compiler IR → C refinement.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

section Calls

variable {program : CheckedProgram} {base : Concrete.Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
  {P : List (Decl .impure)} {functions : Name → Option Clight.Function} {built : List Name}
  {code : Name → Value}
  {call :
    Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

/-- **The calls of closures are runs at every depth.** Let the base runtime have one trace
(`silent`), the calls of `call` outside `built` be runs of the functions that `code` points to
(`arguments`), and the functions of `built` have their C functions there (`builtCode`). If at each
depth whose calls are runs the module claim holds, one layer above, for the declarations of `built`
(`refines`), then the calls of `nestedCalls` are runs at every depth. -/
theorem calleesRun_nestedCallsAt
    (silent : ∀ trace : base.Trace, trace = base.emptyTrace)
    (arguments : ArgumentClosuresRun program base projectionIds code call [] built)
    (builtCode : BuiltCode program base functions P code built)
    (refines :
      ∀ depth,
        CalleesRun program (closureRuntime program base depth) projectionIds code
            (nestedCalls Source.Model.prims globals P built call depth) →
          ∀ declaration ∈ P, declaration.name ∈ built →
            ∀ {body : Code .impure}, declaration.value = .code body →
              ∀ {function : Clight.Function}, functions declaration.name = some function →
                ModuleEntryClosureCountedRefinesAt program
                  (closureRuntime program base (depth + 1)) projectionIds globals P function
                  declaration body code
                  (MatchedApplyClosure
                    (nestedCalls Source.Model.prims globals P built call depth))) :
    ∀ depth,
      CalleesRun program (closureRuntime program base depth) projectionIds code
        (nestedCalls Source.Model.prims globals P built call depth) := by
  have outside : ∀ depth,
      ArgumentClosuresRun program (closureRuntime program base depth) projectionIds code call []
        built := by
    intro depth
    induction depth with
    | zero => exact arguments
    | succ depth ih =>
      exact CalleesRunWith.externalUnion ih
        (ClosureApplicationRuntimeLayer.Call program (closureRuntime program base depth))
  intro depth name values state finalState result called
  refine gradedCalls_induction
    (holds := fun depth name values state finalState result =>
      ∃ function,
        (clightModel program (closureRuntime program base depth)).findFunction (code name) =
            some (.internal function) ∧
          ClightSemantics.functionType function =
            ClosureApplicationRuntimeLayer.calleeFunctionType values.length ∧
          CountedStoppedCallRunWith program (closureRuntime program base depth) projectionIds code
            function 0 [] values state finalState result)
    (fun below _ _ _ _ _ _ other called => outside below _ _ _ _ _ ⟨other, called⟩)
    (fun below _ runs declaration declared member _ value _ _ _ _ _ run => ?_) called
  obtain ⟨function, mapped, target⟩ := builtCode declaration declared member
  obtain ⟨typed, entryState, bodyState, bound, execution, rfl⟩ := run
  have stopped := target.stoppedRun typed
    (refines below (fun _ _ _ _ _ called => runs called) declaration declared member value mapped _ _
      entryState _ bodyState typed bound execution)
    (closureRuntime_silent silent (below + 1)) (extra := []) fun _ _ _ =>
      ⟨fun held => ⟨held.1, held.2, fun _ member => nomatch member⟩,
        fun held => ⟨held.1, held.2.1⟩⟩
  exact stopped

end Calls

/-- **A module whose bodies apply closures and build closures of its own functions refines, at every
nesting depth of closure calls (compiler IR → C refinement).** `moduleEntryMatchedRefinesAt` with the calls of
closures at depth `depth` (`nestedCalls`) over the runtime with `depth` layers
(`closureRuntime program base depth`): the runs of the functions `built` that the module partially
applies itself come from the certificates of the members (`calleesRun_nestedCallsAt`), and the only
premise on the runs of closures is `ArgumentClosuresRun`, for the other functions. The members are
certified at every depth (`memberCallees`), `BuiltCode` is a check of the C functions of `built`,
and the base runtime has one trace (`silent`). -/
theorem moduleEntryBuiltRefinesAt {input : Input} {members : List Input}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {built : List Name}
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (silent : ∀ trace : base.Trace, trace = base.emptyTrace)
    (memberCallees :
      ∀ depth, ∀ member ∈ members,
        ∃ callee : GeneratedCallee program (closureRuntime program base (depth + 1)),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            BodyReadyWith input.programCertificate program
              (closureRuntime program base (depth + 1)) projectionIds
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure
                (MatchedApplyClosure
                  (nestedCalls Source.Model.prims globals (members.map Input.declaration) built call
                    depth))).withPartialApply globals)
              (moduleLinkedFunctions members links) callee true [] [] false false true
              callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (guarded :
      CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true)
    (code : Name → Value)
    (builtCode :
      BuiltCode program base (moduleLinkedFunctions members links)
        (members.map Input.declaration) code built)
    (arguments : ArgumentClosuresRun program base projectionIds code call [] built)
    (reads :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (results :
      ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        call name arguments state finalState result → result.IsObject)
    (pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (input.resolved.context input.runtime) LP64ClightContext.context f info) block,
        (clightModel program base).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (depth : Nat) {member : Input} (memberMem : member ∈ members) {function : Clight.Function}
    (functionLookup :
      moduleLinkedFunctions members links member.declaration.name = some function)
    {body : Code .impure} (value : member.declaration.value = .code body) :
    ModuleEntryClosureCountedRefinesAt program (closureRuntime program base (depth + 1))
      projectionIds globals (members.map Input.declaration) function member.declaration body code
      (MatchedApplyClosure
        (nestedCalls Source.Model.prims globals (members.map Input.declaration) built call
          depth)) := by
  have refines : ∀ depth,
      CalleesRun program (closureRuntime program base depth) projectionIds code
          (nestedCalls Source.Model.prims globals (members.map Input.declaration) built call
            depth) →
        ∀ {member : Input}, member ∈ members → ∀ {function : Clight.Function},
          moduleLinkedFunctions members links member.declaration.name = some function →
          ∀ {body : Code .impure}, member.declaration.value = .code body →
            ModuleEntryClosureCountedRefinesAt program (closureRuntime program base (depth + 1))
              projectionIds globals (members.map Input.declaration) function member.declaration
              body code
              (MatchedApplyClosure
                (nestedCalls Source.Model.prims globals (members.map Input.declaration) built call
                  depth)) :=
    fun depth callees _ memberMem _ functionLookup _ value =>
      moduleEntryMatchedRefinesAt checkedProgramInput links linked (memberCallees depth) notExtern
        nodup guarded memberMem functionLookup value code callees (nestedCalls_reads reads depth)
        (nestedCalls_results results depth)
        (fun source block found => pointers source block
          ((findSymbol_closureRuntime (depth + 1)).symm.trans found))
  refine refines depth (calleesRun_nestedCallsAt silent arguments builtCode ?_ depth) memberMem
    functionLookup value
  intro depth callees declaration declared _ body value function mapped
  obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp declared
  exact refines depth callees memberMem mapped value

/-- There is no call of a function of the empty list: `BuiltClosuresRun` at no function. -/
theorem builtClosuresRun_nil (program : CheckedProgram) (base : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value)
    (call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    BuiltClosuresRun program base projectionIds code call [] [] :=
  fun _ _ _ _ _ ⟨member, _⟩ => nomatch member

/-- **`moduleEntryBuiltRefinesAt` from checks.** The C functions of `built` are given by `checks`
(`BuiltCode.of_checks`). The functions `outside` are those that the module partially applies and
does not have as members: their runs are the premise `BuiltClosuresRun`, apart from the premise
`ArgumentClosuresRun` on the closures that the module does not build. With `outside = []` the former
holds (`builtClosuresRun_nil`). The nesting depth is the last argument. -/
theorem moduleEntryBuiltChecked {input : Input} {members : List Input}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) (globals : GlobalInfo)
    (built outside : List Name)
    (call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (silent : ∀ trace : base.Trace, trace = base.emptyTrace)
    (memberCallees :
      ∀ depth, ∀ member ∈ members,
        ∃ callee : GeneratedCallee program (closureRuntime program base (depth + 1)),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            BodyReadyWith input.programCertificate program
              (closureRuntime program base (depth + 1)) projectionIds
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure
                (MatchedApplyClosure
                  (nestedCalls Source.Model.prims globals (members.map Input.declaration) built call
                    depth))).withPartialApply globals)
              (moduleLinkedFunctions members links) callee true [] [] false false true
              callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (guarded :
      CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true)
    (checks :
      ∀ member ∈ members, member.declaration.name ∈ built →
        ∃ target : CallTarget program (moduleLinkedFunctions members links),
          target.name = member.declaration.name ∧
            builtCheck (input.resolved.context input.runtime) member.declaration
                target.identifier = true ∧
            ClightSemantics.functionType target.function =
              ClosureApplicationRuntimeLayer.calleeFunctionType
                member.declaration.params.toList.length)
    (member : Input) (memberMem : member ∈ members) (function : Clight.Function)
    (functionLookup :
      moduleLinkedFunctions members links member.declaration.name = some function)
    (body : Code .impure) (value : member.declaration.value = .code body)
    (code : Name → Value)
    (outsideRuns :
      BuiltClosuresRun program base projectionIds code
        (fun name arguments state finalState result =>
          name ∉ built ∧ call name arguments state finalState result) [] outside)
    (arguments : ArgumentClosuresRun program base projectionIds code call [] (built ++ outside))
    (reads :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (results :
      ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        call name arguments state finalState result → result.IsObject)
    (pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (input.resolved.context input.runtime) LP64ClightContext.context f info) block,
        (clightModel program base).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (depth : Nat) :
    ModuleEntryClosureCountedRefinesAt program (closureRuntime program base (depth + 1))
      projectionIds globals (members.map Input.declaration) function member.declaration body code
      (MatchedApplyClosure
        (nestedCalls Source.Model.prims globals (members.map Input.declaration) built call
          depth)) := by
  refine moduleEntryBuiltRefinesAt checkedProgramInput links linked silent memberCallees notExtern
    nodup guarded code
    (.of_checks (fun _ _ source block found => pointers source block found) checks) ?_ reads results
    pointers depth memberMem
    functionLookup value
  rintro name values state finalState result ⟨unbuilt, called⟩
  by_cases outer : name ∈ outside
  · exact outsideRuns name values state finalState result ⟨outer, unbuilt, called⟩
  · exact arguments name values state finalState result
      ⟨fun member => (List.mem_append.mp member).elim unbuilt outer, called⟩

end CertiLean.EndToEnd.Closing
