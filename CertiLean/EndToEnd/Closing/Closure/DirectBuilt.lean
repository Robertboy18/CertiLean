/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Closing.BuiltClosures
public import CertiLean.Simulation.Concrete.Closure.DirectDepth

/-! # Calls of a module's own closures under direct application

Each checked member supplies a body execution at every nesting depth.
The tracked closure blocks give the callee's code pointer. The runs
of closures from outside the module remain explicit premises.
-/

@[expose] public section
namespace CertiLean.EndToEnd.Closing

open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC

/-- The direct application claim for checked module bodies. A call
of a function in `built` follows a certified body one layer down.
Applications of its returned closures are at the original nesting
depth and consume the separate budget `bound`. -/
theorem moduleEntryDirectBuiltChecked {input : Input} {members : List Input}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) (globals : GlobalInfo)
    (built outside : List Name)
    (call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (bound : Nat)
    (silent : ∀ trace : base.Trace, trace = base.emptyTrace)
    (memberCallees :
      ∀ depth, ∀ member ∈ members,
        ∃ callee : GeneratedCallee program (directDepthRuntime program base bound (depth + 1)),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            BodyReadyWith input.programCertificate program
              (directDepthRuntime program base bound (depth + 1)) projectionIds
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure
                (DirectApplications
                  (directCalls Source.Model.prims globals (members.map Input.declaration) built
                    (fun _ => call) bound depth) bound)).withPartialApply globals)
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
    (codePointers : ∀ f, ∃ b o, code f = .pointer b o)
    (pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (input.resolved.context input.runtime) LP64ClightContext.context f info) block,
        (clightModel program base).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (depth : Nat) :
    ModuleEntryClosureCountedRefinesAt program (directDepthRuntime program base bound (depth + 1))
      projectionIds globals (members.map Input.declaration) function member.declaration body code
      (DirectApplications
        (directCalls Source.Model.prims globals (members.map Input.declaration) built
          (fun _ => call) bound depth) bound) := by
  let P := members.map Input.declaration
  let applications := fun below => DirectApplications
    (directCalls Source.Model.prims globals P built (fun _ => call) bound below) bound
  let layer := fun below => directDepthRuntime program base bound (below + 1)
  have builtCode : BuiltCode program base (moduleLinkedFunctions members links) P code built :=
    .of_checks (fun _ _ source block found => pointers source block found) checks
  have other : ArgumentClosuresRun program base projectionIds code call [] built := by
    rintro f xs s t v ⟨unbuilt, called⟩
    by_cases outer : f ∈ outside
    · exact outsideRuns _ _ _ _ _ ⟨outer, unbuilt, called⟩
    · exact arguments _ _ _ _ _ ⟨fun h => (List.mem_append.mp h).elim unbuilt outer, called⟩
  have close : ∀ below,
      CountedApplicationsRefine (layer below) projectionIds code (applications below) 0 →
        ∀ ⦃m : Input⦄, m ∈ members → ∀ ⦃fn : Clight.Function⦄,
          moduleLinkedFunctions members links m.declaration.name = some fn →
          ∀ ⦃b : Code .impure⦄, m.declaration.value = .code b →
            ModuleEntryClosureCountedRefinesAt program (layer below) projectionIds globals
              P fn m.declaration b code (applications below) := by
    intro below applied m here fn mapped b isCode
    exact moduleEntryAppliedRefinesAt checkedProgramInput links linked (memberCallees below)
      notExtern nodup applied
      (DirectApplications.isObject (directCalls_results (calls := fun _ => call) results))
      (fun source block found => pointers source block found)
      (fun _ => guarded) here mapped isCode
  refine close depth ?_ memberMem functionLookup value
  refine countedNestedDirectApplications (bases := fun _ : Unit => base) (extra := fun _ => [])
    (calls := fun _ => call) (primitives := Source.Model.prims) (P := P) (built := built)
    (globals := globals) (bound := bound) (depth := depth)
    (fun _ _ => reads) codePointers (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    (fun below _ _ => CalleesRunWith.directDepth other bound below) ?_ ()
  rintro below _ prior _ _ _ _ _ _ ⟨member, _, d, declared, rfl, _, isCode, typed,
    entry, finish, bind, exec, rfl⟩
  obtain ⟨_, mapped, target⟩ := builtCode d declared member
  obtain ⟨_, here, rfl⟩ := List.mem_map.mp declared
  exact target.stoppedRun typed
    (close below (prior ()) here mapped isCode _ _ entry _ finish typed bind exec)
    (directDepthRuntime_silent silent bound (below + 1)) (extra := []) fun _ _ _ =>
      ⟨fun held => ⟨held.1, held.2, fun _ h => nomatch h⟩, fun held => ⟨held.1, held.2.1⟩⟩

end CertiLean.EndToEnd.Closing
