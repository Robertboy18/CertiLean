/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Closing.Closure.ModuleAt
public import CertiLean.Simulation.Concrete.Closure.DirectApplications

/-! # Module entry with direct closure applications

The ordinary application validator establishes the member facts for a
runtime and source application relation. The simulation specializes this
pair to a common bound on the number of returned closures followed at
each site. The code map must supply pointers even for closures passed
in by the caller, since copying a closure copies its function pointer.
-/

@[expose] public section
namespace CertiLean.EndToEnd.Closing

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC

/-- From counted bodies and the runs of their possible closure callees,
close all ordinary module calls in the model of direct applications.
The two code premises distinguish the representation of arbitrary
captured functions from the symbol lookup of emitted functions. -/
theorem moduleEntryDirectRefinesAt {input : Input} {members : List Input}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (bound : Nat)
    (memberCallees :
      ∀ member ∈ members,
        ∃ callee :
            GeneratedCallee program (directApplicationRuntime program base bound),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            BodyReadyWith input.programCertificate program
              (directApplicationRuntime program base bound) projectionIds
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure
                (DirectApplications call bound)).withPartialApply globals)
              (moduleLinkedFunctions members links) callee true [] [] false false true
              callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (guarded :
      CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true)
    {member : Input} (memberMem : member ∈ members) {function : Clight.Function}
    (functionLookup :
      moduleLinkedFunctions members links member.declaration.name = some function)
    {body : Code .impure} (value : member.declaration.value = .code body)
    (code : Name → Value) (callees : CalleesRun program base projectionIds code call)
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
        (clightModel program (directApplicationRuntime program base bound)).findSymbol
            source.identifier = some block →
          code f = .pointer block Offset.zero) :
    ModuleEntryClosureCountedRefinesAt program
      (directApplicationRuntime program base bound) projectionIds globals
      (members.map Input.declaration) function member.declaration body code
      (DirectApplications call bound) :=
  moduleEntryAppliedRefinesAt checkedProgramInput links linked memberCallees notExtern nodup
    (countedDirectApplications callees reads codePointers bound)
    (DirectApplications.isObject results) pointers
    (fun _ => guarded) memberMem functionLookup value

end CertiLean.EndToEnd.Closing
