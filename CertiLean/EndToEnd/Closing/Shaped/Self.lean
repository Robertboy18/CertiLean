/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Shaped.Members

/-!
# A member of a shaped module as the input

The closing theorems of `Closing/Shaped/Members.lean` certify the body of the input by the shaped
validator over the module of its callees, so the input calls the members but is not one of them.
A body that calls itself outside tail position, and maybe in tail position too, needs its own
declaration in the module: its calls of itself are calls of a member, and its self tail calls
restart the function. Then the claim of the input is the claim of that member, and the body of
the input needs no check beyond the one of the member:

* `ShapedModuleCallRefines.of_member`: when the bodies of the module `P` refine on shaped
  arguments (`BodiesRefineShapedWith`) and the primitive calls refine on shaped arguments, the
  Clight function to which the function map sends the name of a declaration `d` of `P`, the only
  one of `P` with its name, refines the body of `d` under the closed calls of `P` at the parameter
  shapes of `d` (`ShapedModuleCallRefines`): a run of the body is a closed call of `d`
  (`Source.closedCall_body`), which the call knot of the module refines
  (`moduleCallRunWith_of_shapedClosedCall`);
* `Closing.Input.shapedModuleCallRefines_of_tail_linked`: the closing theorem of the module route
  linked with header targets for an input that is a member of the module and one of its self
  recursive callees `tails` (`SelfTailCallee`), under the premises of
  `Closing.Input.bodiesRefineShaped_of_tails_linked`.

Both hold for every module, every declaration and every witness that the validators accept.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap

/--
**A member of a module whose bodies refine on shaped arguments refines under the closed calls of
the module (compiler IR → C refinement).** Let the bodies of the module `P` refine on shaped arguments over
`primitives` with the partial applications at the arities of `P` (`bodies`,
`BodiesRefineShapedWith`), and the calls of `primitives` on shaped arguments refine
(`primitiveRuns`). Let `d` be a declaration of `P` (`member`), the only one of `P` with its name
(`unique`), with the body `code` (`value`), whose name `functions` maps to `function` (`mapped`).
Then `function` refines `code` in the model of the closed calls of `P` at the parameter shapes of
`d` under `signature` (`ShapedModuleCallRefines`): the run of `code` from the binding of the
arguments is a closed call of `d` (`Source.closedCall_body`), typed and shaped since `d` is the
only declaration with its name, which is a `ModuleCallRunWith` of `function`
(`moduleCallRunWith_of_shapedClosedCall`) whose result has the generated type of `d`. The body
of `d` may call `d` itself, in tail position or not.
-/
theorem ShapedModuleCallRefines.of_member
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {signature : ShapeSignature} {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (bodies :
      BodiesRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P
        signature (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (primitiveRuns :
      CallsRefineShapedWith (BothRun (ClightCallRun program runtime projectionIds) P) P
        signature functions primitives.call)
    {d : Decl .impure} (member : d ∈ P) (unique : ∀ e ∈ P, e.name = d.name → e = d)
    {code : Code .impure} (value : d.value = .code code)
    {function : Clight.Function} (mapped : functions d.name = some function) :
    ShapedModuleCallRefines program runtime projectionIds primitives (signature.locals d.name) P
      function d code := by
  intro arguments state entryState bodyState result typed shaped bound execution
  refine ClightCallRun.of_heapBelowNext fun below => ?_
  have closed :=
    Source.closedCall_body
      (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
      (prim := primitives.call) (enter := Source.Model.enter) (leave := Source.Model.leave)
      member value
      ((Source.bindParams_withCall
          (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
          (primitives.closeCalls P).call _ _ _).symm.trans bound)
      execution
  obtain ⟨_, run⟩ :=
    moduleCallRunWith_of_shapedClosedCall
      (primitives := primitives.withPartialApply (GlobalInfo.ofDecls P))
      (fun _ _ _ _ _ _ _ _ weaken run => run.mono weaken) primitiveRuns bodies
      ⟨fun e eMem named => by rw [unique e eMem named]; exact typed, closed,
        fun e eMem named => by rw [unique e eMem named]; exact shaped, below⟩
      function mapped
  exact run.1.mono fun resultTyped => by
    obtain ⟨e, eMem, named, typedResult⟩ := resultTyped ⟨d, member, rfl⟩
    rw [← unique e eMem named]
    exact typedResult

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeSignature checkModule)

namespace Closing

namespace Input

/--
**The module route for an input that is a self recursive member of its module, linked with
header-table functions (compiler IR → C refinement).** Under the premises of
`bodiesRefineShaped_of_tails_linked` (`links` to `moduleChecked`), let `input` be one of the
members (`inputMem`) and the self recursive callee `f` of `tails` (`fMem`) have its declaration,
body and lowering (`declaration_eq`, `code_eq`, `lowered_eq`). Then the Clight function of the
input refines its body in the model of the closed calls of the members at the parameter shapes of
its name under `signature` (`ShapedModuleCallRefines`), by `ShapedModuleCallRefines.of_member`:
the bodies of the members refine on shaped arguments (`bodiesRefineShaped_of_tails_linked`), the
primitive calls refine over the links (`primsBoth_moduleLinked`), the declaration of `f` is the
only one of the members with its name (`unique`) and the function map sends that name to the
lowered function of `f` (`mapped`). The body of the input is certified once, as the body of `f`
(`SelfTailCallee.ShapedModuleBody`, in `tailsReady`), with its calls of itself outside tail
position as calls of the member `f` and its self tail calls as restarts.
-/
theorem shapedModuleCallRefines_of_tail_linked (input : Input)
    (inline : input.inlineClosure = true) {members : List Input} {signature : ShapeSignature}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (tails : List (SelfTailCallee (input.headerProgram inline) (input.headerRuntime inline)))
    (tailsReady :
      ∀ f ∈ tails,
        f.ShapedModuleBody Program.GeneratedMainInlineHeader.identifiers.projection
          (members.map Input.declaration) signature
          (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          (moduleLinkedFunctions members links))
    (unique :
      ∀ f ∈ tails, ∀ d ∈ members.map Input.declaration, d.name = f.callee.declaration.name →
        d = f.callee.declaration)
    (mapped :
      ∀ f ∈ tails,
        moduleLinkedFunctions members links f.callee.declaration.name =
          some f.callee.lowered.function)
    (callees :
      ∀ member ∈ members, (∀ f ∈ tails, member.declaration.name ≠ f.callee.declaration.name) →
        Nonempty
          (EntriesCallee (input.headerProgram inline) (input.headerRuntime inline)
              Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) member.declaration ⊕
            ShapedCallee input.programCertificate (input.headerProgram inline)
              (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) signature member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    (moduleChecked : checkModule (members.map Input.declaration) signature = true)
    {f : SelfTailCallee (input.headerProgram inline) (input.headerRuntime inline)}
    (fMem : f ∈ tails) (inputMem : input ∈ members)
    (declaration_eq : f.callee.declaration = input.declaration)
    (code_eq : f.callee.code = input.code)
    (lowered_eq : f.callee.lowered = input.lowered) :
    ShapedModuleCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
      (signature.locals input.declaration.name) (members.map Input.declaration) input.function
      input.declaration input.code := by
  have claim := ShapedModuleCallRefines.of_member
    (bodiesRefineShaped_of_tails_linked input inline links linked tails tailsReady unique mapped
      callees notExtern primResults moduleChecked)
    (CallsRefineWith.shaped (primsBoth_moduleLinked input inline links linked notExtern _ _))
    (by rw [declaration_eq]; exact List.mem_map.mpr ⟨input, inputMem, rfl⟩) (unique f fMem)
    f.callee.value (mapped f fMem)
  rw [declaration_eq, code_eq, lowered_eq] at claim
  exact claim

end Input

end Closing

end CertiLean.EndToEnd
