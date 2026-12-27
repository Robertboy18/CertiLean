/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.ShapedLinked
public import CertiLean.EndToEnd.Closing.Module
public import CertiLean.Simulation.Concrete.SelfTail.CountedNonTail

/-!
# The closing theorem for a counted self tail body with non-tail self calls

A counted body with object `cases` and self tail calls (`Closing/Counted/ShapedLinked.lean`) may
also call its own declaration outside a tail position, as `Lean.Grind.AC.Expr.toSeq'` does in
`toSeq' a (toSeq' b s)`. The emitter writes such a call as a C call of the generated function
itself, so the call table maps the declaration's name to that function, as the module route's
table of the module of the declaration alone does (`Closing.moduleLinkedFunctions [input] links`).

* `Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_member`: the closing
  theorem `Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_linked` at the
  call table over `Closing.moduleLinkedFunctions [input] links`, by
  `SelfTailCallee.countedShapedCallRefinesWith_member`.

It holds for every program; the claim is `CountedShapedCallRefines` (compiler IR → C refinement).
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
open CertiLean.Simulation.Concrete.Heap (ShapeSignature checkModule checkModule_sound)

namespace Closing

namespace Input

/--
**The closing theorem of a counted body with object `cases`, increments, self tail calls,
non-tail self calls and calls of header-table functions (compiler IR → C refinement).**
`countedShapedCallRefines_of_validateCountedShapedTails_linked` with the call table `table` over
`Closing.moduleLinkedFunctions [input] links`, which maps the declaration's name to the Clight
function of the input and every other name to the function of its link in `links` (`linked`,
`Header.ExternLink`), for a declaration that is not an extern of the source model (`notExtern`):
for a self tail recursive callee `f` whose witness passes
`BodyModule.validateCountedShapedWith true` with the leaf check `setsGuarded true [] []` for the
profile `BodyProfile.header`, the call table `table`, the object-tag layer `ObjectTagLayer.header`
and the parameter shapes of the declaration under `signature`, in a module that passes `checkModule`
and claims no result shape for the modeled externs (`primResults`), the Clight function of the input
refines its body in the model of the closed calls of the declaration from every caller memory with
`CountsReady 0` (`CountedShapedCallRefines`). A self call outside a tail position is a call of the
input's own function (`SelfTailCallee.countedShapedCallRefinesWith_member`), and a closed call of
another name is a counted run over the links (`Header.countedCallsRefine_closedExternLinks`).
-/
theorem countedShapedCallRefines_of_validateCountedShapedTails_member (input : Input)
    (inline : input.inlineClosure = true) {signature : ShapeSignature}
    (notExtern : input.declaration.name ∉ Source.primNames)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (table : BodyModule (input.headerProgram inline) (moduleLinkedFunctions [input] links))
    (f : SelfTailCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : f.callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : f.callee.declaration = input.declaration)
    (code_eq : f.callee.code = input.code)
    (lowered_eq : f.callee.lowered = input.lowered)
    (moduleChecked : checkModule [input.declaration] signature = true)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    {witness : ShapedWitness}
    (checked :
      BodyModule.validateCountedShapedWith true
          (fun c => CertiLean.Runtime.setsGuarded true [] [] c)
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          table
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          (signature.locals input.declaration.name) [input.declaration] f.callee witness
          input.code = true) :
    CountedShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
      (signature.locals input.declaration.name) input.function input.declaration input.code := by
  obtain ⟨header⟩ := input.headerCertificates.2
  have mapped :
      moduleLinkedFunctions [input] links input.declaration.name = some input.function := by
    rw [moduleLinkedFunctions_eq_or]
    unfold moduleFunctions
    rw [EmitC.Utf8.Name.bytesBEq_eq]
    simp
  have other :
      ∀ name, name ≠ input.declaration.name →
        moduleLinkedFunctions [input] links name = links.lookup name := fun name differs => by
    rw [moduleLinkedFunctions_eq_or]
    dsimp only
    rw [moduleFunctions_eq_none fun member mem same =>
      differs (by rw [← same, List.mem_singleton.1 mem])]
    rfl
  rw [← declaration_eq] at moduleChecked notExtern mapped other
  rw [← declaration_eq, ← code_eq] at checked ⊢
  rw [show input.function = f.callee.lowered.function by rw [lowered_eq]; rfl] at mapped ⊢
  exact SelfTailCallee.countedShapedCallRefinesWith_member f rfl baseContext_eq
    (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
    (fun _ _ _ _ primitive => f.notPrimitive (Source.Model.Prim.mem_primNames primitive))
    (checkModule_sound moduleChecked)
    (fun _ called name arguments state finalState result typed function lookup =>
      Header.countedCallsRefine_closedExternLinks input.programCertificate
        (input.headerProgram inline) rfl header (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection linked
        (fun _ member => List.mem_singleton.1 member ▸ notExtern)
        (fun _ _ _ _ _ call => (called _ _ _ _ _ call).2) name arguments state finalState result
        typed function ((other name (called _ _ _ _ _ typed.2).1).symm.trans lookup))
    mapped
    (BodyModule.validateCountedShapedWith_sound (certified := input.programCertificate) witness
      f.callee.code checked)
    (Source.Model.prims_keepsCounted.withPartialApply _) fun _ guarded => guarded

end Input

end Closing

end CertiLean.EndToEnd
