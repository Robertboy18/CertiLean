/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Once reads of a module with an object `cases` at the inline-closure header

`fA` calls `Shape.isUnit`, whose body has an object `cases` on its parameter: one arm compares a
field with a closed monomial through the derived `BEq` instance of `Mono` (a once read and a call
of `instBEqMono.beq`), the other compares a field with `-1`. The contract module route certifies
every member of the module by the counted shaped validator at the shape context of the signature
of the module, which claims the constructor shape of `Shape` for the parameter of `Shape.isUnit`
and for the parameter of `fA`, which it passes there.
The claim is `EndToEnd.HeaderContractOnceShapedModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.contractOnceShapedModuleCallRefinesTied_linked`: for every value
of the cell, from the caller worlds where it is warm, whose counted objects have their counts
(`CountsReady 0`) and whose memory the big-number ghost ties to the source heap (`MpzTied`), on
shaped arguments. The theorem holds for
every module of this shape; `fA` is an example.
-/

namespace CertiLeanTest.Certify.HeaderOnceShapedModule

/-- A monomial: a coefficient times a variable. -/
structure Mono where
  k : Int
  v : Nat
  deriving BEq

/-- A monomial or a coefficient. -/
inductive Shape where
  | circle (m : Mono)
  | square (k : Int)

/-- Whether `s` is `-1 * x_0` or `-1`: an object `cases`, a read of a closed monomial and a call of
the derived `BEq`. -/
@[noinline] def Shape.isUnit : Shape → Bool
  | .circle m => m == ⟨-1, 0⟩
  | .square k => k == -1

/-- `Shape.isUnit`, called. -/
def fA (s : Shape) : Bool := s.isUnit

end CertiLeanTest.Certify.HeaderOnceShapedModule

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CertiLeanTest.Certify.HeaderOnceShapedModule.fA

-- The claim of `fA` over the module of `fA`, `Shape.isUnit` and `instBEqMono.beq`, at the
-- inline-closure header, on the shapes of the signature of the module.
example := (CertiLeanTest.Certify.HeaderOnceShapedModule.fA.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderContractOnceShapedModuleCallRefines
    CertiLeanTest.Certify.HeaderOnceShapedModule.fA.certified.program ⟨_, value⟩
    (CertiLeanTest.Certify.HeaderOnceShapedModule.fA.certified.signature.locals _) _
    CertiLeanTest.Certify.HeaderOnceShapedModule.fA.certified.function _ _)
