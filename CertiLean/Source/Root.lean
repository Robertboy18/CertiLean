/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Adequacy
public import CertiLean.Source.Guard

/-!
# Root certificates

A root is a declaration `fun (_ : Unit) => decide p`. Its specification `rootSpec abi p` is fixed:
the argument is `abi.unit` and the result is `abi.bool (decide p)`.

`Check F prim abi P root p` is a certificate for `p`. The frame, the primitives, the ABI, the
recorded program and the root are parameters, so a certificate supplies only the specifications,
the rank and one `Step` per declaration; the guard decides `P.WF ∧ P.InFragment`. The concrete
instance with every parameter pinned is `Source.Model.Certificate`. A free ABI would be unsound:
`Source.Negative.negAbi_check` is a `Check False` under an injective, negated Boolean decoding.

* `Check.root_returns`: the root, called on `abi.unit` from any valid state, has a closed run that
  returns `abi.bool (decide p)`.

The step from one observed run to `p` needs determinism of the closed program; it is proved on
the concrete model (`Source.Program.det`), and `Source.Model.Certificate.sound` is that step.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

variable {rt : RuntimeModel}

/-- How the root's `Unit` argument and Boolean result are represented. -/
structure RootABI (rt : RuntimeModel) where
  unit : rt.Value
  bool : Bool → rt.Value
  bool_inj : ∀ b b', bool b = bool b' → b = b'

/-- The fixed specification of a root `fun (_ : Unit) => decide p`. -/
def rootSpec (abi : RootABI rt) (p : Prop) [Decidable p] : Spec rt where
  A := Unit
  B := Bool
  meaning := fun _ => decide p
  args := fun _ _ vs => vs = [abi.unit]
  res := fun _ b r => r = abi.bool b

/-- A certificate that the root `root` of the recorded program `P` computes `decide p`, on the
frame `F` with primitives `prim` and ABI `abi`. -/
structure Check (F : Frame rt) (prim : CallRel rt) (abi : RootABI rt) (P : Program)
    (root : Decl .impure) (p : Prop) [Decidable p] where
  guard : Guard.check P = true
  root_mem : root ∈ P.decls
  root_sig : root.params.size = 1 ∧ root.type = .const ``UInt8 []
  S : Specs F
  root_spec : S.spec root.name = rootSpec abi p
  rank : Key S → Key S → Prop
  rank_wf : WellFounded rank
  steps : ∀ d ∈ P.decls, Step S P.decls prim rank d

variable {F : Frame rt} {prim : CallRel rt} {abi : RootABI rt} {P : Program}
  {root : Decl .impure} {p : Prop} [Decidable p]

/-- The program of a check is well formed. -/
theorem Check.wf (K : Check F prim abi P root p) : P.WF := (Guard.check_sound K.guard).1

/-- The root, called with `abi.unit` from any valid state, has a closed run that returns
`abi.bool (decide p)`. -/
theorem Check.root_returns (K : Check F prim abi P root p) (s : rt.State) (hs : F.Inv s) :
    ∃ r s', closedCall P.decls prim F.enter F.leave root.name [abi.unit] s s' r ∧
      r = abi.bool (decide p) := by
  obtain ⟨r, s', hcall, hres, -, -, -⟩ :=
    adequacy_at K.S P.decls prim K.rank K.rank_wf K.wf.code K.steps root K.root_mem
      (rootSpec abi p) K.root_spec () [abi.unit] s rfl hs
  exact ⟨r, s', hcall, hres⟩

end CertiLean.Source

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the `congr_simp`
lemmas below. -/
attribute [local simp] CertiLean.Source.rootSpec.congr_simp
