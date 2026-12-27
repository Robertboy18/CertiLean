/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Source.Header
import all CertiLean.Source.Extern
import all Init.Data.List.Basic
import all Init.Prelude
public import CertiLean.Source.Sx

/-!
# Negative results: why the interface pins what it pins

* `dup_not_det`: with two declarations of the same name the closed relation has two results, so
  `Program.WF` requires unique names.
* `clash_not_det`, `clashProgram_check`: a declaration named like a modeled extern
  (`UInt32.add`, with `prims = []`) gives the call `UInt32.add 1 1` the primitive result `2` and
  the body result `0`. A disjointness condition that excludes declaration names from `P.prims`
  only accepts it; `Program.WF` excludes them from the whole `primNames`, and the guard rejects
  the program.
* `v1_unsound`: the v1 interface, whose root obligation constrains only `meaning`, accepts a
  certificate and an observation for `False`.
* `v2_rejects`, `v2_rejects_check`: under the fixed root specification and `Model.abi`, the body
  that returns the runtime `true` has no run returning `boolVal false`, and its one-declaration
  program has no `Check False`.
* `negAbi_check`: a `Check False` for that same program under the injective, negated decoding
  `negAbi`. It is the regression test for pinning the ABI (`Model.Certificate`): a certificate
  that could choose the ABI would prove `False`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF CertiLean.Runtime

namespace CertiLean.Source.Negative
open Model

/-- `let r := (b : UInt8); return r`, with `r` the local `uniqFVarId 2`. -/
def retLit (b : UInt8) : Code .impure :=
  .let ⟨uniqFVarId 2, `r, .const ``UInt8 [], .lit (.uint8 b)⟩ (.return (uniqFVarId 2))

/-- A parameterless declaration `f` returning `b`. -/
def dupDecl (b : UInt8) : Decl .impure where
  name := `f
  levelParams := []
  type := .const ``UInt8 []
  params := #[]
  value := .code (retLit b)
  inlineAttr? := none

/-- Two declarations named `f`. -/
def dupP : List (Decl .impure) := [dupDecl 1, dupDecl 0]

/-- `retLit b` returns `b`. -/
theorem exec_retLit (R : CallRel rt) (b : UInt8) (s₀ : State) :
    Exec (withCall rt R) .empty s₀ (retLit b)
      (.returned (.scalar (.uint8 b)) (s₀.write (uniqFVarId 2) (.scalar (.uint8 b)))) :=
  .letStep (.literal .uint8) (.return (by exact read_write_same s₀ (uniqFVarId 2) _))

/-- Each duplicate declaration answers the closed call relation. -/
theorem closedCall_dupDecl (b : UInt8) (hb : dupDecl b ∈ dupP) (s : State) :
    closedCall dupP prim enter leave `f [] s
      (leave s ((enter s).write (uniqFVarId 2) (.scalar (.uint8 b)))) (.scalar (.uint8 b)) :=
  closedCall_body (d := dupDecl b) hb rfl rfl (exec_retLit _ b _)

/-- Without unique declaration names the closed program is not deterministic. -/
theorem dup_not_det :
    ¬ ∀ s s₁ s₂ r₁ r₂, closedCall dupP prim enter leave `f [] s s₁ r₁ →
        closedCall dupP prim enter leave `f [] s s₂ r₂ → r₁ = r₂ := by
  intro h
  have := h State.empty _ _ _ _ (closedCall_dupDecl 1 (by simp [dupP]) _)
    (closedCall_dupDecl 0 (by simp [dupP]) _)
  have h' : (Value.scalar (.uint8 1) : Value) = Value.scalar (.uint8 0) := this
  exact absurd h' (by decide)

/-- A declaration named `UInt32.add`, with two `UInt32` parameters (the locals `uniqFVarId 3` and
`uniqFVarId 4`), returning the literal `0` through the local `uniqFVarId 5`. -/
def clashDecl : Decl .impure where
  name := ``UInt32.add
  levelParams := []
  type := .const ``UInt32 []
  params := #[⟨uniqFVarId 3, `a, .const ``UInt32 [], false⟩,
    ⟨uniqFVarId 4, `b, .const ``UInt32 [], false⟩]
  value := .code (.let ⟨uniqFVarId 5, `r, .const ``UInt32 [], .lit (.uint32 0)⟩ (.return (uniqFVarId 5)))
  inlineAttr? := none

/-- The one-declaration program of `clashDecl`, with no externs listed. -/
def clashProgram : Program := ⟨[clashDecl], []⟩

/-- The guard rejects `clashProgram`: its declaration is named like a modeled extern. -/
theorem clashProgram_check : Guard.check clashProgram = false := by decide

/-- Without the `primNames` condition of `Program.WF`, the closed program is not deterministic:
`UInt32.add 1 1` returns `2` as a primitive and `0` as the body of `clashDecl`. -/
theorem clash_not_det :
    ¬ ∀ s s₁ s₂ r₁ r₂,
      closedCall clashProgram.decls prim enter leave ``UInt32.add
        [.scalar (.uint32 1), .scalar (.uint32 1)] s s₁ r₁ →
      closedCall clashProgram.decls prim enter leave ``UInt32.add
        [.scalar (.uint32 1), .scalar (.uint32 1)] s s₂ r₂ → r₁ = r₂ := by
  intro h
  have hprim : closedCall clashProgram.decls prim enter leave ``UInt32.add
      [.scalar (.uint32 1), .scalar (.uint32 1)] State.empty State.empty
      (.scalar (.uint32 (1 + 1))) := closedCall_prim (Prim.row rfl)
  let s₀ := ((enter State.empty).write (uniqFVarId 3) (.scalar (.uint32 1))).write (uniqFVarId 4)
    (.scalar (.uint32 1))
  have hbody : closedCall clashProgram.decls prim enter leave clashDecl.name
      [.scalar (.uint32 1), .scalar (.uint32 1)] State.empty
      (leave State.empty (s₀.write (uniqFVarId 5) (.scalar (.uint32 0)))) (.scalar (.uint32 0)) :=
    closedCall_body (d := clashDecl) (by simp [clashProgram]) rfl (s₀ := s₀) rfl
      (.letStep (.literal .uint32) (.return (by exact read_write_same s₀ (uniqFVarId 5) _)))
  have h' : (Value.scalar (.uint32 (1 + 1)) : Value) = Value.scalar (.uint32 0) :=
    h State.empty _ _ _ _ hprim hbody
  exact absurd h' (by decide)

/-- The v1 root obligation: `root_spec` constrains only `meaning`; `res` is free. -/
structure V1Check (p : Prop) [Decidable p] where
  body : Code .impure
  meaning : Unit → Bool
  res : State → Bool → Value → Prop
  step : ∃ r s', Exec rt .empty State.empty body (.returned r s') ∧ res s' (meaning ()) r
  root_spec : meaning = fun _ => decide p

/-- The v1 observation: the root returned the runtime `true`. -/
def V1Obs {p : Prop} [Decidable p] (K : V1Check p) : Prop :=
  ∃ s', Exec rt .empty State.empty K.body (.returned (boolVal true) s')

/-- The v1 interface admits a certificate and an observation for `False`. -/
theorem v1_unsound : ¬ ∀ (p : Prop) [Decidable p] (K : V1Check p), V1Obs K → p := by
  intro h
  exact h False ⟨retLit 1, fun _ => false, fun _ _ _ => True,
    ⟨_, _, exec_retLit _ 1 State.empty, trivial⟩, rfl⟩ ⟨_, exec_retLit _ 1 State.empty⟩

/-- Inversion of a terminating `let`. -/
theorem exec_let_inv {rt : RuntimeModel} {J : JoinEnv} {s : rt.State} {d : LetDecl .impure}
    {k : Code .impure} {res : ExecResult rt} (h : Exec rt J s (.let d k) res) :
    ∃ s' v, EvalLet rt s d.type d.value s' v ∧ Exec rt J (rt.write s' d.fvarId v) k res :=
  (Exec.let_iff _ _ _ _ _ _).1 h

/-- Every run of `retLit 1` returns a value other than `boolVal false`. -/
theorem v2_rejects (R : CallRel rt) (s₀ : State) (r : Value) (s' : State)
    (h : Exec (withCall rt R) .empty s₀ (retLit 1) (.returned r s')) : r ≠ boolVal false := by
  obtain ⟨s'', v, hv, hk⟩ := exec_let_inv h
  have hl : LiteralEvaluation RuntimeLimits.lean64 (.uint8 1) s₀ s'' v :=
    EvalLet.literal_inv hv
  cases hl
  obtain ⟨v', hr, he⟩ := (Exec.return_iff _ _ _ _ _).mp hk
  have hr' : (s₀.write (uniqFVarId 2) (.scalar (.uint8 1))).read (uniqFVarId 2) = some v' := hr
  rw [read_write_same] at hr'
  cases hr'
  cases he
  simp [boolVal]

/-- A root `fun (_ : Unit) => true` with parameter `uniqFVarId 1`, compiled as `retLit 1`. -/
def retDecl : Decl .impure where
  name := `root
  levelParams := []
  type := .const ``UInt8 []
  params := #[⟨uniqFVarId 1, `u, .const ``Unit [], false⟩]
  value := .code (retLit 1)
  inlineAttr? := none

/-- The one-declaration program of `retDecl`. -/
def retProgram : Program := ⟨[retDecl], []⟩

/-- The guard accepts `retProgram`. -/
theorem retProgram_guard : Guard.check retProgram = true := by decide

/-- An injective decoding that reads the runtime `true` as `false`. -/
def negAbi : RootABI rt where
  unit := .tagged 0
  bool b := boolVal (!b)
  bool_inj b b' h := by have := boolVal_inj h; cases b <;> cases b' <;> simp_all

/-- The root specification under `negAbi`, for every name. -/
def negSpecs : Specs frame where
  spec _ := rootSpec negAbi False
  res_grow _ _ _ _ _ _ h := h

/-- `retDecl` meets its spec in `negSpecs`. -/
theorem step_retDecl : Step negSpecs [retDecl] prim (fun _ _ => False) retDecl := by
  intro body hval a vs s hargs hinv R _ _
  simp only [retDecl, DeclValue.code.injEq] at hval
  subst hval
  have hvs : vs = [Value.tagged 0] := hargs
  subst hvs
  refine ⟨(enter s).write (uniqFVarId 1) (.tagged 0), rfl, ?_⟩
  refine ⟨_, _, exec_retLit R 1 _, ?_, Grow.write _ _ _, hinv⟩
  show Value.scalar (.uint8 1) = boolVal (!decide False)
  rfl

/-- A `Check False` under the negated decoding: a free ABI would be unsound. -/
def negAbi_check : Check frame prim negAbi retProgram retDecl False where
  guard := retProgram_guard
  root_mem := by simp [retProgram]
  root_sig := ⟨rfl, rfl⟩
  S := negSpecs
  root_spec := rfl
  rank := fun _ _ => False
  rank_wf := ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩
  steps := by intro d hd; simp [retProgram] at hd; subst hd; exact step_retDecl

/-- With `Model.abi`, the program of `retDecl` has no `Check False`. -/
theorem v2_rejects_check (K : Check frame prim abi retProgram retDecl False) : False := by
  obtain ⟨r, s', hcall, hr⟩ := K.root_returns State.empty inv_empty
  have key : ∀ f vs s s' r, closedCall retProgram.decls prim enter leave f vs s s' r →
      f = `root → r ≠ boolVal false := by
    intro f vs s s' r h
    refine h (fun f _ _ _ r => f = `root → r ≠ boolVal false) ?_ ?_
    · intro f vs s s' r hp hf
      subst hf
      exact absurd (Prim.mem_primNames hp) (by decide)
    · intro d hd body hval vs s s₀ r s₁ _ he _
      simp [retProgram] at hd; subst hd
      simp only [retDecl, DeclValue.code.injEq] at hval; subst hval
      exact v2_rejects _ _ _ _ he
  exact key _ _ _ _ _ hcall rfl hr

end CertiLean.Source.Negative
