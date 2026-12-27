/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Model

/-!
# The final chain, with the bottom half abstract

The observation is read only through the exit status. A terminating behaviour carries the bits of
the 32-bit `int` that the operating-system `main` returns (CompCert's `Terminates t r`, `r : int`).

`ExitStatus` is that `int` for a result of the process entry point `main : IO α`, exactly as Lean
4.37's emitter computes it (`emitMainFn`, `Lean/Compiler/LCNF/EmitC.lean:1148-1158`): for an
`EST.Out.ok` result it is `lean_unbox_uint32(lean_io_result_get_value(res))` when `main : IO UInt32`
(`hasExitCode`) and `0` when `main : IO Unit`; for an `EST.Out.error` result it is `1`, returned
after `lean_io_result_show_error(res)`. `MainABI` says how such a result is represented;
`Model.mainAbi` is its instance on the concrete source model (`lean_io_result_mk_ok` and
`lean_io_result_mk_error` allocate a constructor with tag `0` or `1` and one object field,
lean.h:3320-3329).

`MainReturns` is the theorem requested from the bottom half: every closed run of `main`, called
with the erased world from the entry state `s₀`, whose result has exit status `code` gives a
terminating behaviour of the program `C` with exit code `code`.

`verifiedDecide` is stated on the concrete model: the certificate is a `Model.Certificate`, so the
frame, the primitives and the root ABI are `Model.frame`, `Model.prim` and `Model.abi`, and the
recorded program and its root are the certificate's. Its program's `main : IO UInt32` returns
`decideExitCode` of the root's Boolean (a premise about the source semantics of `main`); the
observation hypothesis says that every terminating behaviour of `C` exits with a status that is `0`
modulo `256` (Linux keeps the low 8 bits of `main`'s result). No tactic uses it: `certified_decide
+native` states its run about the x86-64 program (`CertiLean.Native.Exits` in the Asm package).
Neither `MainReturns` nor the observation is proved here.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

/-- Behaviours of a program. A terminating behaviour carries the bits of the 32-bit `int` that the
operating-system `main` returns. -/
inductive Behavior (Trace : Type) where
  | terminates (t : Trace) (code : UInt32)
  | diverges
  | goesWrong

variable {rt : RuntimeModel} {Prog Trace : Type} (Behaves : Prog → Behavior Trace → Prop)

/-- How the result of a process entry point `main : IO α` is represented in the state it returns
in: Lean 4.37 compiles `IO α` to `EST.Out`, with the constructors `ok` (the value) and `error`. -/
structure MainABI (rt : RuntimeModel) where
  /-- `ok s r v`: in `s`, `r` is an `EST.Out.ok` result holding `v`. -/
  ok : rt.State → rt.Value → rt.Value → Prop
  /-- `error s r`: in `s`, `r` is an `EST.Out.error` result. -/
  error : rt.State → rt.Value → Prop
  /-- The boxed `UInt32` `n`, as `lean_box_uint32` represents it. -/
  uint32 : UInt32 → rt.Value

/-- `ExitStatus abi hasExitCode s r code`: the operating-system `main` that Lean 4.37 emits returns
`code` when `main` returned `r` in `s`, where `hasExitCode` says that `main : IO UInt32` (otherwise
`main : IO Unit`). Its `else` branch is taken for every result with a nonzero tag; `error` covers
the `EST.Out.error` results. -/
inductive ExitStatus (abi : MainABI rt) : Bool → rt.State → rt.Value → UInt32 → Prop
  /-- `int ret = lean_unbox_uint32(lean_io_result_get_value(res)); … return ret;` -/
  | value {s : rt.State} {r : rt.Value} {n : UInt32} :
      abi.ok s r (abi.uint32 n) → ExitStatus abi true s r n
  /-- `int ret = 0; … return ret;` -/
  | unit {s : rt.State} {r v : rt.Value} : abi.ok s r v → ExitStatus abi false s r 0
  /-- `lean_io_result_show_error(res); lean_dec_ref(res); return 1;` -/
  | error {hasExitCode : Bool} {s : rt.State} {r : rt.Value} :
      abi.error s r → ExitStatus abi hasExitCode s r 1

/-- Every closed run of the process entry point `main` of `P`, called with the erased world from
`s₀`, whose result has exit status `code` (`ExitStatus abi hasExitCode`) terminates `C` with exit
code `code`. -/
def MainReturns (F : Frame rt) (prim : CallRel rt) (abi : MainABI rt) (P : List (Decl .impure))
    (main : Name) (hasExitCode : Bool) (s₀ : rt.State) (C : Prog) : Prop :=
  ∀ s' r code, closedCall P prim F.enter F.leave main [rt.erased] s₀ s' r →
    ExitStatus abi hasExitCode s' r code → ∃ t, Behaves C (.terminates t code)

/-- The representation of `main`'s result on the concrete source model: an `EST.Out.ok` or
`EST.Out.error` result is a heap constructor with tag `0` or `1` and one object field, as
`lean_io_result_mk_ok` and `lean_io_result_mk_error` allocate it (lean.h:3320-3329), and a boxed
`UInt32` is the tagged scalar of its value (`Runtime.BoxEvaluation.uint32`). -/
def Model.mainAbi : MainABI Model.rt where
  ok := fun (s : Runtime.State) (r v : Runtime.Value) =>
    ∃ address object, r = .heap address ∧ s.heap address = some object ∧
      object.header.tag = 0 ∧ object.payload = .constructor [v] [] []
  error := fun (s : Runtime.State) (r : Runtime.Value) =>
    ∃ address object e, r = .heap address ∧ s.heap address = some object ∧
      object.header.tag = 1 ∧ object.payload = .constructor [e] [] []
  uint32 n := .tagged n.toNat

/-- The exit code that the `main : IO UInt32` of a verified `decide` returns for the root's
Boolean: `0` for `true`, `2` for `false`. -/
def decideExitCode : Bool → UInt32
  | true => 0
  | false => 2

/-- A certificate on the concrete model for the root `root`, a process entry point `main` whose
closed run returns `decideExitCode` of the root's Boolean, the bottom half's `MainReturns` for
`main` at a valid entry state, and the observation that every terminating behaviour of `C` exits
with a status that is `0` modulo `256` prove `p`.

`calls`, `emit` and `obs` are assumptions: `calls` is the source semantics of
`main : IO UInt32 := pure (decideExitCode (root ()))`, `emit` is the theorem requested from the
bottom half and `obs` is the per-use observation of the compiled program. The certificate
contributes the closed run of the root that returns `boolVal (decide p)` (`Check.root_returns`). -/
theorem verifiedDecide {P : Program} {root : Decl .impure} {p : Prop} [Decidable p]
    (K : Model.Certificate P root p) (s₀ : Runtime.State) (hs : Model.Inv s₀) (C : Prog)
    (main : Name)
    (calls : ∀ b s r, closedCall P.decls Model.prim Model.enter Model.leave root.name
        [Model.abi.unit] s₀ s r → r = Model.abi.bool b →
      ∃ s' r', closedCall P.decls Model.prim Model.enter Model.leave main [Runtime.Value.erased]
        s₀ s' r' ∧ ExitStatus Model.mainAbi true s' r' (decideExitCode b))
    (emit : MainReturns Behaves Model.frame Model.prim Model.mainAbi P.decls main true s₀ C)
    (obs : ∀ t c, Behaves C (.terminates t c) → c.toNat % 256 = 0) : p := by
  obtain ⟨r, s', hcall, hr⟩ := K.check.root_returns s₀ hs
  obtain ⟨s'', r', hmain, hstatus⟩ := calls (decide p) s' r hcall hr
  obtain ⟨t, hb⟩ := emit s'' r' _ hmain hstatus
  have h0 := obs t _ hb
  cases h : decide p
  · rw [h] at h0; simp [decideExitCode] at h0
  · exact of_decide_eq_true h

end CertiLean.Source
