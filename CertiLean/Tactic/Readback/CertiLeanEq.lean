/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean

public import CertiLean.Source.EraseRC

import all CertiLean.Source.Readback

/-!
# `certilean_eq`: symbolic evaluation of recorded impure LCNF

`certilean_eq hP [ts,*]` proves goals of the form
`semCall (closedCall P.decls prim enter leave) f vs s = some (s', r)` for a program `P` accepted by
the guard (`hP : Guard.check P = true`): the RC-free impure LCNF recorded under
`certiLean.source.dropRC`, or the erasure `P.eraseRC` of a default-pipeline recording
(`Source.EraseRC`; the equations of `eraseRC`, which drop `inc`, `dec` and `del`, are in
`certileanEqSimps`). It resolves `f` to its declaration by kernel reduction of `find?`,
rewrites the call with `Program.semCall_body` and runs `simp only` with the equations of the
denotation (`denote_let`, `denote_cases`, `denote_jp`, `denote_jmp`, `denote_return`), the
primitive calls (`Program.semCall_prim` and one equation of `prim?` per modeled extern), the
frame lemmas below (the list `certileanEqSimps`), the extra terms `ts` and, in the form
`certilean_eq hP [ts,*] *`, the hypotheses of the context. It then splits on the first `decide` left
in a goal (`certilean_eq_cases`, through the `Decidable` instance), closes what `rfl` and `omega`
close, and leaves every other goal open as a residual.

For recursive functions, `certilean_eq_induct hP e generalizing xs [ts,*]` runs
`fun_induction e generalizing xs` (the functional induction principle of the source function),
applies each induction hypothesis to its premises when `omega` proves them (`certilean_eq_specialize`;
the premises are the small-`Nat` bounds such as `n < bound`), and runs `certilean_eq hP [ts,*] *` on
every case. For a mutual block, `certilean_eq_induct hP using f.mutual_induct [ts,*]` proves the
conjunction of the equations of all its functions with the mutual induction principle.

`Nat` arguments and results are the tagged values `.tagged n` with `n < bound` (`2^63`), the only
`Nat` values whose readback (`natOf?`) and allocation (`natResult?`) take the immediate branch:
`certilean_eq_omega` decides the test `n < bound` of these branches by `omega` from the bounds in the
context, and the big-number branch (an `mpz` object) is closed as contradictory. These are the
values that `Source.Claim.Represent.nat` and `Source.Claim.MemRep.nat` relate, and a claim at
Clight over these equations states its `Nat` inputs and results through them only: the heap
boundary relates an `mpz` object through its count word alone.

The frame lemmas are stated four times because `Model.rt.State` and `Runtime.State` (and the
value types) are the same type only up to unfolding `Runtime.model`, a plain definition under the
abbreviation `Model.rt`, which `simp`'s pattern matching does not see through.

`validate` is a Boolean test of a program at a list of inputs from the empty state, decided by
`decide`, and `validate_sound` turns it into closed runs (`closedCall`) at those inputs.

`partialCorrect_of_semCall` turns such an equation for every represented input of a program
accepted by the guard into partial correctness of `Source.Claim` (`PartialCorrect` of `sourceRun`);
`value_partialCorrect_of_semCall` is its instance for `Claim.valueSpec` (arguments `enc a`, an
injective result encoding `out`) and `uint32_partialCorrect_of_semCall` the one for
`Model.uint32Spec`. Without the guard, `returnsCorrectly_of_semCall` and its two instances give
the existential form `ReturnsCorrectly`. Neither is total correctness, which is about the executions of a
transition system (`Claim.StepSystem`); `sourceRun` is a big-step relation. Every statement here
is about a program run on `Model.rt`. For a default-pipeline program `P`, they apply to its
erasure `P.eraseRC`, and `Claim.PartialCorrect.ofEraseRC` and `Claim.ReturnsCorrectly.ofEraseRC`
(`Source.EraseRC`) move them to `P` itself run on `ghostRC Model.rt`, where `inc`, `dec` and `del`
keep the state. That is the source with reference counting treated as ghost. It is not composed with the bottom half, whose runtime counts
references: the missing link is that the Clight run of the default-pipeline output, with counted
`inc` and `dec`, refines the `ghostRC` source run on the returned value (counted reference-counting
steps in the bottom half and an erasure lemma relating them to `ghostRC`).
-/

@[expose] public section

namespace CertiLean.Source.Model

open Lean Lean.Compiler.LCNF CertiLean.Runtime Readback Claim

/-! ## Frame lemmas -/

section Frame

/-- Reading a written local (`Model.rt`, any state and value types). -/
theorem read_write (s : rt.State) (x y : FVarId) (v : rt.Value) :
    rt.read (rt.write s x v) y = if y.name = x.name then (some v : Option rt.Value) else rt.read s y :=
  CertiLean.Runtime.State.read_write s x y v

/-- `read_write` for a state of type `State`. -/
theorem read_write_state (s : State) (x y : FVarId) (v : rt.Value) :
    rt.read (rt.write s x v) y = if y.name = x.name then (some v : Option rt.Value) else rt.read s y :=
  CertiLean.Runtime.State.read_write s x y v

/-- `read_write` for a value of type `Value`. -/
theorem read_write_value (s : rt.State) (x y : FVarId) (v : Value) :
    rt.read (rt.write s x v) y = if y.name = x.name then (some v : Option rt.Value) else rt.read s y :=
  CertiLean.Runtime.State.read_write s x y v

/-- `read_write` for a state of type `State` and a value of type `Value`. -/
theorem read_write_state_value (s : State) (x y : FVarId) (v : Value) :
    rt.read (rt.write s x v) y = if y.name = x.name then (some v : Option rt.Value) else rt.read s y :=
  CertiLean.Runtime.State.read_write s x y v

/-- A fresh frame has no locals. -/
theorem read_enter (s : rt.State) (y : FVarId) : rt.read (enter s) y = none := rfl

/-- `read_enter` for a state of type `State`. -/
theorem read_enter_state (s : State) (y : FVarId) : rt.read (enter s) y = none := rfl

/-- Returning to the caller discards the writes of the callee frame. -/
theorem leave_write (s s₁ : rt.State) (x : FVarId) (v : rt.Value) :
    leave s (rt.write s₁ x v) = leave s s₁ := rfl

/-- `leave_write` for a state of type `State`. -/
theorem leave_write_state (s : rt.State) (s₁ : State) (x : FVarId) (v : rt.Value) :
    leave s (rt.write s₁ x v) = leave s s₁ := rfl

/-- `leave_write` for a value of type `Value`. -/
theorem leave_write_value (s s₁ : rt.State) (x : FVarId) (v : Value) :
    leave s (rt.write s₁ x v) = leave s s₁ := rfl

/-- `leave_write` for a state of type `State` and a value of type `Value`. -/
theorem leave_write_state_value (s : rt.State) (s₁ : State) (x : FVarId) (v : Value) :
    leave s (rt.write s₁ x v) = leave s s₁ := rfl

/-- Returning from a fresh frame of `s` gives `s`. -/
theorem leave_enter (s : rt.State) : leave s (enter s) = s := rfl

/-- The case tag of a scalar is `Scalar.caseTag?`. -/
theorem tag_scalar (c : Scalar) (s : rt.State) : rt.tag (.scalar c) s = c.caseTag? := rfl

/-- The case tag of a tagged scalar is its payload. -/
theorem tag_tagged (n : Nat) (s : rt.State) : rt.tag (.tagged n) s = some n := rfl

/-- Writing a local keeps the heap. -/
theorem heap_write (s : rt.State) (x : FVarId) (v : rt.Value) :
    State.heap (rt.write s x v) = State.heap s := rfl

/-- `heap_write` for a state of type `State`. -/
theorem heap_write_state (s : State) (x : FVarId) (v : rt.Value) :
    State.heap (rt.write s x v) = State.heap s := rfl

/-- `heap_write` for a value of type `Value`. -/
theorem heap_write_value (s : rt.State) (x : FVarId) (v : Value) :
    State.heap (rt.write s x v) = State.heap s := rfl

/-- `heap_write` for a state of type `State` and a value of type `Value`. -/
theorem heap_write_state_value (s : State) (x : FVarId) (v : Value) :
    State.heap (rt.write s x v) = State.heap s := rfl

/-- A fresh frame keeps the heap. -/
theorem heap_enter (s : rt.State) : State.heap (enter s) = State.heap s := rfl

/-- `heap_enter` for a state of type `State`. -/
theorem heap_enter_state (s : State) : State.heap (enter s) = State.heap s := rfl

/-- The case tag of a heap value is the header tag of its object. -/
theorem tag_heap (a : Nat) (s : rt.State) :
    rt.tag (.heap a) s = (State.heap s a).map (·.header.tag) := rfl

end Frame

/-! ## The primitive summaries, one equation per modeled extern

The `Nat` equations are stated for arguments of type `Model.rt.Value` and, primed, of type
`Value`. -/

section Prim

variable (s : rt.State)

/-- `prim?` on `Nat.add`. -/
theorem prim?_nat_add (va vb : rt.Value) : prim? ``Nat.add [va, vb] s =
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => (natResult? s (a + b) : rt.State × rt.Value) := by rfl

/-- `prim?_nat_add` for arguments of type `Value`. -/
theorem prim?_nat_add' (va vb : Value) : prim? ``Nat.add [va, vb] s =
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => (natResult? s (a + b) : rt.State × rt.Value) := by rfl

/-- `prim?` on `Nat.sub`. -/
theorem prim?_nat_sub (va vb : rt.Value) : prim? ``Nat.sub [va, vb] s =
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => (natResult? s (a - b) : rt.State × rt.Value) := by rfl

/-- `prim?_nat_sub` for arguments of type `Value`. -/
theorem prim?_nat_sub' (va vb : Value) : prim? ``Nat.sub [va, vb] s =
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => (natResult? s (a - b) : rt.State × rt.Value) := by rfl

/-- `prim?` on `Nat.mul`. -/
theorem prim?_nat_mul (va vb : rt.Value) : prim? ``Nat.mul [va, vb] s =
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => (natResult? s (a * b) : rt.State × rt.Value) := by rfl

/-- `prim?_nat_mul` for arguments of type `Value`. -/
theorem prim?_nat_mul' (va vb : Value) : prim? ``Nat.mul [va, vb] s =
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => (natResult? s (a * b) : rt.State × rt.Value) := by rfl

/-- `prim?` on `Nat.decEq`. -/
theorem prim?_nat_decEq (va vb : rt.Value) : prim? ``Nat.decEq [va, vb] s =
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => ((s, boolVal (decide (a = b))) : rt.State × rt.Value) := by rfl

/-- `prim?_nat_decEq` for arguments of type `Value`. -/
theorem prim?_nat_decEq' (va vb : Value) : prim? ``Nat.decEq [va, vb] s =
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => ((s, boolVal (decide (a = b))) : rt.State × rt.Value) := by rfl

/-- `prim?` on `Nat.decLt`. -/
theorem prim?_nat_decLt (va vb : rt.Value) : prim? ``Nat.decLt [va, vb] s =
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => ((s, boolVal (decide (a < b))) : rt.State × rt.Value) := by rfl

/-- `prim?_nat_decLt` for arguments of type `Value`. -/
theorem prim?_nat_decLt' (va vb : Value) : prim? ``Nat.decLt [va, vb] s =
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => ((s, boolVal (decide (a < b))) : rt.State × rt.Value) := by rfl

/-- `prim?` on `Nat.decLe`. -/
theorem prim?_nat_decLe (va vb : rt.Value) : prim? ``Nat.decLe [va, vb] s =
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => ((s, boolVal (decide (a ≤ b))) : rt.State × rt.Value) := by rfl

/-- `prim?_nat_decLe` for arguments of type `Value`. -/
theorem prim?_nat_decLe' (va vb : Value) : prim? ``Nat.decLe [va, vb] s =
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => ((s, boolVal (decide (a ≤ b))) : rt.State × rt.Value) := by rfl

set_option hygiene false in
/-- `prim_decEq name T ctor extern doc` declares, with the docstring `doc`, the `rfl` equation
`name s a b : prim? extern [.scalar (ctor a), .scalar (ctor b)] s = some (s, boolVal (decide (a =
b)))` of the header row of the decidable equality `extern` of the width `T`, whose scalars are
built by `ctor`, for `certileanEqSimps`. One row below per width with a `decEq` equation there. -/
local macro "prim_decEq " name:ident T:ident ctor:ident extern:term:max doc:str : command => do
  let doc := mkMarkdownDocCommentFrom doc doc.getString
  `($doc:docComment
    theorem $name (a b : $T) :
        prim? $extern [.scalar ($ctor a), .scalar ($ctor b)] s =
          (some (s, boolVal (decide (a = b))) : Option (rt.State × rt.Value)) := rfl)

prim_decEq prim?_uint8_decEq UInt8 Scalar.uint8 ``UInt8.decEq "`prim?` on `UInt8.decEq`."
prim_decEq prim?_uint32_decEq UInt32 Scalar.uint32 ``UInt32.decEq "`prim?` on `UInt32.decEq`."

/-! The equations of the two rows, at every state `s`. -/

example (a b : UInt8) : prim? ``UInt8.decEq [.scalar (.uint8 a), .scalar (.uint8 b)] s =
    (some (s, boolVal (decide (a = b))) : Option (rt.State × rt.Value)) := prim?_uint8_decEq s a b

example (a b : UInt32) : prim? ``UInt32.decEq [.scalar (.uint32 a), .scalar (.uint32 b)] s =
    (some (s, boolVal (decide (a = b))) : Option (rt.State × rt.Value)) := prim?_uint32_decEq s a b

/-- `prim?` on `UInt32.add`. -/
theorem prim?_uint32_add (a b : UInt32) :
    prim? ``UInt32.add [.scalar (.uint32 a), .scalar (.uint32 b)] s =
      (some (s, .scalar (.uint32 (a + b))) : Option (rt.State × rt.Value)) := rfl


/-- `prim?` on `UInt32.mul`. -/
theorem prim?_uint32_mul (a b : UInt32) :
    prim? ``UInt32.mul [.scalar (.uint32 a), .scalar (.uint32 b)] s =
      (some (s, .scalar (.uint32 (a * b))) : Option (rt.State × rt.Value)) := rfl


/-- `prim?` on `UInt32.decLt`. -/
theorem prim?_uint32_decLt (a b : UInt32) :
    prim? ``UInt32.decLt [.scalar (.uint32 a), .scalar (.uint32 b)] s =
      (some (s, boolVal (decide (a < b))) : Option (rt.State × rt.Value)) := rfl


end Prim

/-! ## The tactic -/

/-- `Option.bind_some` for a value of type `Value` at the type `Model.rt.Value`. -/
theorem bind_some_value {β : Type} (a : Value) (f : rt.Value → Option β) :
    @Option.bind rt.Value β (@some rt.Value a) f = f a := rfl

/-- `Option.map_some` for a value of type `Value` at the type `Model.rt.Value`. -/
theorem map_some_value {β : Type} (a : Value) (f : rt.Value → β) :
    @Option.map rt.Value β f (@some rt.Value a) = some (f a) := rfl

/-- `Prod.mk.injEq` for values of type `Value` at the type `Model.rt.Value`. -/
theorem prod_mk_eq_value (s s' : rt.State) (v v' : Value) :
    (@Prod.mk rt.State rt.Value s v = @Prod.mk rt.State rt.Value s' v') = (s = s' ∧ v = v') :=
  Prod.mk.injEq _ _ _ _

/-- `Value.scalar.injEq` at the type `Model.rt.Value`. -/
theorem scalar_eq_scalar (a b : Scalar) :
    (@Eq rt.Value (.scalar a) (.scalar b)) = (a = b) := Value.scalar.injEq _ _

/-- The lemmas and definitions `certilean_eq_step` simplifies with: the denotation equations, the
frame lemmas, the `prim?` equations of the modeled externs, the `Option`, `Prod` and
arithmetic facts that close the evaluated goals, and the equations of `eraseRC`. -/
meta def certileanEqSimps : Array Name := #[
    ``bindParams, ``List.toList_toArray, ``denote_let, ``denote_return, ``denote_cases,
    ``denote_jp, ``denote_jmp, ``evalLet?, ``evalArgs?, ``evalArg?, ``JoinDen.insert,
    ``JoinDen.empty, ``read_write, ``read_write_state, ``read_write_value,
    ``read_write_state_value, ``read_enter, ``read_enter_state, ``heap_write, ``heap_write_state,
    ``heap_write_value, ``heap_write_state_value, ``heap_enter, ``heap_enter_state, ``leave_write,
    ``leave_write_state, ``leave_write_value, ``leave_write_state_value, ``leave_enter,
    ``tag_scalar, ``tag_tagged, ``tag_heap, ``Scalar.caseTag?, ``boolVal, ``selectAlt?,
    ``findCtorBody?, ``findDefaultBody?, ``semSummaries_call, ``semSummaries_literal,
    ``prim?_nat_add, ``prim?_nat_add', ``prim?_nat_sub, ``prim?_nat_sub', ``prim?_nat_mul,
    ``prim?_nat_mul', ``prim?_nat_decEq, ``prim?_nat_decEq', ``prim?_nat_decLt, ``prim?_nat_decLt',
    ``prim?_nat_decLe, ``prim?_nat_decLe', ``prim?_uint8_decEq, ``prim?_uint32_add,
    ``prim?_uint32_mul, ``prim?_uint32_decEq, ``prim?_uint32_decLt, ``literal?, ``natOf?,
    ``natResult?, ``Option.bind_some, ``Option.map_some, ``Option.bind_none, ``Option.map_none,
    ``bind_some_value, ``map_some_value, ``Option.some.injEq, ``Prod.mk.injEq, ``prod_mk_eq_value,
    ``Value.scalar.injEq, ``scalar_eq_scalar, ``Scalar.uint32.injEq, ``eq_self_iff_true,
    ``true_and, ``and_true, ``Nat.add_one_ne_zero, ``Nat.add_sub_cancel, ``decide_true,
    ``decide_false, ``Nat.succ_eq_add_one, ``eraseRC, ``eraseRCFunDecl, ``eraseRCCases,
    ``eraseRCAlts, ``eraseRCAltList, ``eraseRCAlt]

open Lean Elab Tactic in
/-- One round of `certilean_eq`: `simp only` with `certileanEqSimps`, the primitive summaries of `hP`
(`Program.semCall_prim hP`), `ts` and, with `*`, the hypotheses of the context. -/
elab "certilean_eq_step " hP:term:max " [" ts:Lean.Parser.Tactic.simpLemma,* "]" ctx:(" *")? :
    tactic => do
  let mut args : Array (TSyntax [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma]) := #[]
  if ctx.isSome then
    args := args.push ⟨(← `(Lean.Parser.Tactic.simpStar| *)).raw⟩
  for n in certileanEqSimps do
    args := args.push ⟨(← `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)).raw⟩
  args := args.push ⟨(← `(Lean.Parser.Tactic.simpLemma| Program.semCall_prim $hP)).raw⟩
  args := args.push ⟨(← `(Lean.Parser.Tactic.simpLemma| ↓reduceIte)).raw⟩
  for t in ts.getElems do
    args := args.push ⟨t.raw⟩
  evalTactic (← `(tactic| simp (config := { decide := true }) only [$args,*]))

open Lean Elab Tactic Meta in
/-- `certilean_eq_cases` splits the main goal on the proposition `p` of the first `decide p`
(without loose bound variables) in it, using the `Decidable` instance of that `decide`: the two
goals have the hypothesis `certilean_eq_h : p` and `certilean_eq_h : ¬p`. -/
elab "certilean_eq_cases" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let some e := tgt.find? fun e => e.isAppOfArity ``Decidable.decide 2 && !e.hasLooseBVars
      | throwError "certilean_eq_cases: no `decide` in the goal"
    let (t, f) ← g.byCasesDec e.appFn!.appArg! e.appArg! `certilean_eq_h
    replaceMainGoal [t.mvarId, f.mvarId]

open Lean Elab Tactic Meta in
/-- `certilean_eq_omega` decides the conditions of the `if c then a else b` of the main goal (`c` a
proposition without loose bound variables) that `omega` proves or refutes from the context: for
each, it adds `certilean_eq_if : c` or `certilean_eq_if : ¬c` and simplifies the goal with it (for a
tagged `Nat`, the test `n < bound` of `natOf?` and `natResult?`). If no condition is decided,
`certilean_eq_omega *` rewrites with the hypotheses of the context, discharging their premises by
`omega` (an induction hypothesis `∀ x, p x → lhs x = rhs x` at the arguments of a recursive call).
It fails if nothing changes. -/
elab "certilean_eq_omega" ctx:(" *")? : tactic => do
  let g ← getMainGoal
  let conds ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let r ← IO.mkRef (#[] : Array Expr)
    tgt.forEach fun e => do
      if e.isAppOfArity ``ite 5 then
        let c := e.getArg! 1
        unless c.hasLooseBVars || c.hasMVar do
          r.modify fun cs => if cs.contains c then cs else cs.push c
    r.get
  let mut progress := false
  for c in conds do
    let some g := (← getUnsolvedGoals).head? | break
    let decided ← g.withContext do
      for p in [c, mkNot c] do
        let pf ← mkFreshExprMVar p
        -- No record: `omega` proves the condition, its negation or none of them.
        let ok ← try
            let gs ← Lean.Elab.Tactic.run pf.mvarId! (evalTactic (← `(tactic| omega)))
            pure gs.isEmpty
          catch _ => pure false
        if ok then return some (p, ← instantiateMVars pf)
      return none
    let some (p, pf) := decided | continue
    let g₁ ← g.assert `certilean_eq_if p pf
    let (_, g₂) ← g₁.intro1P
    replaceMainGoal [g₂]
    -- No record: the goal stays as it was without this rewriting.
    try
      evalTactic (← `(tactic| simp only [$(mkIdent `certilean_eq_if):ident]))
      progress := true
    catch _ => replaceMainGoal [g]
  unless progress do
    if ctx.isSome then
      evalTactic (← `(tactic| simp (disch := omega) only [*]))
    else
      throwError "certilean_eq_omega: no `if` condition decided by `omega`"

/-- `certilean_eq hP [ts,*]` proves `semCall (closedCall P.decls prim enter leave) f vs s = rhs`
for the program `P` with `hP : Guard.check P = true` by symbolic evaluation of the recorded body
of `f`: `find?` by kernel reduction, `Program.semCall_body`, `certilean_eq_step`, then case splits
on the decided propositions that are left (`certilean_eq_cases`, each branch simplified with its
hypothesis), `rfl`, `omega` on contradictory hypotheses, and `certilean_eq_omega` (the `if`s whose
condition `omega` decides, such as the small-`Nat` tests `n < bound` of `natOf?` and
`natResult?`). Pass the definition of the function in `ts`; `certilean_eq hP [ts,*] *` also
simplifies with the hypotheses of the context (for recursion: the instantiated induction
hypotheses, whose remaining premises `certilean_eq_omega` discharges by `omega`, and the bounds).
Goals it does not close stay open. -/
syntax "certilean_eq " term:max " [" Lean.Parser.Tactic.simpLemma,* "]" (" *")? : tactic

/-- `certilean_eq hP` is `certilean_eq hP []`, and `certilean_eq hP *` is `certilean_eq hP [] *`. -/
syntax "certilean_eq " term:max (" *")? : tactic

macro_rules
  | `(tactic| certilean_eq $hP [$ts,*] $[*%$c]?) => do
    let h := mkIdent `certilean_eq_h
    `(tactic| (
      refine Eq.trans (Program.semCall_body $hP (d := ?d) (body := ?body) (ps := ?ps) ?hf ?hv ?hps
        _ _) ?_
      case hf => exact rfl
      case hv => exact rfl
      case hps => exact rfl
      certilean_eq_step $hP [$ts,*] $[*%$c]?
      all_goals try (repeat' (first | rfl | (exfalso; omega) |
        (certilean_eq_cases <;> try certilean_eq_step $hP [$h:ident, $ts,*] $[*%$c]?) |
        (certilean_eq_omega $[*%$c]? <;> try certilean_eq_step $hP [$ts,*] $[*%$c]?)))))
  | `(tactic| certilean_eq $hP $[*%$c]?) => `(tactic| certilean_eq $hP [] $[*%$c]?)

open Lean Elab Tactic Meta in
/-- `specializeHyp fuel g fv`: while the hypothesis `fv : p → q` of `g` (`q` not depending on the
proof of `p`, `p` a proposition) has a premise `p` that `omega` proves from the context, adds
`certilean_eq_pre : p` and replaces the hypothesis by its application to that proof, at most `fuel`
times. -/
meta def specializeHyp : Nat → MVarId → FVarId → TacticM MVarId
  | 0, g, _ => pure g
  | fuel + 1, g, fv => g.withContext do
    let ldecl ← fv.getDecl
    let ty ← instantiateMVars ldecl.type
    let .forallE _ p q _ := ty | return g
    if q.hasLooseBVars then return g
    unless ← isProp p do return g
    let pf ← mkFreshExprMVar p
    -- No record: a premise that `omega` does not prove stays in the hypothesis.
    let ok ← try
        let gs ← Lean.Elab.Tactic.run pf.mvarId! (evalTactic (← `(tactic| omega)))
        pure gs.isEmpty
      catch _ => pure false
    unless ok do return g
    let pf ← instantiateMVars pf
    let g₁ ← g.assert `certilean_eq_pre p pf
    let (_, g₂) ← g₁.intro1P
    let g₃ ← g₂.assert ldecl.userName q (mkApp (mkFVar ldecl.fvarId) pf)
    let (fv', g₄) ← g₃.intro1P
    specializeHyp fuel (← g₄.tryClear ldecl.fvarId) fv'

open Lean Elab Tactic Meta in
/-- `certilean_eq_specialize`: for every hypothesis `ih : p₁ → … → pₖ → q` of the main goal (each
`pᵢ` a proposition, `q` not depending on their proofs) and each leading premise `pᵢ` that `omega`
proves from the context, adds `certilean_eq_pre : pᵢ` and replaces `ih` by `ih` applied to that
proof (`specializeHyp`, at most 16 premises per hypothesis). -/
elab "certilean_eq_specialize" : tactic => do
  let mut g ← getMainGoal
  let ids := (← g.getDecl).lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.fvarId
  for fv in ids do
    g ← specializeHyp 16 g fv
  replaceMainGoal [g]

/-- `certilean_eq_induct hP e generalizing xs [ts,*]` proves a `semCall` equation about a recursive
function by `fun_induction e generalizing xs` (the functional induction principle of the source
function applied in `e`, structural or well-founded), discharges the premises of the induction
hypotheses that `omega` proves (`certilean_eq_specialize`, for the small-`Nat` bound), and runs
`certilean_eq hP [ts,*] *` on each case. -/
syntax "certilean_eq_induct " term:max term:max (" generalizing" (ppSpace colGt ident)+)?
  " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

/-- `certilean_eq_induct hP using f.mutual_induct [ts,*]` proves the `semCall` equations of a mutual
block `f₁, …, fₖ` at once. The goal is the conclusion of `f.mutual_induct` with one motive per
function, in the order of the block: `(∀ xs₁, M₁ xs₁) ∧ … ∧ (∀ xsₖ, Mₖ xsₖ)`, where each `Mᵢ xsᵢ`
is a statement `p₁ → … → ∀ s, semCall (closedCall P.decls prim enter leave) fᵢ vs s = rhs` (the
premises `pⱼ` are, for example, the small-`Nat` bounds). It applies the principle, introduces the
variables and premises of each case, discharges the premises of the induction hypotheses that
`omega` proves (`certilean_eq_specialize`) and runs `certilean_eq hP [ts,*] *` on each case. -/
syntax "certilean_eq_induct " term:max " using " term:max " [" Lean.Parser.Tactic.simpLemma,* "]" :
  tactic

macro_rules
  | `(tactic| certilean_eq_induct $hP $e $[generalizing $xs*]? [$ts,*]) =>
    `(tactic| (fun_induction $e $[generalizing $xs*]? <;>
      (try simp only [Nat.succ_eq_add_one] at *) <;> certilean_eq_specialize <;>
      certilean_eq $hP [$ts,*] *))
  | `(tactic| certilean_eq_induct $hP using $e [$ts,*]) =>
    `(tactic| (apply $e <;> intros <;> (try simp only [Nat.succ_eq_add_one] at *) <;>
      certilean_eq_specialize <;> certilean_eq $hP [$ts,*] *))

/-! ## The claim -/

/-- **The existential form at the source, from the semantic summaries.** If, for every represented
input, the semantic summary of the call of `f` answers with a result that represents
`σ.meaning a` at a post-state that extends the heap and satisfies `Inv`, then from every
represented input some closed run of `f` ends in an outcome representing `σ.meaning a`. -/
theorem returnsCorrectly_of_semCall {P : Program} {f : Name} (σ : Spec rt)
    (covers : ∀ a, ∃ s vs, σ.args s a vs ∧ Inv s)
    (distinguishes : ∀ s b b' r, σ.res s b r → σ.res s b' r → b = b')
    (h : ∀ a s vs, σ.args s a vs → Inv s → ∃ s' r,
      semCall (closedCall P.decls prim enter leave) f vs s = some (s', r) ∧
        σ.res s' (σ.meaning a) r ∧ Grow s s' ∧ Inv s') :
    ReturnsCorrectly (sourceRun P f) (specInputs σ covers) (specOutputs σ distinguishes)
      σ.meaning := by
  intro a x ⟨hargs, hinv⟩
  obtain ⟨s', r, hcall, hres, hgrow, hinv'⟩ := h a x.state x.args hargs hinv
  refine ⟨(s', r), semCall_sound hcall, hres, hgrow, hinv', fun v => ?_⟩
  show State.locals s' v = State.locals x.state v
  rw [semCall_locals hcall]

/-- **Partial correctness at the source, from the semantic summaries.** If the guard accepts `P` and, for every
represented input, the semantic summary of the call of `f` answers with a result that represents
`σ.meaning a` at a post-state that extends the heap and satisfies `Inv`, then every closed run of
`f` from a represented input `a` ends in an outcome that represents `σ.meaning a`. -/
theorem partialCorrect_of_semCall {P : Program} (hP : Guard.check P = true) {f : Name} (σ : Spec rt)
    (covers : ∀ a, ∃ s vs, σ.args s a vs ∧ Inv s)
    (distinguishes : ∀ s b b' r, σ.res s b r → σ.res s b' r → b = b')
    (h : ∀ a s vs, σ.args s a vs → Inv s → ∃ s' r,
      semCall (closedCall P.decls prim enter leave) f vs s = some (s', r) ∧
        σ.res s' (σ.meaning a) r ∧ Grow s s' ∧ Inv s') :
    PartialCorrect (sourceRun P f) (specInputs σ covers) (specOutputs σ distinguishes)
      σ.meaning :=
  (returnsCorrectly_of_semCall σ covers distinguishes h).partialCorrect
    (sourceRun_outcomeUnique hP f)

/-- **The existential form at the source for an injective result encoding.** If the semantic
summary of `f` on the arguments `enc a` returns `out (g a)` and keeps every state, then from every
represented input some closed run of `f` returns `out (g a)`, with the representations of
`valueSpec enc out g`. -/
theorem value_returnsCorrectly_of_semCall {A B : Type} (enc : A → List Value) {out : B → Value}
    (inj : ∀ b b', out b = out b' → b = b') (g : A → B) {P : Program} {f : Name}
    (h : ∀ a (s : rt.State), semCall (closedCall P.decls prim enter leave) f (enc a) s =
      some (s, out (g a))) :
    ReturnsCorrectly (sourceRun P f)
      (specInputs (valueSpec enc out g) (valueSpec_covers enc out g))
      (specOutputs (valueSpec enc out g) (valueSpec_distinguishes enc inj g fun _ _ => True)) g :=
  returnsCorrectly_of_semCall _ _ _ fun a s _ ⟨hvs, _⟩ hinv =>
    ⟨s, _, hvs ▸ h a s, rfl, Grow.refl s, hinv⟩

/-- **Partial correctness at the source for an injective result encoding.** If the guard accepts `P` and the
semantic summary of `f` on the arguments `enc a` returns `out (g a)` and keeps every state, `f` is
partially correct for `g` with the representations of `valueSpec enc out g`. -/
theorem value_partialCorrect_of_semCall {P : Program} (hP : Guard.check P = true) {A B : Type}
    (enc : A → List Value) {out : B → Value} (inj : ∀ b b', out b = out b' → b = b') (g : A → B)
    {f : Name}
    (h : ∀ a (s : rt.State), semCall (closedCall P.decls prim enter leave) f (enc a) s =
      some (s, out (g a))) :
    PartialCorrect (sourceRun P f)
      (specInputs (valueSpec enc out g) (valueSpec_covers enc out g))
      (specOutputs (valueSpec enc out g) (valueSpec_distinguishes enc inj g fun _ _ => True)) g :=
  (value_returnsCorrectly_of_semCall enc inj g h).partialCorrect (sourceRun_outcomeUnique hP f)

/-- **The existential form at the source for a word function.** If the semantic summary of `f` on
the arguments `enc a` returns `g a` as a `UInt32` scalar and keeps every state, then from every
represented input some closed run of `f` returns it, with the representations of
`Model.uint32Spec enc g`. -/
theorem uint32_returnsCorrectly_of_semCall {A : Type} (enc : A → List Value) (g : A → UInt32)
    {P : Program} {f : Name}
    (h : ∀ a (s : rt.State), semCall (closedCall P.decls prim enter leave) f (enc a) s =
      some (s, .scalar (.uint32 (g a)))) :
    ReturnsCorrectly (sourceRun P f)
      (specInputs (uint32Spec enc g) (uint32Spec_covers enc g))
      (specOutputs (uint32Spec enc g) (uint32Spec_distinguishes enc g fun _ _ => True)) g :=
  value_returnsCorrectly_of_semCall (out := fun b => .scalar (.uint32 b)) enc
    (fun _ _ h => by cases h; rfl) g h

/-- **Partial correctness at the source for a word function.** If the guard accepts `P` and the semantic
summary of `f` on the arguments `enc a` returns `g a` as a `UInt32` scalar and keeps every state,
`f` is partially correct for `g` with the representations of `Model.uint32Spec enc g`
(`value_partialCorrect_of_semCall` for the encoding `.scalar (.uint32 b)`). -/
theorem uint32_partialCorrect_of_semCall {P : Program} (hP : Guard.check P = true) {A : Type}
    (enc : A → List Value) (g : A → UInt32) {f : Name}
    (h : ∀ a (s : rt.State), semCall (closedCall P.decls prim enter leave) f (enc a) s =
      some (s, .scalar (.uint32 (g a)))) :
    PartialCorrect (sourceRun P f)
      (specInputs (uint32Spec enc g) (uint32Spec_covers enc g))
      (specOutputs (uint32Spec enc g) (uint32Spec_distinguishes enc g fun _ _ => True)) g :=
  (uint32_returnsCorrectly_of_semCall enc g h).partialCorrect (sourceRun_outcomeUnique hP f)

/-! ## A kernel-checked validator -/

/-- `validate P f n enc out xs`: the guard accepts `P` and, for every `a` in `xs`, the closed
summaries of `P` at fuel `n` answer the call of `f` on `enc a` from the empty state with the value
`out a`. Meant to be closed by `decide`, whose proof the kernel checks by evaluation. -/
def validate {A : Type} (P : Program) (f : Name) (n : Nat) (enc : A → List Value)
    (out : A → Value) (xs : List A) : Bool :=
  Guard.check P && xs.all fun a =>
    match (closedSummaries P.decls summaries enter leave n).call f (enc a) State.empty with
    | some (_, v) => @decide (@Eq Value v (out a)) (instDecidableEqValue v (out a))
    | none => false

/-- **Soundness of `validate`.** If `validate P f n enc out xs` holds, then for every `a` in `xs`
the closed run of `f` in `P` from the empty state on `enc a` returns `out a`. -/
theorem validate_sound {A : Type} {P : Program} {f : Name} {n : Nat} {enc : A → List Value}
    {out : A → Value} {xs : List A} (h : validate P f n enc out xs = true) :
    ∀ a ∈ xs, ∃ s', closedCall P.decls prim enter leave f (enc a) State.empty s' (out a) := by
  simp only [validate, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hP, hall⟩ := h
  intro a ha
  have ha' := hall a ha
  split at ha'
  · next s' v hv =>
    have hv' : @Eq Value v (out a) := @of_decide_eq_true _ (instDecidableEqValue v (out a)) ha'
    subst hv'
    exact ⟨s', (Program.closedCall_iff_readback hP f (enc a) State.empty s' _).2 ⟨n, hv⟩⟩
  · cases ha'

/-- `validate_sound` for a list that contains every input. -/
theorem validate_sound_all {A : Type} {P : Program} {f : Name} {n : Nat} {enc : A → List Value}
    {out : A → Value} {xs : List A} (h : validate P f n enc out xs = true) (hxs : ∀ a, a ∈ xs) :
    ∀ a, ∃ s', closedCall P.decls prim enter leave f (enc a) State.empty s' (out a) :=
  fun a => validate_sound h a (hxs a)

/-- `validate_sound` at one input, in the form of the corpus checks (`Model.Certificate.topHalf` at
a corpus certificate): the closed run of `f` in `P` from the empty state on `vs` returns `r`. -/
theorem validate_root {P : Program} {f : Name} {n : Nat} {vs : List Value} {r : Value}
    (h : validate P f n (fun _ : Unit => vs) (fun _ => r) [()] = true) :
    ∃ r' s', closedCall P.decls prim enter leave f vs State.empty s' r' ∧ r' = r :=
  let ⟨s', hs'⟩ := validate_sound h () (List.mem_singleton.2 rfl)
  ⟨r, s', hs', rfl⟩

end CertiLean.Source.Model
