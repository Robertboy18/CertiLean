/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Claim.Fresh
import CertiLean.Source.ClaimExternal
import CertiLean.Simulation.Dispatcher
import CertiLean.Tactic.Axioms
import CertiLeanExamples.Source.Negative
import CertiLeanExamples.Source.Corpus.Arith
import CertiLeanExamples.Source.Corpus.IsEven
import CertiLeanExamples.Source.Corpus.EvenM
import CertiLeanExamples.Source.Corpus.JpEx
import CertiLeanExamples.Source.Corpus.Pow3

section

/-!
# Fresh heap results: the total correctness route and the string layout

Uses of `CertiLean/Simulation/Claim/Fresh.lean`:

* for every layout `M`, `MemRep.freshOutputs M` are outputs of the total correctness route
  `totalCorrect_of_externalCallsClosed_memory`: its premise `continuation` holds by `id`, so a
  run whose result is a fresh object gives total correctness with that result relation;
* for every string `text` that fits and every memory, the literal memory of
  `exists_literalStringArgumentMemory` and the model `stringAllocationMemory` of
  `lean_mk_string_unchecked` on it give a fresh string `text`, and after the release of its block
  by `Memory.State.mallocFree` the same pointer is not a fresh result
  (`stringAllocationMemory_mallocFree`);
* the instance `"hi"` from `Memory.empty`;
* NON-VACUITY of `StringRuntimeLayer.fresh_of_externalCall`: the interface without external
  calls (`Runtime.Interface.empty`) has no `lean_mk_string_unchecked` call, and from
  `Memory.empty` the literal `"hi"` gives a call of `lean_mk_string_unchecked` in
  `StringRuntimeLayer.extend Runtime.Interface.empty`, whose result is a fresh string.

No goal of the toolchain corpus is proved here: the string runtime layer on the routes constrains
a string call only by `ObjectAllocationMemory` (see the module documentation of `Fresh.lean`).
-/

namespace CertiLeanTest.Source.Fresh

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim

/-- For every layout `M`, the outputs `MemRep.freshOutputs M` are those of the total correctness route
`totalCorrect_of_externalCallsClosed_memory`, with its premise `continuation` by `id`. -/
example {A B : Type} {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    {function : Clight.Function} (hfunction : S function)
    {I : Inputs A (ClightCall program runtime)}
    (stop : ∀ a x, I.Rep a x → I.Rep a { x with continuation := .stop })
    (M : MemRep B) {f : A → B}
    (h : ReturnsCorrectly (clightMemoryRun program runtime function) I
      (M.freshOutputs program runtime) f) :
    TotalCorrect (clightMemorySystem program runtime function) (I.atCalls stop)
      (M.freshOutputs program runtime) f :=
  totalCorrect_of_externalCallsClosed_memory closed functional hfunction stop
    (fun _ _ _ fresh => fresh) h

/-- For every string `text` that fits and every memory, a literal memory and the memory after
`stringAllocationMemory` on it hold a fresh string `text` at the next block of the literal
memory, and after `Memory.State.mallocFree` of that block the pointer is not a fresh result. -/
example (memory : Memory.State) (text : String)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ literal finalMemory,
      stringRep.Fresh literal finalMemory text (.pointer literal.nextBlock Offset.zero) ∧
      ∀ released, finalMemory.mallocFree literal.nextBlock = some released →
        ¬ stringRep.Fresh literal released text (.pointer literal.nextBlock Offset.zero) := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory text
  obtain ⟨block, finalMemory, -, allocated, fresh⟩ :=
    stringAllocationMemory_fresh argumentMemory fits
  exact ⟨literal, finalMemory, fresh, fun _ free =>
    stringAllocationMemory_mallocFree allocated free⟩

/-- The instance `"hi"` from `Memory.empty`. -/
example : ∃ literal finalMemory,
    stringRep.Fresh literal finalMemory "hi" (.pointer literal.nextBlock Offset.zero) :=
  exists_stringFresh Memory.empty "hi" (by decide)

/-- The interface without external calls has no `lean_mk_string_unchecked` call. -/
example : StringRuntimeLayer.Layer Runtime.Interface.empty := ⟨fun _ call => call⟩

/-- From `Memory.empty`, the literal `"hi"` gives a call of `lean_mk_string_unchecked` in the string
model layer over `Runtime.Interface.empty` (both premises of
`StringRuntimeLayer.fresh_of_externalCall` hold), and its result is a fresh string. -/
example : ∃ literal finalMemory block,
    (StringRuntimeLayer.extend Runtime.Interface.empty).externalCall
      (LiteralCallExecution.stringExternal LP64ClightContext.context)
      [.pointer block Offset.zero, .long (UInt64.ofNat 2), .long (UInt64.ofNat 2)] literal ()
      (.pointer literal.nextBlock Offset.zero) finalMemory ∧
    ∃ text, stringRep.Fresh literal finalMemory text (.pointer literal.nextBlock Offset.zero) := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory Memory.empty "hi"
  obtain ⟨block, finalMemory, pointer_eq, allocated, -⟩ :=
    stringAllocationMemory_fresh argumentMemory (by decide)
  rw [pointer_eq] at argumentMemory
  have call : (StringRuntimeLayer.extend Runtime.Interface.empty).externalCall
      (LiteralCallExecution.stringExternal LP64ClightContext.context)
      [.pointer block Offset.zero, .long (UInt64.ofNat 2), .long (UInt64.ofNat 2)] literal ()
      (.pointer literal.nextBlock Offset.zero) finalMemory :=
    Or.inr (.string argumentMemory ⟨rfl, rfl⟩ allocated)
  exact ⟨literal, finalMemory, block, call,
    StringRuntimeLayer.fresh_of_externalCall ⟨fun _ call => call⟩ call⟩

/-- info: #assert_axioms: checked 15, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms MemRep.Fresh MemRep.Fresh.readable MemRep.Fresh.not_free
  MemRep.Fresh.not_mallocFree MemRep.freshOutputs stringRep stringAllocationMemory_fresh
  stringAllocationMemory_sizeWord stringAllocationMemory_mallocFree
  exists_literalStringArgumentMemory exists_stringFresh StringRuntimeLayer.Call
  StringRuntimeLayer.Call.string StringRuntimeLayer.extend
  StringRuntimeLayer.fresh_of_externalCall

end CertiLeanTest.Source.Fresh

end

section

/-!
# Tests for the top-half guard and the pinned certificates

The guard is kernel-evaluable (`by decide`), rejects duplicate names, externs outside the primNames
and declarations named like a modeled extern, reads the bodies of join points, rejects a join point
whose body jumps to itself and a jump to an unbound join point, and accepts the recorded corpus
programs. The pinned-ABI regression (`negAbi_check`) is a `Check` against a different ABI, and
`v2_rejects_check` refutes the same proposition at the pinned ABI. The top half of each corpus
certificate (`Model.Certificate.topHalf` at it) is an example: a closed run of the recorded root
on `lean_box(0)` from the empty state that returns `boolVal (decide p)`.
-/

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Source

namespace CertiLeanTest.Source

/-- Duplicate declaration names are rejected. -/
example : Guard.check ⟨[Negative.retDecl, Negative.retDecl], []⟩ = false := by decide

/-- A primitive outside `Source.primNames` is rejected. -/
example : Guard.check ⟨[Negative.retDecl], [``Nat.pow]⟩ = false := by decide

/-- A declaration named like a modeled extern is rejected, even when `prims` is empty. -/
example : Guard.check Negative.clashProgram = false := by decide

/-- The same declaration under a name outside `Source.primNames` is accepted: the rejection above
comes from the name alone. -/
example : Guard.check ⟨[{ Negative.clashDecl with name := `addLike }], []⟩ = true := by decide

/-- A declaration named like an extern that the program lists is rejected. -/
example : Guard.check ⟨[Negative.clashDecl], [``UInt32.add]⟩ = false := by decide

/-- The recorded `jpEx 7 = 3` program, whose `Nat.mul` calls occur only in the body of its join
point, is rejected when `Nat.mul` is not among its externs: the guard reads join-point bodies. -/
example : Guard.check ⟨Corpus.JpExCheck.programJpEx7.decls,
    [``Nat.add, ``Nat.sub, ``Nat.decLt, ``Nat.decEq]⟩ = false := by decide

/-- With `Nat.mul` among its externs the same program passes the guard. -/
example : Guard.check Corpus.JpExCheck.programJpEx7 = true := Corpus.JpExCheck.programJpEx7_guard

/-- A one-declaration program whose body binds the join point `_uniq.2` with parameter `_uniq.3`
and body `jpBody`, then jumps to it with the parameter `_uniq.1`. -/
def jpProgram (jpBody : Code .impure) : Program :=
  ⟨[{ name := `jpRoot
      levelParams := []
      type := .const ``UInt8 []
      params := #[⟨uniqFVarId 1, `u, .const ``UInt8 [], false⟩]
      value := .code (.jp
        (.mk (uniqFVarId 2) `jp #[⟨uniqFVarId 3, `y, .const ``UInt8 [], false⟩] (.const ``UInt8 [])
          jpBody)
        (.jmp (uniqFVarId 2) #[.fvar (uniqFVarId 1)]))
      inlineAttr? := none }], []⟩

/-- A join point whose body jumps to itself is rejected (`JoinScoped`). -/
example : Guard.check (jpProgram (.jmp (uniqFVarId 2) #[.fvar (uniqFVarId 3)])) = false := by decide

/-- The same join point with a body that returns its parameter is accepted: the rejection above
comes from the self-jump alone. -/
example : Guard.check (jpProgram (.return (uniqFVarId 3))) = true := by decide

/-- A jump to a join point that no enclosing `jp` binds is rejected. -/
example : Guard.check ⟨[{ Negative.retDecl with value := .code (.jmp (uniqFVarId 9) #[]) }], []⟩ =
    false := by decide

/-- The recorded `isEven 10` program passes the guard. -/
example : Guard.check Corpus.IsEvenCheck.program10 = true := Corpus.IsEvenCheck.program10_guard

/-- A program that passes the guard is well formed and in the fragment. -/
example : Corpus.IsEvenCheck.program10.WF ∧ Corpus.IsEvenCheck.program10.InFragment :=
  Guard.check_sound Corpus.IsEvenCheck.program10_guard

/-- The regression test of the pinned ABI: a check of `False` exists at a different ABI. -/
example : Check Model.frame Model.prim Negative.negAbi Negative.retProgram Negative.retDecl False :=
  Negative.negAbi_check

/-- At the pinned ABI no check of `False` exists for `retProgram`. -/
example (K : Check Model.frame Model.prim Model.abi Negative.retProgram Negative.retDecl False) :
    False :=
  Negative.v2_rejects_check K

/-- The top half for `isEven 10`: the compiled root returns `decide (isEven 10 = true)`. -/
example : ∃ r s', closedCall Corpus.IsEvenCheck.program10.decls Model.prim Model.enter
    Model.leave Corpus.rootIsEven10.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.isEven 10 = true)) :=
  Corpus.IsEvenCheck.certificate10.topHalf

/-- The top half for `isEven 7` returns `false`: a certificate of a false proposition is a
translation certificate, not a proof of it. -/
example : ∃ r s', closedCall Corpus.IsEvenCheck.program7.decls Model.prim Model.enter Model.leave
    Corpus.rootIsEven7.impure.name [.tagged 0] Runtime.State.empty s' r ∧ r = Model.boolVal false :=
  Corpus.IsEvenCheck.certificate7.topHalf

/-- The top half for `count 10`: the compiled root returns `decide (count 10 = 10)`. -/
example : ∃ r s', closedCall Corpus.ArithCheck.programCount10.decls Model.prim Model.enter
    Model.leave Corpus.rootCount10.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.count 10 = 10)) :=
  Corpus.ArithCheck.certificateCount10.topHalf

/-- The top half for `count 0`: the compiled root returns `decide (count 0 = 0)`. -/
example : ∃ r s', closedCall Corpus.ArithCheck.programCount0.decls Model.prim Model.enter
    Model.leave Corpus.rootCount0.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.count 0 = 0)) :=
  Corpus.ArithCheck.certificateCount0.topHalf

/-- The top half for `sumTo 100`: the compiled root returns `decide (sumTo 100 = 5050)`. -/
example : ∃ r s', closedCall Corpus.ArithCheck.programSumTo100.decls Model.prim Model.enter
    Model.leave Corpus.rootSumTo100.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.sumTo 100 = 5050)) :=
  Corpus.ArithCheck.certificateSumTo100.topHalf

/-- The top half for the bounds of `count 3`: the compiled root returns
`decide (2 ≤ count 3 ∧ count 3 < 5)`. -/
example : ∃ r s', closedCall Corpus.ArithCheck.programCountBounds.decls Model.prim Model.enter
    Model.leave Corpus.rootCountBounds.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (2 ≤ Corpus.count 3 ∧ Corpus.count 3 < 5)) :=
  Corpus.ArithCheck.certificateCountBounds.topHalf

/-- The top half for `subOne (addOne (2 ^ 64))`: the compiled root, whose literal
`18446744073709551616` is evaluated by the MPZ rule, returns
`decide (subOne (addOne (2 ^ 64)) = 2 ^ 64)`. -/
example : ∃ r s', closedCall Corpus.ArithCheck.programSubOneAddOne.decls Model.prim Model.enter
    Model.leave Corpus.rootSubOneAddOne.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.subOne (Corpus.addOne (2 ^ 64)) = 2 ^ 64)) :=
  Corpus.ArithCheck.certificateSubOneAddOne.topHalf

/-- The top half for the mutually recursive `evenM 7`: the compiled root returns
`decide (evenM 7 = false)`. -/
example : ∃ r s', closedCall Corpus.EvenMCheck.programEvenM7.decls Model.prim Model.enter
    Model.leave Corpus.rootEvenM7.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.evenM 7 = false)) :=
  Corpus.EvenMCheck.certificateEvenM7.topHalf

/-- The top half for `jpEx 7`, through a join point: the compiled root returns
`decide (jpEx 7 = 3)`. -/
example : ∃ r s', closedCall Corpus.JpExCheck.programJpEx7.decls Model.prim Model.enter
    Model.leave Corpus.rootJpEx7.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.jpEx 7 = 3)) :=
  Corpus.JpExCheck.certificateJpEx7.topHalf

/-- The top half for `pow3 5`: the compiled root returns `decide (pow3 5 = 243)`. -/
example : ∃ r s', closedCall Corpus.Pow3Check.programPow3.decls Model.prim Model.enter
    Model.leave Corpus.rootPow3.impure.name [.tagged 0] Runtime.State.empty s' r ∧
      r = Model.boolVal (decide (Corpus.pow3 5 = 243)) :=
  Corpus.Pow3Check.certificatePow3.topHalf

/-- A guard-accepted corpus program satisfies the fragment predicate. -/
example : Corpus.ArithCheck.programCount10.InFragment :=
  (Guard.check_sound Corpus.ArithCheck.programCount10_guard).2

end CertiLeanTest.Source

end

section

/-!
# Mutation tests for the step proof of `pow3`

`base` rebuilds the recorded impure body of `pow3` from its parts (`base_eq` checks it against
the recording by `rfl`), and each mutation edits one part. `pow3_script` is the proof script of
`Pow3Check.step_pow3`; it proves the step of `base` (the control) and fails on each mutation:

* `mutLit`: the live literal `3` of the `else` alternative becomes `2`;
* `mutSwap`: the bodies of the two alternatives of the `cases` are exchanged;
* `mutSub`: the arguments of `Nat.sub` are swapped;
* `mutSelf`: the recursive call gets the caller's own argument `x`, not `x - 1` (the script
  fails on the argument; answering the call at the caller's own key fails on the rank, which is
  irreflexive);
* `mutDrop`: the live recursive call is dropped.
-/

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime CertiLean.Source
  CertiLean.Source.Model CertiLean.Source.Corpus CertiLean.Source.Corpus.Pow3Check

open CertiLean renaming uniqFVarId → u

namespace CertiLeanTest.Source.Mutation

/-- `_x.6 := UInt32.mul _x.4 _x.5; return _x.6`. -/
noncomputable def mul : Code .impure :=
  .let
    { fvarId := u 9, binderName := .num `_x 6, type := .const `UInt32 [],
      value := .fap ``UInt32.mul #[.fvar (u 7), .fvar (u 8)] }
    (.return (u 9))

/-- The recursive call `pow3 arg`, then `mul`. -/
noncomputable def callThenMul (arg : FVarId) : Code .impure :=
  .let
    { fvarId := u 8, binderName := .num `_x 5, type := .const `UInt32 [],
      value := .fap ``pow3 #[.fvar arg] }
    mul

/-- The `then` alternative: the `UInt32` literal `1`. -/
noncomputable def thenBody : Code .impure :=
  .let
    { fvarId := u 4, binderName := .num `_x 2, type := .const `UInt32 [],
      value := .lit (.uint32 1) }
    (.return (u 4))

/-- The `else` alternative: `Nat.sub` on `sub`, the `UInt32` literal `k`, then `tail`. -/
noncomputable def elseBody (sub : Array (Arg .impure)) (k : UInt32) (tail : Code .impure) :
    Code .impure :=
  .let
    { fvarId := u 5, binderName := `one, type := .const `tagged [], value := .lit (.nat 1) }
    (.let
      { fvarId := u 6, binderName := .num `n 3, type := .const `tobj [],
        value := .fap ``Nat.sub sub }
      (.let
        { fvarId := u 7, binderName := .num `_x 4, type := .const `UInt32 [],
          value := .lit (.uint32 k) }
        tail))

/-- The body of `pow3` with the alternatives `t` (for `true`) and `e` (for `false`). -/
noncomputable def code (t e : Code .impure) : Code .impure :=
  .let
    { fvarId := u 2, binderName := `zero, type := .const `tagged [], value := .lit (.nat 0) }
    (.let
      { fvarId := u 3, binderName := `isZero, type := .const `UInt8 [],
        value := .fap ``Nat.decEq #[.fvar (u 1), .fvar (u 2)] }
      (.cases (.mk `UInt8 (.const `UInt32 []) (u 3)
        #[.ctorAlt { name := `Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } t,
          .ctorAlt { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } e])))

/-- The declaration `pow3` with the body `c`. -/
noncomputable def decl (c : Code .impure) : Decl .impure :=
  { pow3.impure with value := .code c }

/-- The arguments of `Nat.sub` in the recording: `x - 1`. -/
abbrev subArgs : Array (Arg .impure) := #[.fvar (u 1), .fvar (u 5)]

/-- The recorded body, rebuilt. -/
noncomputable def base : Decl .impure :=
  decl (code thenBody (elseBody subArgs 3 (callThenMul (u 6))))

/-- The rebuilt body is the recording. -/
theorem base_eq : base = pow3.impure := rfl

/-- The literal `3` becomes `2`. -/
noncomputable def mutLit : Decl .impure :=
  decl (code thenBody (elseBody subArgs 2 (callThenMul (u 6))))

/-- The two alternatives exchanged. -/
noncomputable def mutSwap : Decl .impure :=
  decl (code (elseBody subArgs 3 (callThenMul (u 6))) thenBody)

/-- `1 - x` for `x - 1`. -/
noncomputable def mutSub : Decl .impure :=
  decl (code thenBody (elseBody #[.fvar (u 5), .fvar (u 1)] 3 (callThenMul (u 6))))

/-- The recursive call on `x` itself. -/
noncomputable def mutSelf : Decl .impure :=
  decl (code thenBody (elseBody subArgs 3 (callThenMul (u 1))))

/-- The recursive call dropped. -/
noncomputable def mutDrop : Decl .impure := decl (code thenBody (elseBody subArgs 3 mul))

set_option hygiene false in
/-- The proof script of `Pow3Check.step_pow3`, for the declaration `d` (a `decl`) and the
hypothesis `hP` that the program contains `pow3`. -/
local macro "pow3_script " d:ident ", " hP:ident : tactic => `(tactic| (
  sx_nat_entry [$d:ident, decl], r = .scalar (.uint32 (pow3 n))
  have hn0 : (0 : Nat) < bound := by decide
  have hn1 : (1 : Nat) < bound := by decide
  let s₃ := (s₀.write (u 2) (.tagged 0)).write (u 3) (boolVal (decide (n = 0)))
  refine wp_let_lit (.natImmediate hn0) ?_
  refine wp_let_fap (v := boolVal (decide (n = 0)))
    (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil))
    (hprim _ _ _ _ _ (natDecEq_contract (NatRep.grow (by sx_grow) hv) (NatRep.small hn0))) ?_
  have hd₃ : s₃.read (u 3) = some (boolVal (decide (n = 0))) := by sx_read
  by_cases hn : n = 0
  · subst hn
    refine wp_cases hd₃ (boolVal_tag _ s₃) rfl ?_
    refine wp_let_lit .uint32 ?_
    exact wp_return (by sx_read) ⟨rfl, by sx_grow, hinv⟩
  · have ht : (boolVal (decide (n = 0))).caseTag? s₃ = some 0 := by simp [boolVal_tag, hn]
    refine wp_cases hd₃ ht rfl ?_
    refine wp_let_lit (.natImmediate hn1) ?_
    obtain ⟨r₆, s₆, hc₆, hrep₆, hg₆, hi₆, -⟩ :=
      natSub_contract (s := s₃.write (u 5) (.tagged 1)) hinv (NatRep.grow (by sx_grow) hv)
        (NatRep.small hn1)
    refine wp_let_fap (s' := s₆) (v := r₆)
      (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil)) (hprim _ _ _ _ _ hc₆) ?_
    refine wp_let_lit .uint32 ?_
    let s₇ := (s₆.write (u 6) r₆).write (u 7) (Value.scalar (.uint32 3))
    obtain ⟨r₈, s₈, hc₈, hres₈, hg₈, hi₈, hr₈⟩ :=
      hreal ⟨``pow3, n - 1⟩ $hP (rank_pow3 (by omega))
        [r₆] s₇ ⟨r₆, rfl, NatRep.grow (by sx_grow) hrep₆⟩ hi₆
    have hres₈' : r₈ = Value.scalar (.uint32 (pow3 (n - 1))) := hres₈
    subst hres₈'
    refine wp_let_fap (s' := s₈) (.cons (.fvar (by sx_read)) .nil) hc₈ ?_
    refine wp_let_fap (v := Value.scalar (.uint32 (3 * pow3 (n - 1))))
      (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil))
      (hprim _ _ _ _ _ (.row rfl)) ?_
    have heq : pow3 n = 3 * pow3 (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [pow3]
    exact wp_return (by sx_read) ⟨by rw [heq], by sx_grow, hi₈⟩))

/-- The control: the script proves the step of the rebuilt recording. -/
theorem step_base {P : List (Decl .impure)} (hP : declNames P ``pow3) :
    Step specs P prim rankRel.rel base := by
  pow3_script base, hP

/-- The changed literal: the script fails. -/
example {P : List (Decl .impure)} (_hP : declNames P ``pow3) : True := by
  fail_if_success (have : Step specs P prim rankRel.rel mutLit := by pow3_script mutLit, _hP)
  trivial

/-- The exchanged alternatives: the script fails. -/
example {P : List (Decl .impure)} (_hP : declNames P ``pow3) : True := by
  fail_if_success (have : Step specs P prim rankRel.rel mutSwap := by pow3_script mutSwap, _hP)
  trivial

/-- The swapped arguments of `Nat.sub`: the script fails. -/
example {P : List (Decl .impure)} (_hP : declNames P ``pow3) : True := by
  fail_if_success (have : Step specs P prim rankRel.rel mutSub := by pow3_script mutSub, _hP)
  trivial

/-- The recursive call on the caller's own argument: the script fails. -/
example {P : List (Decl .impure)} (_hP : declNames P ``pow3) : True := by
  fail_if_success (have : Step specs P prim rankRel.rel mutSelf := by pow3_script mutSelf, _hP)
  trivial

/-- No step proof can answer the recursive call of `mutSelf` at the caller's own key: the rank
is well founded, so irreflexive, and the rank goal of that call is false. -/
example (k : Key specs) : ¬ rankRel.rel k k := fun h =>
  (rankRel.wf.apply k).rec (motive := fun k _ => ¬ rankRel.rel k k) (fun x _ ih hx => ih x hx hx) h

/-- The dropped recursive call: the script fails. -/
example {P : List (Decl .impure)} (_hP : declNames P ``pow3) : True := by
  fail_if_success (have : Step specs P prim rankRel.rel mutDrop := by pow3_script mutDrop, _hP)
  trivial

end CertiLeanTest.Source.Mutation

end
