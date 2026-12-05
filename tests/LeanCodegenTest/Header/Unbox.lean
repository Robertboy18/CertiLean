/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Unbox
import LeanCodegen.Tactic.Axioms

/-!
# Tests for `lean_unbox`

* Every theorem of `Tactic.Header.Unbox` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* `lean_unbox` (`computes_unbox`, not a header row) on the word `7` has an execution returning `3`,
  at every identifiers.
* At the generated-main identifiers `Laws.GeneratedMain.Clight1Execution.ids`, on the tagged word
  `taggedWord payload` of every payload below `2 ^ 63` it has an execution returning
  `UInt64.ofNat payload` (the word of `Represented.ObjectTag.unboxTagged`), and on the tagged word
  `taggedWord n.toNat` that `lean_box` has an execution returning at a word `n` below `2 ^ 63`
  (`Bool.computes_box`) one returning `n`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Tactic.Header.Unbox

#assert_axioms prefix LeanCodegen.Tactic.Header.Unbox

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example (ids : InlineHeaderClight.Identifiers) :
    Computes program runtime (Clight1Header.unboxFunction ids) [.long 7] (.long 3) :=
  computes_unbox ids 7

example {payload : Nat} (fits : payload < 2 ^ 63) :
    Computes program runtime (Clight1Header.unboxFunction Laws.GeneratedMain.Clight1Execution.ids)
      [.long (Concrete.Runtime.taggedWord payload)] (.long (UInt64.ofNat payload)) := by
  have shifted : Concrete.Runtime.taggedWord payload >>> 1 = UInt64.ofNat payload := by
    apply UInt64.toNat.inj
    simp [Concrete.Runtime.taggedWord, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    omega
  exact shifted ▸ computes_unbox _ _

example (n : UInt64) (small : n.toNat < 2 ^ 63) :
    Computes program runtime (Clight1Header.unboxFunction Laws.GeneratedMain.Clight1Execution.ids)
      [.long (Concrete.Runtime.taggedWord n.toNat)] (.long n) := by
  have shifted : Concrete.Runtime.taggedWord n.toNat >>> 1 = n := by
    apply UInt64.toNat.inj
    simp [Concrete.Runtime.taggedWord, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have computes := computes_unbox (program := program) (runtime := runtime)
    Laws.GeneratedMain.Clight1Execution.ids (Concrete.Runtime.taggedWord n.toNat)
  rwa [shifted] at computes
