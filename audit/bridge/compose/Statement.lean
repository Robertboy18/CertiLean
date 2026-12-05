/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import BridgeEmitted
import LeanCodegen.EndToEnd.ToneOf.Execution
import LeanCodegen.EndToEnd.Closing.Object

/-!
# The statement of `EndToEnd.ToneOf.returns` for the Rocq composition

`audit/bridge/compose/run.sh` compiles this file outside the Lake build (as
`audit/bridge/run.sh` compiles `lean/Emitted.lean`) and exports `ToneOfReturns`
and `ToneIndex` with the roots of the step export, into the one import universe
of `rocq/ImportStep.v`. Only the statement is exported: the closure of
`ToneOfReturns` is that of its type, which the step export already holds, so
`compose/ToneOfCompose.v` can take the Lean theorem as a hypothesis whose type is
the imported constant `BridgeCompose_ToneOfReturns`.

* `ToneIndex v`: the premise `v.toNat < 3` of `EndToEnd.ToneOf.returns`.
* `ToneOfReturns`: the conclusion of `EndToEnd.ToneOf.returns`, for every checked
  program whose input is the literal `BridgeEmitted.toneOfInput`, with the
  function literal `BridgeEmitted.toneOfFunction` in place of
  `EndToEnd.ToneOf.toneOfLowered.function`. The two literals replace
  `EndToEnd.ToneOf.checked` and `toneOfLowered`, whose closures hold the code
  generator (`audit/bridge/README.md`, "G1 and G2").
* `toneOfReturns`: Lean's kernel proves `ToneOfReturns` from
  `EndToEnd.ToneOf.returns`, `BridgeEmitted.toneOfInput_eq` and
  `BridgeEmitted.toneOfFunction_eq`; `returns_of_toneOfReturns` proves the
  statement of `EndToEnd.ToneOf.returns` back from `ToneOfReturns`, so the two
  statements are equivalent.

Kept: it is the imported premise of `compose/ToneOfCompose.v`, which
stays because its statement (a run of `toneOf` at every `v` with `ToneIndex v`)
is not a corollary of the short path.
-/

namespace BridgeCompose

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws

/-- The premise `v.toNat < 3` of `EndToEnd.ToneOf.returns`: `v` indexes the
three-entry tone table. -/
def ToneIndex (v : UInt8) : Prop :=
  v.toNat < 3

/-- The statement of `EndToEnd.ToneOf.returns` at every checked program whose
input is `BridgeEmitted.toneOfInput`: for every runtime, every `v` with
`ToneIndex v`, every memory and every continuation, the call of
`.internal BridgeEmitted.toneOfFunction` on `[.int v.toUInt32]` takes Clight
steps of `clightModel program runtime` at `Clight1FunctionEntry` to the return
of `.int (toneWord v)` to the call continuation. -/
def ToneOfReturns : Prop :=
  ∀ (program : CheckedProgram), program.input = BridgeEmitted.toneOfInput →
    ∀ (runtime : Concrete.Runtime.Interface) (v : UInt8), ToneIndex v →
    ∀ (initialMemory : Memory.State)
      (continuation : ClightSemantics.Continuation (clightModel program runtime)),
      ∃ traces finalMemory,
        ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.calling (.internal BridgeEmitted.toneOfFunction) [.int v.toUInt32] continuation
            initialMemory)
          traces
          (.returning (.int (EndToEnd.ToneOf.toneWord v)) continuation.callContinuation
            finalMemory)

/-- `EndToEnd.ToneOf.returns` at the literals: Lean's kernel proves
`ToneOfReturns` from `returns`, the input equation `toneOfInput_eq` and the
function equation `toneOfFunction_eq` of `BridgeEmitted`. -/
theorem toneOfReturns : ToneOfReturns := by
  intro program input runtime v index initialMemory continuation
  obtain rfl : program = EndToEnd.ToneOf.checked :=
    EndToEnd.CheckedProgram.eq_of_input (input.trans BridgeEmitted.toneOfInput_eq.symm)
  rw [← BridgeEmitted.toneOfFunction_eq]
  exact EndToEnd.ToneOf.returns runtime index initialMemory continuation

/-- The converse: `ToneOfReturns` gives the statement of
`EndToEnd.ToneOf.returns` itself (its type, by `type_of%`), so `ToneOfReturns`
is that statement at the two literals and no weaker. -/
theorem returns_of_toneOfReturns (returns : ToneOfReturns) :
    type_of% @EndToEnd.ToneOf.returns := by
  intro runtime v index initialMemory continuation
  rw [BridgeEmitted.toneOfFunction_eq]
  exact returns _ BridgeEmitted.toneOfInput_eq runtime v index initialMemory continuation

end BridgeCompose

#print axioms BridgeCompose.toneOfReturns
#print axioms BridgeCompose.returns_of_toneOfReturns
