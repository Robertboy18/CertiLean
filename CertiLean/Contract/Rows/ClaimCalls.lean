/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Claim.TotalNat
public import CertiLean.Simulation.Concrete.Body.Check
public import CertiLean.Source.ClaimCalls

/-!
# Total correctness from `Computes` across internal calls

`totalCorrect_of_computes` gives total correctness for a function with a call-free body from its
`Computes` theorem. `totalCorrect_of_computes_externalCallsClosed` gives it for a function of a
set `S` closed under calls into itself and into the external functions of `E` whose calls are
functional (`ClightSemantics.ExternalCallsClosed`, `ClightSemantics.ExternalsFunctional`), through
`Source.Claim.totalCorrect_of_externalCallsClosed`, for example a body that calls the adapted
`lean_is_scalar` (tests/CertiLeanTest/Header/ExternalCallTotal.lean).
`totalCorrect_of_computes_callsClosed` is its instance with no external function, for a set `S`
closed under calls (`ClightSemantics.CallsClosed`, for example by
`Source.Claim.callsClosed_of_definitions`), through
`ClightSemantics.CallsClosed.externalCallsClosed`. With
`Runtime.Header.Inline.computes_of_callsReturn`, this covers a body that calls a header function.

`callsClosed_of_targets` discharges `CallsClosed` for the functions of a list of call targets
`(identifier, function)` from Boolean checks the kernel evaluates (`callTargetsAccept`, by
`CertiLean.CompCert.V318.Concrete.Runtime.clightTypeBEq`) and the membership of
each target in the program (`TargetsMember`).

`totalCorrect_of_computes_silent` gives total correctness at every runtime interface from the `Computes`
theorem at the runtime interface with no external call (`Concrete.Runtime.Interface.silent`),
through `Source.Claim.totalCorrect_of_silentStopRuns`, with no hypothesis on the bodies of the
function and of the functions it calls: an external call is not on a run of the silent runtime,
so a function whose external branch its arguments never take (the large branch of
`lean_usize_to_nat`, which calls `lean_big_usize_to_nat`) needs no closure under calls. `certify`
uses it for the generated bodies that call internal functions (`Tactic.Certify.Calls.silentTotal`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Source.Claim
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

/-- **Total correctness for a function of a set closed under calls into itself and into functional
external functions.** When `S` is closed under calls into itself and into the external functions
of `E` in `clightModel program runtime` with the Clight1 entry
(`ClightSemantics.ExternalCallsClosed`), the calls of the functions of `E` are functional there
(`ClightSemantics.ExternalsFunctional`), `function` is in `S`, and the call of `function` on
`args a` `Computes` `out (f a)` for every `a`, every execution of
`clightSystem program runtime function` from a call on `args a` with a call continuation, from
every memory, ends, and every outcome at which it ends is `out (f a)`
(`Source.Claim.totalCorrect_of_externalCallsClosed`). For example `E` the payload of the generated
runtime (`GeneratedRuntime.Payload`, `lean_is_scalar` included) with
`GeneratedRuntime.externalsFunctional`. -/
theorem totalCorrect_of_computes_externalCallsClosed {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    {function : Clight.Function} (hfunction : S function)
    {args : A → List Concrete.Value} {out : B → Concrete.Value}
    (inj : ∀ b b', out b = out b' → b = b') {f : A → B}
    (h : ∀ a, Computes program runtime function (args a) (out (f a))) :
    TotalCorrect (clightSystem program runtime function) (clightCallInputs program runtime args)
      (clightOutputs program runtime out inj) f :=
  totalCorrect_of_externalCallsClosed closed functional hfunction (fun _ _ h => h)
    (returnsCorrectly_of_clight inj fun a initialMemory continuation =>
      let ⟨finalMemory, _, run⟩ := h a initialMemory
      let ⟨traces, steps⟩ := run continuation
      ⟨traces, finalMemory, steps⟩)

/-- **Total correctness for a function of a set closed under calls.** When `S` is closed under calls in
`clightModel program runtime` with the Clight1 entry, `function` is in `S`, and the call of
`function` on `args a` `Computes` `out (f a)` for every `a`, every execution of
`clightSystem program runtime function` from a call on `args a` with a call continuation, from
every memory, ends, and every outcome at which it ends is `out (f a)`
(`totalCorrect_of_computes_externalCallsClosed` with no external function). -/
theorem totalCorrect_of_computes_callsClosed {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.CallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S callee)
    {function : Clight.Function} (hfunction : S function)
    {args : A → List Concrete.Value} {out : B → Concrete.Value}
    (inj : ∀ b b', out b = out b' → b = b') {f : A → B}
    (h : ∀ a, Computes program runtime function (args a) (out (f a))) :
    TotalCorrect (clightSystem program runtime function) (clightCallInputs program runtime args)
      (clightOutputs program runtime out inj) f :=
  totalCorrect_of_computes_externalCallsClosed closed.externalCallsClosed (fun h => h.elim)
    hfunction inj h

/-- **Total correctness from `Computes` at the silent runtime.** When the call of `function` on `args a`
`Computes` `out (f a)` for every `a` in `clightModel program runtime.silent`, the model of the
runtime interface with no external call (`Concrete.Runtime.Interface.silent`), every execution of
`clightSystem program runtime function` from a call on `args a` with a call continuation, from
every memory, ends, and every outcome at which it ends is `out (f a)`
(`Source.Claim.totalCorrect_of_silentStopRuns` at the continuation `stop`). There is no hypothesis
on the body of `function` or of the functions it calls. -/
theorem totalCorrect_of_computes_silent {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {args : A → List Concrete.Value} {out : B → Concrete.Value}
    (inj : ∀ b b', out b = out b' → b = b') {f : A → B}
    (h : ∀ a, Computes program runtime.silent function (args a) (out (f a))) :
    TotalCorrect (clightSystem program runtime function) (clightCallInputs program runtime args)
      (clightOutputs program runtime out inj) f :=
  totalCorrect_of_silentStopRuns (Rep := fun b v => v = out b)
    (distinguishes := fun b b' _ h h' => inj b b' (h.symm.trans h')) fun a memory =>
      let ⟨finalMemory, _, run⟩ := h a memory
      let ⟨traces, steps⟩ := run .stop
      ⟨out (f a), traces, finalMemory, steps, rfl⟩

/-- The call expressions of the targets `targets`: a variable `identifier` at the function type of
a target `(identifier, function)` (by the structural equality `clightTypeBEq`). -/
def callTargetsAccept (targets : List (Clight.Ident × Clight.Function)) : Clight.Expr → Bool
  | .«variable» identifier type => targets.any fun target =>
      decide (identifier = target.1) &&
        CertiLean.CompCert.V318.Concrete.Runtime.clightTypeBEq type
          (ClightSemantics.functionType target.2)
  | _ => false

/-- Each target `(identifier, function)` of `targets` is the internal definition `function` of
`identifier` in the program. -/
def TargetsMember (program : CheckedProgram) : List (Clight.Ident × Clight.Function) → Prop
  | [] => True
  | target :: targets => (target.1, .function (.internal target.2)) ∈ program.input.definitions ∧
      TargetsMember program targets

/-- Under `TargetsMember program targets`, each member `(identifier, function)` of `targets` is the
internal definition `function` of `identifier` in `program.input.definitions`. -/
theorem TargetsMember.mem {program : CheckedProgram} :
    ∀ {targets : List (Clight.Ident × Clight.Function)}, TargetsMember program targets →
      ∀ {target}, target ∈ targets →
        (target.1, .function (.internal target.2)) ∈ program.input.definitions
  | _ :: _, ⟨head, _⟩, _, .head _ => head
  | _ :: _, ⟨_, tail⟩, _, .tail _ member => TargetsMember.mem tail member

/-- **Closure under calls from a list of call targets.** In `clightModel program runtime` with the
Clight1 entry, the functions of the targets `targets` are closed under calls with
`callTargetsAccept targets` when the definition names of the program are distinct, each target is
an internal definition of the program (`TargetsMember`), and the kernel evaluates to `true` that
the body of each target calls only targets (`callsWithin`, with no `builtin`) and that no target
identifier is a parameter or local variable of a target. -/
theorem callsClosed_of_targets {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (targets : List (Clight.Ident × Clight.Function))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (member : TargetsMember program targets)
    (checks : targets.all (fun target =>
      target.2.body.callsWithin (callTargetsAccept targets) &&
        targets.all fun other =>
          decide (other.1 ∉ (target.2.parameters ++ target.2.variables).map Prod.fst)) = true) :
    ClightSemantics.CallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime)
      (fun function => ∃ identifier, (identifier, function) ∈ targets)
      (callTargetsAccept targets) := by
  have each := List.all_eq_true.1 checks
  refine callsClosed_of_definitions namesNodup ?_ ?_
  · rintro function ⟨identifier, mem⟩
    exact (Bool.and_eq_true _ _ ▸ each _ mem).1
  · intro expression h
    cases expression with
    | «variable» identifier type =>
      obtain ⟨⟨identifier', function'⟩, mem, h⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, htype⟩ := h
      refine ⟨identifier, function', ?_, member.mem mem, ⟨identifier, mem⟩, ?_⟩
      · rw [CertiLean.CompCert.V318.Concrete.Runtime.eq_of_clightTypeBEq _ _ htype]
      · rintro function ⟨identifier'', mem'⟩
        have := (Bool.and_eq_true _ _ ▸ each _ mem').2
        exact of_decide_eq_true (List.all_eq_true.1 this _ mem)
    | _ => simp [callTargetsAccept] at h

end CertiLean.Tactic.Header
