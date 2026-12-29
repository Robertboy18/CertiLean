/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.Total
public import CertiLean.EndToEnd.Claim.ImmediateCall
public import CertiLean.EndToEnd.Runtime.EveryRuntime
public import Init.System.ST

/-!
# Reading an ST result when the compiler drops the state token

The impure declaration receives a token at each void parameter, but the C
function receives none of them. A source proof must also account for the
token in `ST.Out`. It is opaque, so one cannot infer equality of two tokens
from equality of the C return values.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.EmitC CertiLean.EndToEnd

/-- Read the result and require the stated final token. This constraint is
on the Lean action. Any constraint on concrete memory belongs to `values`. -/
def Outputs.stOut {X B Y σ : Type} (values : Outputs X B Y)
    (token : ST.Internal.Void σ) : Outputs X (ST.Out σ B) Y where
  Rep x out y := values.Rep x out.val y ∧ out.state = token
  distinguishes := by
    rintro x ⟨a, s⟩ ⟨b, t⟩ y ⟨ha, rfl⟩ ⟨hb, rfl⟩
    exact congrArg (fun v => ST.Out.mk v _) (values.distinguishes x a b y ha hb)

/-- Lift a total value proof to the full Lean result. The token equation must
hold for every input. It does not follow from erasure or from termination. -/
theorem TotalCorrect.stOut {X Q Y A B σ : Type} {S : StepSystem X Q Y}
    {I : Inputs A X} {O : Outputs X B Y} {action : A → ST σ B}
    {initial final : ST.Internal.Void σ}
    (values : TotalCorrect S I O (fun a => (action a initial).val))
    (state : ∀ a, (action a initial).state = final) :
    TotalCorrect S I (O.stOut final) (fun a => action a initial) :=
  ⟨fun a x hx y run => ⟨values.partialCorrect a x hx y run, state a⟩, values.terminates⟩

/-- One result encoding for both source readback and C return values.
The decoding proof works for every allocation produced by a call. -/
structure ImmediateOutput (B : Type) where
  result : B → CertiLean.Runtime.Value
  holds : B → Value → Prop
  unique : ∀ a b v, holds a v → holds b v → a = b
  reads : ∀ b (allocation : BlockAllocation) v,
    allocation.ValueRelation (result b) v → holds b v

/-- Encode a tagged return by an injective natural number. -/
def ImmediateOutput.tagged {B : Type} (index : B → Nat)
    (injective : ∀ b c, index b = index c → b = c) : ImmediateOutput B where
  result b := .tagged (index b)
  holds b := MemRep.nat.holds Memory.empty (index b)
  unique b c v h k := injective b c (MemRep.nat.functional Memory.empty _ _ v h k)
  reads _ _ _ h := holds_of_valueRelation_tagged h

/-- A scalar result is determined by its C word. -/
def ImmediateOutput.scalar {B : Type} (res : B → CertiLean.Runtime.Scalar)
    (injective : ∀ b c, scalarValue (res b) = scalarValue (res c) → b = c) :
    ImmediateOutput B where
  result b := .scalar (res b)
  holds b v := v = scalarValue (res b)
  unique b c _ h k := injective b c (h.symm.trans k)
  reads b _ _ h := h.representation.target_unique (valueRelation_scalarValue _ (res b))

/-- A module refinement and a successful readback of immediate results give
total correctness at every runtime when the code makes only internal calls.
Void parameters stay in the source run and are omitted only at the C boundary. -/
theorem totalCorrect_of_entries {A B : Type} {program : CheckedProgram}
    {base : Interface} {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : ModuleCallRefinesAt program base ids P function declaration code)
    (mem : declaration ∈ P) (value : declaration.value = .code code)
    (joins : bodiesScopedCheck P = true) (internal : CallsInternally program function)
    {args : A → List CertiLean.Runtime.Value} {words : A → List Value}
    (typed : ∀ a, ParametersTyped declaration.params.toList (args a))
    (related : ∀ a (allocation : BlockAllocation), allocation.ArgumentsRelation
      (nonvoidEntries declaration.params.toList (args a)) (words a))
    (casted : ∀ a memory, ArgumentsCasted program base memory
      (function.parameters.map Prod.snd) (words a))
    (out : ImmediateOutput B) {f : A → B}
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
        (Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
        Model.enter Model.leave declaration (args a) CertiLean.Runtime.State.empty).map Prod.snd =
          some (out.result (f a)))
    (runtime : Interface) :
    TotalCorrect (clightSystem program runtime function) (clightCallInputs program runtime words)
      (clightValueOutputs program runtime out.holds out.unique) f := by
  refine totalCorrect_of_silentStopRuns fun a memory => ?_
  obtain ⟨n, result⟩ := readback a
  obtain ⟨⟨final, r⟩, answered, same⟩ := Option.map_eq_some_iff.mp result
  obtain rfl : r = out.result (f a) := same
  obtain ⟨entry, bodyState, bound, execution, _⟩ :=
    exec_of_declDenote mem value (joinsScoped_of_bodiesScopedCheck joins) answered
  obtain ⟨target, last, _, _, steps, _, _, _, represented, _⟩ :=
    refines _ .empty entry _ bodyState (typed a) bound execution
      (fun _ => False) (BlockAllocation.entry memory.nextBlock) memory (words a)
      function (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one
      (AllocationStateRelation.ofEmptyHeap rfl rfl) (fun _ h => h.elim)
      (related a _) (casted a memory)
  obtain ⟨_, returned⟩ := steps.returning_of_callReturn
  exact ⟨target, _, last, internal.steps runtime.silent returned,
    out.reads _ _ _ represented⟩

end CertiLean.Source.Claim
