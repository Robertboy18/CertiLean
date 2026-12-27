/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.LoweringCases

/-!
# Induction over successful monadic list maps

`mapM_ok_induction` proves a relation between the inputs and the outputs of every successful `List.mapM` into
`Except` from its empty case and its one-element extension; `filterMapM_ok_induction` does the same for
`List.filterMapM`, with a case for the inputs the function drops. Both hold for every function, error type and
relation. `mapM_some_induction` is the form for `List.mapM` into `Option`. `mapM_run_ok_induction` is the form for
`List.mapM` into `StateT σ (Except ε)`, whose relation also follows the state from the first input to the last.
`mapM_cons_ok` inverts one successful step of `List.mapM` and `mapM_cons_of_ok` joins one; `mapM_ok_exists_input`
and `mapM_ok_exists_output` match the members of the outputs and of the inputs of a successful `List.mapM` with each
other.
`mapM_run_cons_ok`, `mapM_run_append_ok` and their inversions `mapM_run_cons_ok_inv`,
`mapM_run_singleton_ok_inv` and `mapM_run_append_ok_inv` split and join successful `StateT σ (Except ε)` runs of
`List.mapM` at a cons cell and at any append. `mapM_closed` shows that every property of computations closed under
`pure` and `>>=` holds for a `List.mapM` whose function has it at every input.
-/

@[expose] public section

namespace CertiLean.EmitC.Readiness

universe u v w

/-- A successful `mapM` over `input :: inputs` returns the output of `function input` followed by the outputs of a
successful `mapM` over `inputs`. -/
theorem mapM_cons_ok
    {ε α β : Type _}
    {function : α → Except ε β}
    {input : α}
    {inputs : List α}
    {outputs : List β}
    (emission : (input :: inputs).mapM function = .ok outputs) :
    ∃ output tail,
      outputs = output :: tail ∧
      function input = .ok output ∧
      inputs.mapM function = .ok tail := by
  lowering_cases emission [List.mapM_cons] with output tail
  exact ⟨output, tail, emission.symm, houtput, htail⟩

/-- Successful runs of `function input` and of `inputs.mapM function` join into a successful `mapM` over
`input :: inputs`. -/
theorem mapM_cons_of_ok
    {ε α β : Type _}
    {function : α → Except ε β}
    {input : α}
    {inputs : List α}
    {output : β}
    {outputs : List β}
    (head : function input = .ok output)
    (tail : inputs.mapM function = .ok outputs) :
    (input :: inputs).mapM function = .ok (output :: outputs) := by
  rw [List.mapM_cons, head, tail]
  rfl

/--
Induction over a successful monadic map: a relation between the inputs and the outputs that holds for the empty lists
and extends by one input and the output emitted for it holds for every successful `mapM`.
-/
theorem mapM_ok_induction
    {ε α β : Type _}
    {function : α → Except ε β}
    {motive : List α → List β → Prop}
    (nil : motive [] [])
    (cons : ∀ input output inputs outputs, function input = .ok output →
      motive inputs outputs → motive (input :: inputs) (output :: outputs)) :
    ∀ {inputs : List α} {outputs : List β},
      inputs.mapM function = .ok outputs → motive inputs outputs
  | [], outputs, emitted => by
      simp only [List.mapM_nil, pure, Except.pure] at emitted
      injection emitted with outputs_eq
      subst outputs
      exact nil
  | input :: inputs, outputs, emitted => by
      obtain ⟨output, tailOutputs, rfl, headEmission, tailEmission⟩ := mapM_cons_ok emitted
      exact cons input output inputs tailOutputs headEmission (mapM_ok_induction nil cons tailEmission)

/-- Every output of a successful `mapM` is the output of `function` at one of the inputs. -/
theorem mapM_ok_exists_input
    {ε α β : Type _}
    {function : α → Except ε β}
    {inputs : List α}
    {outputs : List β}
    (emission : inputs.mapM function = .ok outputs)
    {output : β}
    (member : output ∈ outputs) :
    ∃ input ∈ inputs, function input = .ok output :=
  mapM_ok_induction (function := function)
    (motive := fun (inputs : List α) (outputs : List β) =>
      ∀ output : β, output ∈ outputs → ∃ input ∈ inputs, function input = .ok output)
    (fun _ member => nomatch member)
    (fun input _ _ _ headEmission tail _ member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨input, List.mem_cons_self .., headEmission⟩
      · obtain ⟨other, otherMember, otherEmission⟩ := tail _ member
        exact ⟨other, List.mem_cons_of_mem _ otherMember, otherEmission⟩)
    emission _ member

/-- Every input of a successful `mapM` has its output of `function` among the outputs. -/
theorem mapM_ok_exists_output
    {ε α β : Type _}
    {function : α → Except ε β}
    {inputs : List α}
    {outputs : List β}
    (emission : inputs.mapM function = .ok outputs)
    {input : α}
    (member : input ∈ inputs) :
    ∃ output ∈ outputs, function input = .ok output :=
  mapM_ok_induction (function := function)
    (motive := fun (inputs : List α) (outputs : List β) =>
      ∀ input : α, input ∈ inputs → ∃ output ∈ outputs, function input = .ok output)
    (fun _ member => nomatch member)
    (fun _ output _ _ headEmission tail _ member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨output, List.mem_cons_self .., headEmission⟩
      · obtain ⟨other, otherMember, otherEmission⟩ := tail _ member
        exact ⟨other, List.mem_cons_of_mem _ otherMember, otherEmission⟩)
    emission _ member

/--
Induction over a successful monadic filter-map: a relation between the inputs and the retained outputs that holds for
the empty lists, survives an input the function drops and extends by one input and the output retained for it holds
for every successful `filterMapM`.
-/
theorem filterMapM_ok_induction
    {ε α β : Type _}
    {function : α → Except ε (Option β)}
    {motive : List α → List β → Prop}
    (nil : motive [] [])
    (none : ∀ input inputs outputs, function input = .ok none →
      motive inputs outputs → motive (input :: inputs) outputs)
    (some : ∀ input output inputs outputs, function input = .ok (some output) →
      motive inputs outputs → motive (input :: inputs) (output :: outputs)) :
    ∀ {inputs : List α} {outputs : List β},
      inputs.filterMapM function = .ok outputs → motive inputs outputs
  | [], outputs, emitted => by
      simp only [List.filterMapM_nil] at emitted
      injection emitted with outputs_eq
      subst outputs
      exact nil
  | input :: inputs, outputs, emitted => by
      lowering_cases emitted [List.filterMapM_cons] with optionalOutput output tailOutputs
      · exact none input inputs outputs houtput (filterMapM_ok_induction nil none some emitted)
      · subst emitted
        exact some input output inputs tailOutputs houtput
          (filterMapM_ok_induction nil none some htailOutputs)

/--
Induction over a successful map in `Option`: a relation between the inputs and the outputs that holds for the empty
lists and extends by one input and the output the function returns for it holds for every `mapM` that returns `some`.
-/
theorem mapM_some_induction
    {α β : Type _}
    {function : α → Option β}
    {motive : List α → List β → Prop}
    (nil : motive [] [])
    (cons : ∀ input output inputs outputs, function input = some output →
      motive inputs outputs → motive (input :: inputs) (output :: outputs)) :
    ∀ {inputs : List α} {outputs : List β},
      inputs.mapM function = some outputs → motive inputs outputs
  | [], outputs, mapped => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at mapped
      subst mapped
      exact nil
  | input :: inputs, outputs, mapped => by
      rw [List.mapM_cons] at mapped
      cases headMapped : function input with
      | none => simp [headMapped] at mapped
      | some output =>
          cases tailMapped : inputs.mapM function with
          | none => simp [headMapped, tailMapped] at mapped
          | some tail =>
              simp only [headMapped, tailMapped, Option.bind_some, pure, Option.some.injEq, bind] at mapped
              subst mapped
              exact cons input output inputs tail headMapped (mapM_some_induction nil cons tailMapped)

/--
Induction over a successful stateful monadic map: a relation between the inputs, the initial state, the outputs and
the final state that holds for the empty lists at every state, and extends by one input whose output and middle state
the function produces when the rest of the map runs from that middle state to the final state, holds for every
successful run of `mapM`.
-/
theorem mapM_run_ok_induction
    {α : Type v} {σ ε β : Type u}
    {function : α → StateT σ (Except ε) β}
    {motive : List α → σ → List β → σ → Prop}
    (nil : ∀ state, motive [] state [] state)
    (cons : ∀ input output inputs outputs state middle final,
      (function input).run state = .ok (output, middle) →
      (inputs.mapM function).run middle = .ok (outputs, final) →
      motive inputs middle outputs final →
      motive (input :: inputs) state (output :: outputs) final) :
    ∀ {inputs : List α} {state : σ} {outputs : List β} {final : σ},
      (inputs.mapM function).run state = .ok (outputs, final) →
        motive inputs state outputs final
  | [], state, outputs, final, run => by
      rw [List.mapM_nil] at run
      change Except.ok ([], state) = Except.ok (outputs, final) at run
      cases run
      exact nil state
  | input :: inputs, state, outputs, final, run => by
      lowering_cases run [List.mapM_cons] with ⟨output, middle⟩ ⟨tailOutputs, tailState⟩
      obtain ⟨rfl, rfl⟩ := run
      exact cons input output inputs tailOutputs state middle tailState houtput htailOutputs
        (mapM_run_ok_induction nil cons htailOutputs)

section StateRuns

variable {α : Type v} {σ ε β : Type u} {function : α → StateT σ (Except ε) β}

/-- Successful runs of `function input` and of `inputs.mapM function` from the state the first ends in join into a
successful run of `(input :: inputs).mapM function`. -/
theorem mapM_run_cons_ok
    {input : α} {inputs : List α} {state middle final : σ} {output : β} {outputs : List β}
    (head : (function input).run state = .ok (output, middle))
    (tail : (inputs.mapM function).run middle = .ok (outputs, final)) :
    ((input :: inputs).mapM function).run state = .ok (output :: outputs, final) := by
  rw [List.mapM_cons, StateT.run_bind, head]
  change
    (do
      let tailOutputs ← inputs.mapM function
      pure (output :: tailOutputs)).run middle = _
  rw [StateT.run_bind, tail]
  rfl

/-- A successful run of `(input :: inputs).mapM function` splits into a successful run of `function input` and one
of `inputs.mapM function` from the state the first ends in. -/
theorem mapM_run_cons_ok_inv
    {input : α} {inputs : List α} {state final : σ} {outputs : List β}
    (run : ((input :: inputs).mapM function).run state = .ok (outputs, final)) :
    ∃ output middle tail,
      (function input).run state = .ok (output, middle) ∧
        (inputs.mapM function).run middle = .ok (tail, final) ∧
        outputs = output :: tail :=
  mapM_run_ok_induction
    (motive := fun list state outputs final => ∀ input inputs, list = input :: inputs →
      ∃ output middle tail,
        (function input).run state = .ok (output, middle) ∧
          (inputs.mapM function).run middle = .ok (tail, final) ∧
          outputs = output :: tail)
    (fun _ _ _ listEq => nomatch listEq)
    (fun _ output _ outputs _ middle _ head tail _ _ _ listEq => by
      injection listEq with inputEq inputsEq
      subst inputEq inputsEq
      exact ⟨output, middle, outputs, head, tail, rfl⟩)
    run input inputs rfl

/-- A successful run of `[input].mapM function` is one successful run of `function input`. -/
theorem mapM_run_singleton_ok_inv
    {input : α} {state final : σ} {outputs : List β}
    (run : ([input].mapM function).run state = .ok (outputs, final)) :
    ∃ output, (function input).run state = .ok (output, final) ∧ outputs = [output] := by
  obtain ⟨output, middle, tail, head, nilRun, outputsEq⟩ := mapM_run_cons_ok_inv run
  rw [List.mapM_nil] at nilRun
  change Except.ok ([], middle) = Except.ok (tail, final) at nilRun
  cases nilRun
  exact ⟨output, head, outputsEq⟩

/-- Successful runs of `first.mapM function` and of `second.mapM function` from the state the first ends in join
into a successful run of `(first ++ second).mapM function`. -/
theorem mapM_run_append_ok
    {first second : List α} {state middle final : σ} {firstOutputs secondOutputs : List β}
    (firstRun : (first.mapM function).run state = .ok (firstOutputs, middle))
    (secondRun : (second.mapM function).run middle = .ok (secondOutputs, final)) :
    ((first ++ second).mapM function).run state = .ok (firstOutputs ++ secondOutputs, final) :=
  mapM_run_ok_induction
    (motive := fun first state firstOutputs middle =>
      (second.mapM function).run middle = .ok (secondOutputs, final) →
        ((first ++ second).mapM function).run state = .ok (firstOutputs ++ secondOutputs, final))
    (fun _ secondRun => secondRun)
    (fun _ _ _ _ _ _ _ head _ inductionHypothesis secondRun => by
      rw [List.cons_append, List.cons_append]
      exact mapM_run_cons_ok head (inductionHypothesis secondRun))
    firstRun secondRun

/-- A successful run of `(first ++ second).mapM function` splits into a successful run of `first.mapM function` and
one of `second.mapM function` from the state the first ends in. -/
theorem mapM_run_append_ok_inv :
    ∀ {first : List α} {second : List α} {state final : σ} {outputs : List β},
      ((first ++ second).mapM function).run state = .ok (outputs, final) →
        ∃ firstOutputs middle secondOutputs,
          (first.mapM function).run state = .ok (firstOutputs, middle) ∧
            (second.mapM function).run middle = .ok (secondOutputs, final) ∧
            outputs = firstOutputs ++ secondOutputs
  | [], _, state, _, outputs, run => ⟨[], state, outputs, by rw [List.mapM_nil]; rfl, run, rfl⟩
  | input :: first, _, _, _, _, run => by
      rw [List.cons_append] at run
      obtain ⟨output, middle, tail, head, tailRun, outputsEq⟩ := mapM_run_cons_ok_inv run
      obtain ⟨firstOutputs, firstFinal, secondOutputs, firstRun, secondRun, tailEq⟩ :=
        mapM_run_append_ok_inv tailRun
      subst outputsEq tailEq
      exact ⟨output :: firstOutputs, firstFinal, secondOutputs, mapM_run_cons_ok head firstRun, secondRun, rfl⟩

end StateRuns

/-- A property of computations that holds for every `pure value` and passes from `computation` and every
continuation `next value` to `computation >>= next` holds for `inputs.mapM function` whenever it holds for every
`function input`. -/
theorem mapM_closed
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {property : {β : Type u} → m β → Prop}
    (closedPure : ∀ {β : Type u} (value : β), property (pure value))
    (closedBind :
      ∀ {β γ : Type u} {computation : m β} {next : β → m γ},
        property computation → (∀ value, property (next value)) → property (computation >>= next))
    {α : Type w} {β : Type u} {function : α → m β}
    (each : ∀ input, property (function input)) :
    ∀ inputs : List α, property (inputs.mapM function)
  | [] => by
      rw [List.mapM_nil]
      exact closedPure []
  | input :: inputs => by
      rw [List.mapM_cons]
      exact
        closedBind (each input) fun _ =>
          closedBind (mapM_closed closedPure closedBind each inputs) fun _ => closedPure _

end CertiLean.EmitC.Readiness
