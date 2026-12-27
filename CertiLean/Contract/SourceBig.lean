/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Drops
public import CertiLean.Contract.Deep.Sets
public import CertiLean.Contract.Marked.Drops

/-!
# Big arguments from the source types of the parameters

The precondition `countedBigArguments P name` of the calls of a module with checked drops asks the
arguments of the parameters that a body drops or passes to a call of the module to be big numbers
(`State.BigAt` at each heap address). This module discharges it from the source types of the
parameters, for every module and every argument list:

* `SourceType`: the source type of a parameter as these claims read it, `Nat`, `Int`, a scalar
  that the compiled code passes unboxed, or another type; `SourceType.Reps`: a value represents a
  natural number (`Source.Model.NatRep`) at `nat`, an integer (`Source.Model.IntRep`) at `int`, is
  a scalar value (`Value.scalar`) at `scalar`, and anything at `other`;
* `SourceReps types values state`: position by position, each value represents a Lean value of its
  source type; `SourceReps.big`: in a state below its heap frontier, a heap address among them at
  a type other than `other` is a big number (`Source.Model.NatRep.bigAt`,
  `Source.Model.IntRep.bigAt`; a scalar value is no heap address);
* `typedDrops ids parameters types`: position by position, every parameter with the name of a
  local of `ids` has source type `nat`, `int` or `scalar`; `State.BigParams.of_typedDrops`: then
  arguments that are big numbers at those positions are `State.BigParams ids`;
* `bigArgumentsTypedOn ids P name types`: `typedDrops` at the locals `ids code` of each body
  `code` of `P` named `name`; `bigParams_of_typedOn`: then such arguments are `State.BigParams` at
  those locals. Two instances: `bigArgumentsTyped P name types` at the locals that a body drops or
  passes to a call of `P` (`countedBigArguments_of_typed`, `countedBigArguments P name`; at
  `types = []` no parameter may be dropped or passed, and the arguments are free), and `bigArgumentsTypedAt P marks name types` at the locals that a
  body drops or passes at a marked index (`countedBigArgumentsAt_of_sourceReps`,
  `countedBigArgumentsAt P marks name`);
* `deepArgumentsTyped P deep name types`: `typedDrops` at the locals that `deep` gives each body of
  `P` named `name` (`deepSetsArguments_of_sourceReps`, `deepSetsArguments P deep name`). A number has
  no heap field, so it is `State.DeepBigAt` at every depth (`State.BigAt.deep`), and the depths of
  `deep` need no test.

The source types are an input domain of a claim: a caller of a function whose parameters have the
types `Nat` and `Int` passes values that represent such numbers, and at a parameter that the
compiled code types as an unboxed scalar it passes a scalar value.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- The source type of a parameter as the claims on arguments read it: `Nat`, `Int`, any other
type, or a type whose values the compiled code passes as unboxed scalars (`scalar`). -/
inductive SourceType
  | nat
  | int
  | other
  | scalar
  deriving DecidableEq, Repr

/-- `type.Reps state value`: at `nat` the value represents a natural number in `state`
(`Source.Model.NatRep`), at `int` an integer (`Source.Model.IntRep`), at `scalar` the value is a
scalar (`Value.scalar`); at `other` nothing is asked. -/
def SourceType.Reps : SourceType → State → Value → Prop
  | .nat, state, value => ∃ number, Source.Model.NatRep state number value
  | .int, state, value => ∃ number, Source.Model.IntRep state number value
  | .other, _, _ => True
  | .scalar, _, value => ∃ scalar, value = .scalar scalar

/-- `SourceReps types values state`: position by position (`List.zip`), each value of `values`
represents in `state` a Lean value of its source type in `types` (`SourceType.Reps`). Extra types
or values impose nothing. -/
def SourceReps (types : List SourceType) (values : List Value) (state : State) : Prop :=
  ∀ pair ∈ types.zip values, pair.1.Reps state pair.2

/-- An instance of `SourceReps`: the small natural number `0`, tagged, at the source type `nat`,
in every state. -/
example (state : State) : SourceReps [.nat] [.tagged 0] state := by
  intro pair member
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at member
  subst member
  exact ⟨0, .inl ⟨by decide, rfl⟩⟩

/-- An instance of `SourceReps` at the source type `scalar`: the byte `0`, in every state. -/
example (state : State) : SourceReps [.scalar] [.scalar (.uint8 0)] state := by
  intro pair member
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at member
  subst member
  exact ⟨_, rfl⟩

/-- **Values of the source types `Nat` and `Int` are big numbers.** In a state below its heap
frontier, a heap address among values of `SourceReps types` at a position whose type is not
`other` is a big number (`State.BigAt`): `Source.Model.NatRep.bigAt`, `Source.Model.IntRep.bigAt`;
at `scalar` the value is a scalar, no heap address. -/
theorem SourceReps.big {types : List SourceType} {values : List Value} {state : State}
    (reps : SourceReps types values state) (bounded : state.HeapBelowNext) :
    ∀ pair ∈ types.zip values, pair.1 ≠ .other →
      ∀ ⦃address : Address⦄, pair.2 = .heap address → state.BigAt address := by
  intro pair member number address heap
  have rep := reps pair member
  obtain ⟨type, value⟩ := pair
  simp only at heap number rep
  subst heap
  cases type with
  | nat => exact rep.choose_spec.bigAt bounded
  | int => exact rep.choose_spec.bigAt bounded
  | other => exact absurd rfl number
  | scalar =>
    obtain ⟨_, same⟩ := rep
    cases same

/-- `typedDrops ids parameters types`: position by position, every parameter of `parameters` with
the name of a local of `ids` has the source type `nat`, `int` or `scalar` in `types`; a parameter
past the end of `types` has no source type, so it is not named in `ids`. Linear in the parameters
times `ids`. -/
def typedDrops (ids : List FVarId) : List (Param .impure) → List SourceType → Bool
  | [], _ => true
  | parameter :: parameters, types =>
      (!(ids.any (·.name == parameter.fvarId.name)) || types.head?.any (· != .other)) &&
        typedDrops ids parameters types.tail

/-- **Big numbers at the typed positions are big parameters.** When `typedDrops ids parameters
types` holds, arguments that are big numbers (`State.BigAt` at each heap address) at the positions
of `types` that are not `other` are `State.BigParams ids parameters`. -/
theorem State.BigParams.of_typedDrops {ids : List FVarId} {state : State} :
    ∀ {parameters : List (Param .impure)} {types : List SourceType} {values : List Value},
      typedDrops ids parameters types = true →
      (∀ pair ∈ types.zip values, pair.1 ≠ .other →
        ∀ ⦃address : Address⦄, pair.2 = .heap address → state.BigAt address) →
      state.BigParams ids parameters values
  | [], _, _, _, _ => fun _ member => nomatch member
  | _ :: _, _, [], _, _ => fun _ member => nomatch member
  | parameter :: parameters, types, value :: values, typed, big => by
      simp only [typedDrops, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.any_eq_false, beq_iff_eq] at typed
      obtain ⟨first, rest⟩ := typed
      intro pair member named address heap
      rcases List.mem_cons.1 member with rfl | member
      · obtain ⟨objectId, dropped, same⟩ := named
        rcases first with free | number
        · exact absurd same (free objectId dropped)
        · cases types with
          | nil => simp at number
          | cons type types =>
              simp only [List.head?_cons, Option.any_some, bne_iff_ne, ne_eq] at number
              exact big (type, value) List.mem_cons_self number heap
      · cases types with
        | nil =>
            exact State.BigParams.of_typedDrops rest (fun _ member => nomatch member) pair member
              named heap
        | cons type types =>
            exact State.BigParams.of_typedDrops rest
              (fun pair found => big pair (List.mem_cons_of_mem _ found)) pair member named heap

/-- **A big number is one at every depth.** An address with `State.BigAt` is `State.DeepBigAt depth`
at every `depth`: its object is a big number, which has no heap field. -/
theorem State.BigAt.deep {state : State} {address : Address} (big : state.BigAt address) :
    ∀ depth, state.DeepBigAt depth address
  | 0 => big
  | _ + 1 => ⟨big.1, fun _ lookup _ ⟨_, _, _, payload, _⟩ => by
      obtain ⟨_, number⟩ := big.2 lookup
      cases payload.symm.trans number⟩

/-- Arguments that are `State.BigParams` at the locals of `deep` are `State.DeepParams deep`, at every
depth (`State.BigAt.deep`). -/
theorem State.BigParams.deep {state : State} {deep : List (FVarId × Nat)}
    {parameters : List (Param .impure)} {values : List Value}
    (big : state.BigParams (deep.map (·.1)) parameters values) :
    state.DeepParams deep parameters values :=
  fun pair member _ _ found same _ heap =>
    (big pair member ⟨_, List.mem_map_of_mem found, same⟩ heap).deep _

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime (SourceType SourceReps typedDrops)

/-- `bigArgumentsTypedOn ids P name types`: every declaration of `P` named `name` with a body
`code` has a source type other than `other` in `types` at each parameter with the name of a local
of `ids code` (`typedDrops`). Linear in the bodies of `P` times the parameters. -/
def bigArgumentsTypedOn (ids : Code .impure → List FVarId) (P : List (Decl .impure)) (name : Name)
    (types : List SourceType) : Bool :=
  P.all fun d => match d.value with
    | .code code => !(d.name == name) || typedDrops (ids code) d.params.toList types
    | .extern _ => true

/-- **Big numbers at the typed positions are big parameters of every body.** When
`bigArgumentsTypedOn ids P name types` holds, arguments that are big numbers (`State.BigAt` at each
heap address) at the positions of `types` that are not `other` are `State.BigParams (ids code)` for
every declaration of `P` named `name` with a body `code` (`State.BigParams.of_typedDrops`). For
every choice of locals, module, name, types, values and state. -/
theorem bigParams_of_typedOn {ids : Code .impure → List FVarId} {P : List (Decl .impure)}
    {name : Name} {types : List SourceType} (typed : bigArgumentsTypedOn ids P name types = true)
    {values : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (big : ∀ pair ∈ types.zip values, pair.1 ≠ .other →
      ∀ ⦃address : CertiLean.Runtime.Address⦄, pair.2 = .heap address → state.BigAt address) :
    ∀ d ∈ P, d.name = name → ∀ code, d.value = .code code →
      state.BigParams (ids code) d.params.toList values := by
  intro d member same code value_eq
  have checked := List.all_eq_true.mp typed d member
  rw [value_eq] at checked
  simp only [same, beq_self_eq_true, Bool.not_true, Bool.false_or] at checked
  exact CertiLean.Runtime.State.BigParams.of_typedDrops checked big

/-- `bigArgumentsTyped P name types`: `bigArgumentsTypedOn` at the locals that a body `code`
drops or passes to a call of `P` (`countedDecIds code ++ countedCallIds P code`). -/
def bigArgumentsTyped (P : List (Decl .impure)) (name : Name) (types : List SourceType) : Bool :=
  bigArgumentsTypedOn (fun code => countedDecIds code ++ countedCallIds P code) P name types

/-- **Big numbers at the typed positions are big arguments.** When `bigArgumentsTyped P name types`
holds, arguments that are big numbers at the positions of `types` that are not `other` are
`countedBigArguments P name` (`bigParams_of_typedOn`). For every module, name, types, values and
state. -/
theorem countedBigArguments_of_typed {P : List (Decl .impure)} {name : Name}
    {types : List SourceType} (typed : bigArgumentsTyped P name types = true)
    {values : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (big : ∀ pair ∈ types.zip values, pair.1 ≠ .other →
      ∀ ⦃address : CertiLean.Runtime.Address⦄, pair.2 = .heap address → state.BigAt address) :
    countedBigArguments P name values state :=
  bigParams_of_typedOn typed big

/-- `bigArgumentsTypedAt P marks name types`: `bigArgumentsTypedOn` at the locals that a body
`code` drops or passes at an index of a call that `marks` gives (`countedDecIds code ++
countedCallIdsAt marks code`). -/
def bigArgumentsTypedAt (P : List (Decl .impure)) (marks : Name → Option (List Nat)) (name : Name)
    (types : List SourceType) : Bool :=
  bigArgumentsTypedOn (fun code => countedDecIds code ++ countedCallIdsAt marks code) P name types

/-- **Values of their source types are big arguments.** When `bigArgumentsTyped P name types`
holds, values of `SourceReps types` in a state below its heap frontier are `countedBigArguments P
name` (`SourceReps.big`). -/
theorem countedBigArguments_of_sourceReps {P : List (Decl .impure)} {name : Name}
    {types : List SourceType} (typed : bigArgumentsTyped P name types = true)
    {values : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (reps : SourceReps types values state) (bounded : state.HeapBelowNext) :
    countedBigArguments P name values state :=
  countedBigArguments_of_typed typed (reps.big bounded)

/-- **Values of their source types are big arguments at a marking.** When
`bigArgumentsTypedAt P marks name types` holds, values of `SourceReps types` in a state below its
heap frontier are `countedBigArgumentsAt P marks name` (`SourceReps.big`, `bigParams_of_typedOn`).
For every module, marking, name, types, values and state. -/
theorem countedBigArgumentsAt_of_sourceReps {P : List (Decl .impure)}
    {marks : Name → Option (List Nat)} {name : Name} {types : List SourceType}
    (typed : bigArgumentsTypedAt P marks name types = true)
    {values : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (reps : SourceReps types values state) (bounded : state.HeapBelowNext) :
    countedBigArgumentsAt P marks name values state :=
  bigParams_of_typedOn typed (reps.big bounded)

/-- `deepArgumentsTyped P deep name types`: every declaration `d` of `P` named `name` with a body
`code` has a source type other than `other` in `types` at each parameter with the name of a local of
`deep d code` (`typedDrops`). -/
def deepArgumentsTyped (P : List (Decl .impure))
    (deep : Decl .impure → Code .impure → List (FVarId × Nat)) (name : Name)
    (types : List SourceType) : Bool :=
  P.all fun d => match d.value with
    | .code code =>
        !(d.name == name) || typedDrops ((deep d code).map (·.1)) d.params.toList types
    | .extern _ => true

/-- **Values of their source types are arguments at every depth.** When `deepArgumentsTyped P deep
name types` holds, values of `SourceReps types` in a state below its heap frontier are
`deepSetsArguments P deep name` (`SourceReps.big`, `State.BigParams.deep`). For every module, lists
of locals and depths, name, types, values and state. -/
theorem deepSetsArguments_of_sourceReps {P : List (Decl .impure)}
    {deep : Decl .impure → Code .impure → List (FVarId × Nat)} {name : Name}
    {types : List SourceType} (typed : deepArgumentsTyped P deep name types = true)
    {values : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (reps : SourceReps types values state) (bounded : state.HeapBelowNext) :
    deepSetsArguments P deep name values state := by
  intro d member same code value_eq
  have checked := List.all_eq_true.mp typed d member
  rw [value_eq] at checked
  simp only [same, beq_self_eq_true, Bool.not_true, Bool.false_or] at checked
  exact (CertiLean.Runtime.State.BigParams.of_typedDrops checked (reps.big bounded)).deep

/-- An instance of `bigArgumentsTyped`: the empty module, at every name and types. -/
example (name : Name) (types : List SourceType) : bigArgumentsTyped [] name types = true := rfl

/-- An instance of `bigArgumentsTypedAt`: the empty module, at every marking, name and types. -/
example (marks : Name → Option (List Nat)) (name : Name) (types : List SourceType) :
    bigArgumentsTypedAt [] marks name types = true := rfl

end CertiLean.CompCert.V318.Concrete.Runtime
