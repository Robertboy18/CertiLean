/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Assumption

public import CertiLean.Assumption
public import CertiLean.EndToEnd.Closing.Counted.StaticReached
public import CertiLean.EndToEnd.Closing.TableTyped
public import CertiLean.Simulation.Concrete.Closure.SpineEntry

/-!
# Arguments that represent Lean values of the parameter types

The claims state what the arguments of a call are in several forms: `ParametersOfTypes` (values
of the types of a type table), `ParametersRepresent` (values of a constructor of the layouts of a
type), `Runtime.SourceReps` (natural numbers, integers and scalars), `ParametersShaped` (values
of object shapes) and `ParametersSpines` (spine values). This module states one assumption from
which all of them follow, and proves the implications, for every table, type, state and list of
arguments:

* `ArgumentType`: the type of an argument, a natural number, an integer, an unboxed scalar, a
  type of a type table, or any type; `ArgumentType.Holds`: a value of it, in the runtime
  representation of `lean.h`;
* `ArgumentsRepresent table types state arguments`: position by position, each argument is a
  value of its type, a stated assumption (`@[certilean_assumption]`);
* `ArgumentType.ofTable`, `ArgumentType.ofSource`, `ArgumentType.ofContext` with
  `TypeTable.ofContext`: the argument types of the three premises, and
  `ArgumentsRepresent.ofTypes_iff`, `ArgumentsRepresent.sourceReps_iff` and
  `ArgumentsRepresent.represent_iff`: each premise is the assumption at those types;
* `ArgumentsRepresent.shaped`, `ArgumentsRepresent.spines`: the shapes and the spines that the
  types cover follow from it (`TypeTable.Covers`, `TypeTable.SpinesCovered`);
* `CountedReachedRuns.mono`, `CountedStaticReachedRuns.mono`: a claim at reached memories under a
  premise holds under every stronger premise, and under every equivalent one
  (`CountedReachedRuns.congr`, `CountedStaticReachedRuns.congr`); `CountedReachedRuns.ofTypes_assumed`,
  `CountedReachedRuns.represent_assumed`, `CountedReachedRuns.sourceReps_assumed` and
  `CountedStaticReachedRuns.sourceReps_assumed`: the claims at reached memories under the
  assumption in place of each premise, which imply the claims under the premise again (the
  premise is the assumption at those types);
* `ArgumentsModuleCallRefines`: the typed claim of the shaped route under the assumption;
  `TypedModuleCallRefines.assumed_iff` and `TableTypedModuleCallRefines.assumed_iff`: the typed
  claims under `ParametersRepresent` and `ParametersOfTypes` are it at their argument types, and
  `TypedModuleCallRefines.assumed`, `TableTypedModuleCallRefines.assumed` state them under it.

The premises that the typing of the arguments does not give stay premises: the reference counts
of the caller (`CountsReady`), the frontier of its heap (`State.HeapBelowNext`), big numbers at
parameters of other types (`countedBigArguments`), and the typed fields below a frontier of
`State.DeepParams`.
-/

@[expose] public section

namespace CertiLean.Simulation.Concrete.Heap

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime (SourceType SourceReps)
open CertiLean.CompCert.V318.Concrete.Runtime (ParametersSpines SpineConstructors)

/-- The type of an argument: any type (`any`), `Nat`, `Int`, a type whose values the compiled
code passes as unboxed scalars (`scalar`), or the type `type` of a type table (`object`). -/
inductive ArgumentType
  | any
  | nat
  | int
  | scalar
  | object (type : Nat)
  deriving DecidableEq, Repr

/-- `type.Holds table state value`: `value` is a value of `type` in `state`: at `nat` it
represents a natural number (`Source.Model.NatRep`: `lean_box(n)` below `2^63`, otherwise a big
number object), at `int` an integer (`Source.Model.IntRep`), at `scalar` it is a scalar value, at
`object type` a value of the type `type` of `table` (`TypeTable.Holds`); at `any` nothing is
asked. -/
def ArgumentType.Holds (table : TypeTable) (state : CertiLean.Runtime.State) :
    ArgumentType → CertiLean.Runtime.Value → Prop
  | .any, _ => True
  | .nat, value => ∃ number, Source.Model.NatRep state number value
  | .int, value => ∃ number, Source.Model.IntRep state number value
  | .scalar, value => ∃ scalar, value = .scalar scalar
  | .object type, value => table.Holds state.heap type value

/-- **The arguments represent Lean values of the parameter types.** Position by position
(`List.zip`), each argument of `arguments` is a value in `state` of its type in `types`
(`ArgumentType.Holds`): a natural number or an integer in the representation of `lean.h`, an
unboxed scalar, or a value of a type of `table`; extra types or arguments impose nothing.

It is assumed of the calls of compiled code at the types that certify gives the parameters: the
source types `Nat` and `Int`, the scalars of the compiled signature, and the table of the
inductive types that a body cases on, or of the parameters of a wrapper that forwards them to a
loop (`ClosureWrapperRootsRefines.assumed`), from the compiler's layouts of all their constructors,
whose tags the kernel checks (`table_constructors_<i>`). A caller whose code type-checks passes
values of those types: `lean.h` boxes a natural number below `2^63` and an integer of 32 bits
and keeps every other one in a big number object, normalized; a constructor without fields is
`lean_box(tag)` and every other one an object of its layout, whatever its reference count
(persistent and shared objects included); erased and irrelevant parameters have the type `any`.
A value made with `unsafeCast` at another type is not covered, and then the claim says nothing
about the call. -/
def ArgumentsRepresent (table : TypeTable) (types : List ArgumentType)
    (state : CertiLean.Runtime.State) (arguments : List CertiLean.Runtime.Value) : Prop :=
  ∀ pair ∈ types.zip arguments, pair.1.Holds table state pair.2

/-- An instance of `ArgumentsRepresent`: the natural number `0`, tagged, at the type `nat`, in the
empty state. -/
theorem ArgumentsRepresent.zero :
    ArgumentsRepresent [] [.nat] CertiLean.Runtime.State.empty [.tagged 0] := by
  intro pair member
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at member
  subst member
  exact ⟨0, .inl ⟨by decide, rfl⟩⟩

attribute [certilean_assumption ArgumentsRepresent.zero] ArgumentsRepresent

/-- `ArgumentsRepresent` at a type and an argument before the others. -/
theorem ArgumentsRepresent.cons_iff {table : TypeTable} {type : ArgumentType}
    {types : List ArgumentType} {state : CertiLean.Runtime.State}
    {argument : CertiLean.Runtime.Value} {arguments : List CertiLean.Runtime.Value} :
    ArgumentsRepresent table (type :: types) state (argument :: arguments) ↔
      type.Holds table state argument ∧ ArgumentsRepresent table types state arguments := by
  simp only [ArgumentsRepresent, List.zip_cons_cons, List.forall_mem_cons]

/-- `ArgumentsRepresent` holds of no argument. -/
theorem ArgumentsRepresent.nil_right {table : TypeTable} {types : List ArgumentType}
    {state : CertiLean.Runtime.State} : ArgumentsRepresent table types state [] := by
  intro pair member
  simp at member

/-- `ArgumentsRepresent` holds at no type. -/
theorem ArgumentsRepresent.nil_left {table : TypeTable} {state : CertiLean.Runtime.State}
    {arguments : List CertiLean.Runtime.Value} : ArgumentsRepresent table [] state arguments := by
  intro pair member
  simp at member

/-- The argument types of `ParametersOfTypes table types`: the type `object type` at a parameter
to which `types` gives the type index `type`, `any` at the others. -/
def ArgumentType.ofTable (types : TableContext) (parameters : List (Param .impure)) :
    List ArgumentType :=
  parameters.map fun parameter => (types parameter.fvarId).elim .any .object

/-- `ParametersOfTypes` at a parameter and an argument before the others. -/
theorem ParametersOfTypes.cons_iff {table : TypeTable} {types : TableContext}
    {heap : CertiLean.Runtime.Heap} {parameter : Param .impure}
    {parameters : List (Param .impure)} {argument : CertiLean.Runtime.Value}
    {arguments : List CertiLean.Runtime.Value} :
    ParametersOfTypes table types heap (parameter :: parameters) (argument :: arguments) ↔
      (∀ type, types parameter.fvarId = some type → table.Holds heap type argument) ∧
        ParametersOfTypes table types heap parameters arguments := by
  constructor
  · intro typed
    exact ⟨typed (index := 0) rfl rfl, fun index _ _ parameterAt argumentAt =>
      typed (index := index + 1) parameterAt argumentAt⟩
  · rintro ⟨first, rest⟩ (_ | index) parameter' argument' parameterAt argumentAt
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at parameterAt argumentAt
      subst parameterAt argumentAt
      exact first
    · exact rest parameterAt argumentAt

/-- **Values of the types of a table are the assumption at their types.** `ParametersOfTypes
table types` is `ArgumentsRepresent table` at the argument types `ArgumentType.ofTable types` of
the parameters, in every state. -/
theorem ArgumentsRepresent.ofTypes_iff {table : TypeTable} {types : TableContext}
    {state : CertiLean.Runtime.State} :
    ∀ {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value},
      ParametersOfTypes table types state.heap parameters arguments ↔
        ArgumentsRepresent table (ArgumentType.ofTable types parameters) state arguments
  | [], _ => ⟨fun _ => nil_left, fun _ _ _ _ parameterAt => by simp at parameterAt⟩
  | _ :: _, [] => ⟨fun _ => nil_right, fun _ _ _ _ _ argumentAt => by simp at argumentAt⟩
  | parameter :: parameters, argument :: arguments => by
      rw [ParametersOfTypes.cons_iff, ArgumentType.ofTable, List.map_cons, cons_iff,
        ← ArgumentType.ofTable, ofTypes_iff]
      refine and_congr_left' ?_
      cases found : types parameter.fvarId with
      | none => simp [ArgumentType.Holds]
      | some type => simp [ArgumentType.Holds]

/-- The argument type of a source type: `nat`, `int` and `scalar` at themselves, `any` at
`other`. -/
def ArgumentType.ofSource : SourceType → ArgumentType
  | .nat => .nat
  | .int => .int
  | .other => .any
  | .scalar => .scalar

/-- **Values of the source types are the assumption at their types.** `SourceReps types` is
`ArgumentsRepresent table` at the argument types of the source types, at every table and in every
state. -/
theorem ArgumentsRepresent.sourceReps_iff {table : TypeTable} {state : CertiLean.Runtime.State} :
    ∀ {types : List SourceType} {arguments : List CertiLean.Runtime.Value},
      SourceReps types arguments state ↔
        ArgumentsRepresent table (types.map ArgumentType.ofSource) state arguments
  | [], _ => ⟨fun _ => nil_left, fun _ _ member => by simp at member⟩
  | _ :: _, [] => ⟨fun _ => nil_right, fun _ _ member => by simp at member⟩
  | type :: types, argument :: arguments => by
      rw [List.map_cons, cons_iff, ← sourceReps_iff]
      simp only [SourceReps, List.zip_cons_cons, List.forall_mem_cons]
      refine and_congr_left' ?_
      cases type <;> rfl

/-- The type table of a type context at the parameters `parameters`: the type `i` has the layouts
that the context gives the `i`-th parameter, none when it gives none, each without typed
positions. -/
def TypeTable.ofContext (types : TypeContext) (parameters : List (Param .impure)) : TypeTable :=
  parameters.map fun parameter => ((types parameter.fvarId).getD []).map (·, [])

/-- The argument types of `ParametersRepresent types` at the parameters `parameters` from the
position `index`: the type `object (index + i)` at the `i`-th parameter when `types` gives it
layouts, `any` otherwise. -/
def ArgumentType.ofContext (types : TypeContext) (index : Nat) :
    List (Param .impure) → List ArgumentType
  | [] => []
  | parameter :: parameters =>
      (if (types parameter.fvarId).isSome then .object index else .any) ::
        ofContext types (index + 1) parameters

/-- A value of a type of a table whose layouts have no typed positions is a value of a
constructor of one of its layouts (`ConstructorLayout.Represents`). -/
theorem TypeTable.holds_iff_represents {table : TypeTable} {heap : CertiLean.Runtime.Heap}
    {type : Nat} {value : CertiLean.Runtime.Value}
    (leaves : ∀ entry ∈ table.entries type, entry.2 = []) :
    table.Holds heap type value ↔ ∃ entry ∈ table.entries type, entry.1.Represents heap value := by
  constructor
  · intro holds
    cases holds with
    | tagged _ layout children member objectFields usizeFields scalarBytes =>
        exact ⟨(layout, children), member, .inl ⟨objectFields, usizeFields, scalarBytes, rfl⟩⟩
    | heap _ address object lookup layout children member matched =>
        exact ⟨(layout, children), member, .inr ⟨address, object, rfl, lookup, matched⟩⟩
  · rintro ⟨⟨layout, children⟩, member, ⟨objectFields, usizeFields, scalarBytes, rfl⟩ |
      ⟨address, object, rfl, lookup, matched⟩⟩
    · exact .tagged type layout children member objectFields usizeFields scalarBytes
    · refine .heap type address object lookup layout children member matched ?_
      intro _ _ _ _ index child _ childMember
      have empty : children = [] := leaves _ member
      rw [empty] at childMember
      cases childMember

/-- `ParametersRepresent types` is `ArgumentsRepresent table` at `ArgumentType.ofContext types
index` for every table whose type `index + i` has the layouts that `types` gives the `i`-th
parameter, without typed positions. -/
theorem ArgumentsRepresent.represent_iff_at {types : TypeContext} {table : TypeTable}
    {state : CertiLean.Runtime.State} :
    ∀ {index : Nat} {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value},
      (∀ position parameter, parameters[position]? = some parameter →
        table.entries (index + position) = ((types parameter.fvarId).getD []).map (·, [])) →
      (ParametersRepresent types state.heap parameters arguments ↔
        ArgumentsRepresent table (ArgumentType.ofContext types index parameters) state arguments)
  | _, [], _, _ => ⟨fun _ => nil_left, fun _ => by simp [ParametersRepresent]⟩
  | _, _ :: _, [], _ => ⟨fun _ => nil_right, fun _ => by simp [ParametersRepresent]⟩
  | index, parameter :: parameters, argument :: arguments, entries => by
      rw [ArgumentType.ofContext, cons_iff, ← represent_iff_at (index := index + 1)
        fun position parameter' found => by
          rw [Nat.add_right_comm, Nat.add_assoc]
          exact entries (position + 1) parameter' found]
      simp only [ParametersRepresent]
      refine and_congr_left' ?_
      have first := entries 0 parameter rfl
      rw [Nat.add_zero] at first
      cases found : types parameter.fvarId with
      | none => simp [ArgumentType.Holds]
      | some layouts =>
          rw [found] at first
          simp only [Option.isSome_some, ite_true, ArgumentType.Holds,
            TypeTable.holds_iff_represents (fun entry member => by
              rw [first] at member
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
              rfl), first]
          simp only [Option.getD_some, List.mem_map, forall_eq', Option.some.injEq]
          constructor
          · rintro ⟨layout, member, represents⟩
            exact ⟨(layout, []), ⟨layout, member, rfl⟩, represents⟩
          · rintro ⟨_, ⟨layout, member, rfl⟩, represents⟩
            exact ⟨layout, member, represents⟩

/-- **Values of constructors of the type layouts are the assumption at their types.**
`ParametersRepresent types` is `ArgumentsRepresent` at the table `TypeTable.ofContext types` of
the parameters and the argument types `ArgumentType.ofContext types 0`, in every state. -/
theorem ArgumentsRepresent.represent_iff {types : TypeContext}
    {state : CertiLean.Runtime.State} {parameters : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} :
    ParametersRepresent types state.heap parameters arguments ↔
      ArgumentsRepresent (TypeTable.ofContext types parameters)
        (ArgumentType.ofContext types 0 parameters) state arguments :=
  represent_iff_at fun position parameter found => by
    simp [TypeTable.entries, TypeTable.ofContext, found]

/-- **Arguments of their types are shaped.** When the type indices `types` cover `shapes` at the
parameters (`TypeTable.Covers`), arguments of `ArgumentsRepresent` at the argument types
`ArgumentType.ofTable types` have the parameter shapes (`ParametersOfTypes.shaped`). -/
theorem ArgumentsRepresent.shaped {table : TypeTable} {types : TableContext}
    {shapes : ShapeContext} {state : CertiLean.Runtime.State}
    {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
    (covers : table.Covers types shapes parameters = true)
    (represent : ArgumentsRepresent table (ArgumentType.ofTable types parameters) state
      arguments) :
    ParametersShaped shapes state.heap parameters arguments :=
  ParametersOfTypes.shaped covers (ofTypes_iff.mpr represent)

/-- `table.SpinesCovered spines parameters types`: every parameter with positions `indices` in
`spines` has a type `object type` in `types`, at its position, whose layouts are a tree at
`indices` (`TypeTable.CoversShape` of the tree shape of all its layouts). -/
def TypeTable.SpinesCovered (table : TypeTable) (spines : List (FVarId × List Nat)) :
    List (Param .impure) → List ArgumentType → Bool
  | [], _ => true
  | parameter :: parameters, [] =>
      (spines.all fun entry => entry.1.name != parameter.fvarId.name) &&
        table.SpinesCovered spines parameters []
  | parameter :: parameters, type :: types =>
      (spines.all fun entry => entry.1.name != parameter.fvarId.name || match type with
        | .object index =>
            table.CoversShape index (.tree ((table.entries index).map (·.1)) entry.2)
        | _ => false) &&
        table.SpinesCovered spines parameters types

/-- **Arguments of their types are spine values.** When the types `types` of the parameters cover
`spines` (`TypeTable.SpinesCovered`), arguments of `ArgumentsRepresent table types` are spine
values at the positions of their parameters (`TypeTable.Holds.tree`,
`SpineConstructors.of_treeHolds`). -/
theorem ArgumentsRepresent.spines {table : TypeTable} {spines : List (FVarId × List Nat)}
    {state : CertiLean.Runtime.State} :
    ∀ {parameters : List (Param .impure)} {types : List ArgumentType}
      {arguments : List CertiLean.Runtime.Value},
      table.SpinesCovered spines parameters types = true →
      ArgumentsRepresent table types state arguments →
      ParametersSpines spines state parameters arguments
  | [], _, _, _, _ => fun _ _ member => by simp at member
  | _ :: _, _, [], _, _ => fun _ _ member => by simp at member
  | parameter :: parameters, [], argument :: arguments, covered, _ => by
      simp only [TypeTable.SpinesCovered, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
        ne_eq] at covered
      intro parameter' argument' member indices spined
      rw [List.zip_cons_cons, List.mem_cons] at member
      rcases member with same | member
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        exact absurd rfl (covered.1 _ spined)
      · exact ArgumentsRepresent.spines covered.2 nil_left parameter' argument' member indices
          spined
  | parameter :: parameters, type :: types, argument :: arguments, covered, represent => by
      simp only [TypeTable.SpinesCovered, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        bne_iff_ne, ne_eq] at covered
      obtain ⟨first, rest⟩ := cons_iff.mp represent
      intro parameter' argument' member indices spined
      rw [List.zip_cons_cons, List.mem_cons] at member
      rcases member with same | member
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        rcases covered.1 _ spined with named | tree
        · exact absurd rfl named
        · cases type with
          | object index =>
              exact SpineConstructors.of_treeHolds rfl (TypeTable.Holds.tree first tree)
          | _ => cases tree
      · exact ArgumentsRepresent.spines covered.2 rest parameter' argument' member indices spined

end CertiLean.Simulation.Concrete.Heap

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **A claim at reached memories under a stronger premise.** `CountedReachedRuns` at the premise
`pre` gives it at every premise `pre'` that implies `pre`. -/
theorem CountedReachedRuns.mono {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {pre pre' : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (runs : CountedReachedRuns program runtime projectionIds primitives entries function
      declaration code pre)
    (implies : ∀ arguments state, pre' arguments state → pre arguments state) :
    CountedReachedRuns program runtime projectionIds primitives entries function declaration
      code pre' :=
  fun arguments state entryState result bodyState typed holds =>
    runs arguments state entryState result bodyState typed (implies arguments state holds)

/-- **A claim at reached memories with statics under a stronger premise.**
`CountedStaticReachedRuns` at the premise `pre` gives it at every premise `pre'` that implies
`pre`. -/
theorem CountedStaticReachedRuns.mono {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {pre pre' : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (runs : CountedStaticReachedRuns program runtime projectionIds primitives entries warm
      function declaration code pre)
    (implies : ∀ arguments state, pre' arguments state → pre arguments state) :
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code pre' :=
  fun arguments state entryState result bodyState typed holds =>
    runs arguments state entryState result bodyState typed (implies arguments state holds)

/-- **Claims at reached memories under equivalent premises are equivalent.** With the
equivalences `ArgumentsRepresent.ofTypes_iff`, `ArgumentsRepresent.represent_iff` and
`ArgumentsRepresent.sourceReps_iff`, a claim under the assumption is the claim under the premise
it replaces. -/
theorem CountedReachedRuns.congr {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {pre pre' : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (same : ∀ arguments state, pre arguments state ↔ pre' arguments state) :
    CountedReachedRuns program runtime projectionIds primitives entries function declaration
      code pre ↔
    CountedReachedRuns program runtime projectionIds primitives entries function declaration
      code pre' :=
  ⟨fun runs => runs.mono fun arguments state => (same arguments state).mpr,
    fun runs => runs.mono fun arguments state => (same arguments state).mp⟩

/-- **Claims at reached memories with statics under equivalent premises are equivalent.** -/
theorem CountedStaticReachedRuns.congr {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {pre pre' : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (same : ∀ arguments state, pre arguments state ↔ pre' arguments state) :
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code pre ↔
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code pre' :=
  ⟨fun runs => runs.mono fun arguments state => (same arguments state).mpr,
    fun runs => runs.mono fun arguments state => (same arguments state).mp⟩

open CertiLean.Simulation.Concrete.Heap

/-- **A claim at reached memories under the assumption, from the premise `ParametersOfTypes`.**
At the argument types `ArgumentType.ofTable types parameters` the assumption is the premise
(`ArgumentsRepresent.ofTypes_iff`), so the claim holds under it. -/
theorem CountedReachedRuns.ofTypes_assumed {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {table : TypeTable} {types : TableContext} {parameters : List (Param .impure)}
    (runs : CountedReachedRuns program runtime projectionIds primitives entries function
      declaration code fun arguments state =>
        ParametersOfTypes table types state.heap parameters arguments) :
    CountedReachedRuns program runtime projectionIds primitives entries function declaration code
      fun arguments state =>
        ArgumentsRepresent table (ArgumentType.ofTable types parameters) state arguments :=
  (CountedReachedRuns.congr fun _ _ => ArgumentsRepresent.ofTypes_iff).mp runs

/-- **A claim at reached memories under the assumption, from the premise
`ParametersRepresent`.** At the table `TypeTable.ofContext types parameters` and the argument
types `ArgumentType.ofContext types 0 parameters` the assumption is the premise
(`ArgumentsRepresent.represent_iff`), so the claim holds under it. -/
theorem CountedReachedRuns.represent_assumed {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {types : TypeContext} {parameters : List (Param .impure)}
    (runs : CountedReachedRuns program runtime projectionIds primitives entries function
      declaration code fun arguments state =>
        ParametersRepresent types state.heap parameters arguments) :
    CountedReachedRuns program runtime projectionIds primitives entries function declaration code
      fun arguments state =>
        ArgumentsRepresent (TypeTable.ofContext types parameters)
          (ArgumentType.ofContext types 0 parameters) state arguments :=
  (CountedReachedRuns.congr fun _ _ => ArgumentsRepresent.represent_iff).mp runs

/-- **A claim at reached memories under the assumption, from the premise `SourceReps`.** At the
argument types `types.map ArgumentType.ofSource` the assumption is the premise, at every table
(`ArgumentsRepresent.sourceReps_iff`; the table `[]`), so the claim holds under it. -/
theorem CountedReachedRuns.sourceReps_assumed {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {types : List CertiLean.Runtime.SourceType}
    (runs : CountedReachedRuns program runtime projectionIds primitives entries function
      declaration code (CertiLean.Runtime.SourceReps types)) :
    CountedReachedRuns program runtime projectionIds primitives entries function declaration code
      fun arguments state =>
        ArgumentsRepresent [] (types.map ArgumentType.ofSource) state arguments :=
  (CountedReachedRuns.congr fun _ _ => ArgumentsRepresent.sourceReps_iff).mp runs

/-- **A claim at reached memories with statics under the assumption, from the premise
`SourceReps`** (`ArgumentsRepresent.sourceReps_iff`, at the table `[]`). -/
theorem CountedStaticReachedRuns.sourceReps_assumed {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {types : List CertiLean.Runtime.SourceType}
    (runs : CountedStaticReachedRuns program runtime projectionIds primitives entries warm
      function declaration code (CertiLean.Runtime.SourceReps types)) :
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code fun arguments state =>
        ArgumentsRepresent [] (types.map ArgumentType.ofSource) state arguments :=
  (CountedStaticReachedRuns.congr fun _ _ => ArgumentsRepresent.sourceReps_iff).mp runs

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- A call with all its parameters, under an arbitrary condition on the source
state and arguments. The representation claim below chooses one such condition. -/
def ModuleCallUnder
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) (pre : Runtime.State → List Runtime.Value → Prop) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    pre state arguments →
    bindParams (Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState code
        (.returned result bodyState) →
    ClightCallRun program runtime projectionIds function (GeneratedValueType · declaration.type)
      arguments state (Source.Model.leave state bodyState) result

/-- With no erased parameters, every call of the selected body already supplies
the arguments of the Clight call. No information from the precondition is needed. -/
theorem ModuleCallUnder.of_selected {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {function : Clight.Function} {d : Decl .impure} {code : Code .impure}
    (runs : EndToEnd.ModuleCallRefinesAt program runtime ids P function d code)
    (check : d.params.toList.all (fun p => !p.type.isVoid) = true)
    (pre : Runtime.State → List Runtime.Value → Prop) :
    ModuleCallUnder program runtime ids Source.Model.prims P function d code pre :=
  fun args s entry last result typed _ => runs.allArguments check args s entry result last typed

/--
`ArgumentsModuleCallRefines program runtime projectionIds primitives table types P function
declaration code`: `TypedModuleCallRefines` and `TableTypedModuleCallRefines` with the assumption
`ArgumentsRepresent table types` in place of `ParametersRepresent` and `ParametersOfTypes`: for
every list of arguments `arguments` with the generated types of the parameters of `declaration`
that represent values of the argument types `types` over `table` in a source state `state`, every
binding `entryState` of the parameters to `arguments` in the frame `Source.Model.enter state` and
every run of `code` from `entryState` to `result` in `bodyState`, both in the model of the closed
calls of the module `P` over `primitives`, give a `ClightCallRun` of `function` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of
`declaration.type`.
-/
def ArgumentsModuleCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (table : TypeTable)
    (types : List ArgumentType)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ModuleCallUnder program runtime projectionIds primitives P function declaration code
    (ArgumentsRepresent table types)

/-- **The typed claim is the claim under the assumption** at the table
`TypeTable.ofContext types` and the argument types `ArgumentType.ofContext types 0` of the
parameters (`ArgumentsRepresent.represent_iff`). -/
theorem TypedModuleCallRefines.assumed_iff {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {types : TypeContext} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure} :
    TypedModuleCallRefines program runtime projectionIds primitives types P function declaration
        code ↔
      ArgumentsModuleCallRefines program runtime projectionIds primitives
        (TypeTable.ofContext types declaration.params.toList)
        (ArgumentType.ofContext types 0 declaration.params.toList) P function declaration code :=
  ⟨fun refines arguments state entryState bodyState result typed represent =>
      refines arguments state entryState bodyState result typed
        (ArgumentsRepresent.represent_iff.mpr represent),
    fun refines arguments state entryState bodyState result typed represent =>
      refines arguments state entryState bodyState result typed
        (ArgumentsRepresent.represent_iff.mp represent)⟩

/-- **The typed claim under the assumption** (`TypedModuleCallRefines.assumed_iff`). -/
theorem TypedModuleCallRefines.assumed {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {types : TypeContext} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : TypedModuleCallRefines program runtime projectionIds primitives types P function
      declaration code) :
    ArgumentsModuleCallRefines program runtime projectionIds primitives
      (TypeTable.ofContext types declaration.params.toList)
      (ArgumentType.ofContext types 0 declaration.params.toList) P function declaration code :=
  assumed_iff.mp refines

/-- **The table-typed claim is the claim under the assumption** at the argument types
`ArgumentType.ofTable types` of the parameters, at its table (`ArgumentsRepresent.ofTypes_iff`). -/
theorem TableTypedModuleCallRefines.assumed_iff {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {table : TypeTable} {types : TableContext}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} :
    TableTypedModuleCallRefines program runtime projectionIds primitives table types P function
        declaration code ↔
      ArgumentsModuleCallRefines program runtime projectionIds primitives table
        (ArgumentType.ofTable types declaration.params.toList) P function declaration code :=
  ⟨fun refines arguments state entryState bodyState result typed represent =>
      refines arguments state entryState bodyState result typed
        (ArgumentsRepresent.ofTypes_iff.mpr represent),
    fun refines arguments state entryState bodyState result typed represent =>
      refines arguments state entryState bodyState result typed
        (ArgumentsRepresent.ofTypes_iff.mp represent)⟩

/-- **The table-typed claim under the assumption** (`TableTypedModuleCallRefines.assumed_iff`). -/
theorem TableTypedModuleCallRefines.assumed {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {table : TypeTable} {types : TableContext}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : TableTypedModuleCallRefines program runtime projectionIds primitives table types P
      function declaration code) :
    ArgumentsModuleCallRefines program runtime projectionIds primitives table
      (ArgumentType.ofTable types declaration.params.toList) P function declaration code :=
  assumed_iff.mp refines

end CertiLean.CompCert.V318.Concrete.Runtime
