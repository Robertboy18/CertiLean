/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.ApplicationLet
public import CertiLean.Simulation.Concrete.Heap.Counted.ObjTag

import all Lean.Compiler.LCNF.Basic

/-!
# The tag of an object `cases` that its source execution selects

`lean_obj_tag(x)` returns 32 bits, and a boxed scalar can hold a payload of 63 bits, so the callee
agrees with the source tag only below `2 ^ 32` (`ObjectTagDiscriminant`). A simulation of
`cases x` receives the source execution, in which the tag of `x` selects an arm
(`TagSelected`). When every arm names a constructor with an index below `2 ^ 32`, that selection
bounds the tag (`TagSelected.objectTagDiscriminant`), and no premise on the values of `x` is left.

* `LocatedRecursiveWith.of_execution`: a simulation whose entry premise contains the source
  execution is one without it.
* `TagsBounded small context known code` (checked by `boundedTags`): every object `cases` of `code`
  has only such arms or is on a local of `known`, or the values are bounded (`small = true`);
  `TagsBounded.discriminant` gives the premise of `of_selectedTag` at each `cases`.
* `LocatedRecursiveWith.of_selectedTag`: the constructor premise on `x` is needed only where the tag
  of `x` selects an arm.
* `tagSelected_of_exec`: in a source execution of `cases x`, the tag of the value of
  `x` selects an arm.

Every program, frame, code, Clight tail and lexical root.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain

/-- The case tag of `value` in `state` selects one of `alternatives`. -/
def TagSelected (alternatives : List (Alt .impure)) (state : Runtime.State)
    (value : Runtime.Value) : Prop :=
  ∃ tag body, value.caseTag? state = some tag ∧ selectAlt? tag alternatives = some body

/-- Every alternative names a constructor whose index is below `2 ^ 32`: there is no default arm. -/
def constructorArms (alternatives : List (Alt .impure)) : Bool :=
  alternatives.all fun
    | .ctorAlt info _ => decide (info.cidx < 2 ^ 32)
    | _ => false

/-- A tag that selects one of `alternatives`, all of which name constructors with an index below
`2 ^ 32`, is below `2 ^ 32`. -/
theorem selectAlt?_lt_of_constructorArms {tag : Nat} {body : Code .impure} :
    ∀ {alternatives : List (Alt .impure)}, constructorArms alternatives = true →
      selectAlt? tag alternatives = some body → tag < 2 ^ 32 := by
  have default : ∀ {alternatives : List (Alt .impure)}, constructorArms alternatives = true →
      findDefaultBody? alternatives = none := by
    intro alternatives arms
    induction alternatives with
    | nil => rfl
    | cons alternative alternatives induction =>
      simp only [constructorArms, List.all_cons, Bool.and_eq_true] at arms
      cases alternative with
      | alt _ _ _ impossible => cases impossible
      | ctorAlt info code => exact induction arms.2
      | default code => simp at arms
  have constructor : ∀ {alternatives : List (Alt .impure)}, constructorArms alternatives = true →
      findCtorBody? tag alternatives = some body → tag < 2 ^ 32 := by
    intro alternatives arms found
    induction alternatives with
    | nil => cases found
    | cons alternative alternatives induction =>
      simp only [constructorArms, List.all_cons, Bool.and_eq_true] at arms
      cases alternative with
      | alt _ _ _ impossible => cases impossible
      | ctorAlt info code =>
        by_cases hit : info.cidx = tag
        · exact hit ▸ of_decide_eq_true arms.1
        · simp only [findCtorBody?, hit, ↓reduceIte] at found
          exact induction arms.2 found
      | default code => simp at arms
  intro alternatives arms selection
  unfold selectAlt? at selection
  split at selection
  · next found => exact constructor arms (by cases selection; exact found)
  · rw [default arms] at selection
    cases selection

/-- `ConstructorValue small state value`: at `small = true`, `value` is a constructor value for
`lean_obj_tag` (`ObjectTagDiscriminant`: a boxed scalar below `2 ^ 32` or a constructor object); at
`small = false`, a boxed scalar of any size is allowed too, such as a boxed `Nat` of 63 bits. -/
def ConstructorValue (small : Bool) (state : Runtime.State) (value : Runtime.Value) : Prop :=
  match small with
  | true => ObjectTagDiscriminant state value
  | false => (∃ payload, value = .tagged payload) ∨ ObjectTagDiscriminant state value

/-- A `ConstructorValue` stays one in a state that keeps it as a constructor value for
`lean_obj_tag`. -/
theorem ConstructorValue.map {small : Bool} {state later : Runtime.State} {value : Runtime.Value}
    (keeps : ObjectTagDiscriminant state value → ObjectTagDiscriminant later value)
    (held : ConstructorValue small state value) : ConstructorValue small later value := by
  cases small
  · exact held.imp id keeps
  · exact keeps held

/-- A `ConstructorValue` whose tag selects one of `alternatives`, all naming constructors with an
index below `2 ^ 32`, is a constructor value for `lean_obj_tag`: a boxed scalar that is no index of
an arm selects none. -/
theorem TagSelected.objectTagDiscriminant {small : Bool} {alternatives : List (Alt .impure)}
    {state : Runtime.State} {value : Runtime.Value}
    (selected : TagSelected alternatives state value)
    (arms : constructorArms alternatives = true)
    (constructor : ConstructorValue small state value) : ObjectTagDiscriminant state value := by
  cases small
  · rcases constructor with ⟨payload, rfl⟩ | constructor
    · obtain ⟨tag, body, tagRead, selection⟩ := selected
      cases tagRead
      exact .tagged _ (selectAlt?_lt_of_constructorArms arms selection)
    · exact constructor
  · exact constructor

/-- The check that the tag of every object `cases` of a body outside the bodies of its join points
is bounded by its arms, with at most `fuel` nested nodes: each `cases` is on a local of no object
type, has only constructor arms (`constructorArms`), or is on a local of `known`, which no `let`
writes. -/
def boundedTags (context : Direct.Context) (known : FVarId → Bool) : Nat → Code .impure → Bool
  | 0, _ => false
  | fuel + 1, .cases (.mk _ _ discriminant ⟨alternatives⟩) =>
      (constructorArms alternatives || known discriminant ||
        (match context.localType discriminant with
          | some type => !Direct.isObjectType type
          | none => true)) &&
        alternatives.all fun alternative => boundedTags context known fuel alternative.getCode
  | fuel + 1, .let declaration next =>
      !known declaration.fvarId && boundedTags context known fuel next
  | fuel + 1, .inc _ _ _ _ next => boundedTags context known fuel next
  | fuel + 1, .dec _ _ _ _ _ next => boundedTags context known fuel next
  | fuel + 1, .jp _ next => boundedTags context known fuel next
  | _ + 1, _ => true

/-- `TagsBounded small context known code`: the tag of every object `cases` of `code` outside the
bodies of its join points is below `2 ^ 32`, by the values (`small = true`) or by the arms and the
locals of `known` (`boundedTags`). -/
def TagsBounded (small : Bool) (context : Direct.Context) (known : FVarId → Bool)
    (code : Code .impure) : Prop :=
  small = true ∨ ∃ fuel, boundedTags context known fuel code = true

namespace TagsBounded

variable {small : Bool} {context : Direct.Context} {known : FVarId → Bool}

/-- The arms of a `cases` of bounded tags have bounded tags. -/
theorem arm {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    (bounded : TagsBounded small context known
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)))
    {alternative : Alt .impure} (member : alternative ∈ alternatives) :
    TagsBounded small context known alternative.getCode := by
  refine bounded.imp id fun ⟨fuel, checked⟩ => ?_
  cases fuel with
  | zero => cases checked
  | succ fuel =>
    simp only [boundedTags, Bool.and_eq_true, List.all_eq_true] at checked
    exact ⟨fuel, checked.2 alternative member⟩

/-- The code after a `let` of bounded tags has bounded tags. -/
theorem next {declaration : LetDecl .impure} {code : Code .impure}
    (bounded : TagsBounded small context known (.let declaration code)) :
    TagsBounded small context known code := by
  refine bounded.imp id fun ⟨fuel, checked⟩ => ?_
  cases fuel with
  | zero => cases checked
  | succ fuel => exact ⟨fuel, (Bool.and_eq_true _ _ ▸ checked).2⟩

/-- A `let` before a code whose tags are bounded by `known` writes no local of `known`. -/
theorem unknown {declaration : LetDecl .impure} {code : Code .impure}
    (bounded : TagsBounded small context known (.let declaration code)) :
    small = true ∨ known declaration.fvarId = false := by
  refine bounded.imp id fun ⟨fuel, checked⟩ => ?_
  cases fuel with
  | zero => cases checked
  | succ fuel =>
    simp only [boundedTags, Bool.and_eq_true, Bool.not_eq_true'] at checked
    exact checked.1

/-- The code after an `inc` of bounded tags has bounded tags. -/
theorem increment {x : FVarId} {count : Nat} {check persistent : Bool} {code : Code .impure}
    (bounded : TagsBounded small context known (.inc x count check persistent code)) :
    TagsBounded small context known code := by
  refine bounded.imp id fun ⟨fuel, checked⟩ => ?_
  cases fuel with
  | zero => cases checked
  | succ fuel => exact ⟨fuel, checked⟩

/-- The code after a `dec` of bounded tags has bounded tags. -/
theorem decrement {x : FVarId} {count : Nat} {check persistent : Bool} {objects : Option Nat}
    {code : Code .impure}
    (bounded : TagsBounded small context known (.dec x count check persistent objects code)) :
    TagsBounded small context known code := by
  refine bounded.imp id fun ⟨fuel, checked⟩ => ?_
  cases fuel with
  | zero => cases checked
  | succ fuel => exact ⟨fuel, checked⟩

/-- The code after a join point declaration of bounded tags has bounded tags. -/
theorem joinNext {declaration : FunDecl .impure} {code : Code .impure}
    (bounded : TagsBounded small context known (.jp declaration code)) :
    TagsBounded small context known code := by
  refine bounded.imp id fun ⟨fuel, checked⟩ => ?_
  cases fuel with
  | zero => cases checked
  | succ fuel => exact ⟨fuel, checked⟩

/-- **The discriminant of an object `cases` of bounded tags is a constructor value.** A
`ConstructorValue` of the discriminant whose tag selects an arm (`TagSelected`) is one for
`lean_obj_tag`, when the locals of `known` hold such values (`knownTagged`). -/
theorem discriminant {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)} {type : Expr} {state : Runtime.State}
    {value : Runtime.Value}
    (bounded : TagsBounded small context known
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)))
    (lookup : context.localType discriminant = some type)
    (objectType : Direct.isObjectType type = true)
    (knownTagged : known discriminant = true → ObjectTagDiscriminant state value)
    (held : ConstructorValue small state value)
    (selected : TagSelected alternatives state value) : ObjectTagDiscriminant state value := by
  rcases bounded with rfl | ⟨fuel, checked⟩
  · exact held
  cases fuel with
  | zero => cases checked
  | succ fuel =>
    simp only [boundedTags, lookup, objectType, Bool.not_true, Bool.or_false, Bool.and_eq_true,
      Bool.or_eq_true] at checked
    exact checked.1.elim (fun arms => selected.objectTagDiscriminant arms held) knownTagged

end TagsBounded

/-- In a source execution of `cases x`, the tag of the value of `x` selects an arm. -/
theorem tagSelected_of_exec {primitives : Runtime.Primitives} {joins : JoinEnv}
    {state : Runtime.State} {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)} {result : ExecResult (Runtime.model primitives)}
    {value : Runtime.Value}
    (execution : Exec (Runtime.model primitives) joins state
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) result)
    (read : state.read discriminant = some value) : TagSelected alternatives state value := by
  obtain ⟨found, tag, body, foundRead, tagRead, selection, _⟩ :=
    (Exec.cases_iff _ _ _ _ _).mp execution
  obtain rfl : found = value := Option.some.inj (foundRead.symm.trans read)
  exact ⟨tag, body, Runtime.Value.caseTag?_of_readTag? tagRead, selection⟩

/-- A simulation of `code` that may use the source execution it simulates as an entry premise is
one without that premise: every simulation receives the execution. -/
theorem LocatedRecursiveWith.of_execution
    {frame : Option RootFrame} {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (recursive : LocatedRecursiveWith frame invariant program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation code clightTail root
      ((fun _ state _ => Exec (Runtime.model primitives) sourceJoins state code sourceResult) ::
        premises)) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root premises := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩ <;>
    rcases invariant with _ | invariant
  · intro _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed extends_ execution =>
      withEntryPremises_iff.mp (recursive located execution) held typed extends_ execution
  · intro _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed invariantHeld extends_ execution =>
      withEntryPremises_iff.mp (recursive located execution) held typed invariantHeld extends_
        execution
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed extends_ preserved execution =>
      withEntryPremises_iff.mp (recursive valid avoids below unreserved located execution) held
        typed extends_ preserved execution
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed invariantHeld extends_ preserved execution =>
      withEntryPremises_iff.mp (recursive valid avoids below unreserved located execution) held
        typed invariantHeld extends_ preserved execution

section

variable
    {frame : Option RootFrame} {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {first : BlockAllocation → Runtime.State → Memory.State → Prop}
    {rest : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {fact stronger : Runtime.State → Prop}

/-- At an actual translated execution point the source heap is well formed.
Use that invariant when deriving an entry fact from the branch that ran. -/
theorem LocatedRecursiveWith.of_fact_imp
    (recursive : LocatedRecursiveWith frame invariant program runtime primitives projectionIds
     directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root
      (first :: (fun _ state _ => fact state) :: rest))
    (implies : ∀ state, state.WellFormed RuntimeLimits.lean64 → stronger state → fact state) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root
      (first :: (fun _ state _ => stronger state) :: rest) := by
  have convert (allocation : BlockAllocation) (state : Runtime.State) (memory : Memory.State)
      (valid : state.WellFormed RuntimeLimits.lean64)
      (held : ∀ p ∈ first :: (fun _ s _ => stronger s) :: rest, p allocation state memory) :
      ∀ p ∈ first :: (fun _ s _ => fact s) :: rest, p allocation state memory := by
    intro premise member
    rcases List.mem_cons.mp member with rfl | member
    · exact held _ List.mem_cons_self
    rcases List.mem_cons.mp member with rfl | member
    · exact implies _ valid (held _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · intro _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held =>
        withEntryPremises_iff.mp (recursive located)
          (convert _ _ _ located.entry.invariant.state.runtime.sourceWellFormed held)
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held =>
      withEntryPremises_iff.mp (recursive valid avoids below unreserved located)
        (convert _ _ _ located.entry.invariant.state.runtime.sourceWellFormed held)

end

/-- **The tag premise of `cases x` holds at the selected tags only.** A simulation of `cases x`
follows from one at some stronger fact at which every value of `x` is a constructor value, when
that holds at `fact` for the values whose tag selects an arm (`TagSelected`): the stronger fact
adds the source execution (`LocatedRecursiveWith.of_execution`). -/
theorem LocatedRecursiveWith.of_selectedTag
    {frame : Option RootFrame} {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {first : BlockAllocation → Runtime.State → Memory.State → Prop}
    {rest : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {fact : Runtime.State → Prop}
    (recursive : ∀ stronger : Runtime.State → Prop, (∀ state, stronger state → fact state) →
      (∀ state value, stronger state → state.read discriminant = some value →
        ObjectTagDiscriminant state value) →
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation 
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) clightTail root
        (first :: (fun _ state _ => stronger state) :: rest))
    (shape : ∀ state value, fact state → state.read discriminant = some value →
      TagSelected alternatives state value → ObjectTagDiscriminant state value) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation 
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) clightTail root
      (first :: (fun _ state _ => fact state) :: rest) := by
  refine LocatedRecursiveWith.of_execution ?_
  refine (recursive
    (fun state => fact state ∧ Exec (Runtime.model primitives) sourceJoins state
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) sourceResult)
    (fun _ held => held.1)
    fun state value held read =>
      shape state value held.1 read (tagSelected_of_exec held.2 read)).of_entryPremises_imp
    fun _ _ _ held premise member => ?_
  rcases List.mem_cons.mp member with rfl | member
  · exact held _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      held _ List.mem_cons_self⟩
  · exact held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)))

end CertiLean.CompCert.V318.Concrete.Runtime
