/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Init
public import Lean.Compiler.LCNF.Basic
public import Lean.Meta.Tactic.Refl

import all Lean.Compiler.LCNF.Basic
import all Lean.Expr

/-!
# Semantics of impure LCNF

A relational semantics for Lean's real impure LCNF syntax, parameterized by the runtime
it runs on. `RuntimeModel` is the interface to that runtime: values, states, local reads
and writes, and one relation for each primitive (allocation, projections, calls, partial
and closure application, reset and reuse, boxing, `isShared`, field and tag updates,
reference counting and deletion). Each field is a refinement obligation for the concrete
runtime model.

`EvalArg`, `EvalArgs` and `EvalLet` give big-step evaluation of arguments and of every
`LetValue` constructor. Join environments (`JoinEnv`), parameter binding (`bindParams`)
and case selection (`findCtorBody?`, `findDefaultBody?`, `selectAlt?`) support `Exec`,
the operational semantics of the complete `Code` syntax. An execution ends in an
`ExecResult`, either a returned value or unreachable code. The remaining theorems invert argument evaluation, most
`EvalLet` constructors (including `box` and `unbox`) and the let, increment, join-point,
jump, return, unreachable, cases, object, machine-word and scalar field-update,
constructor-tag update and deletion steps of `Exec`, and show that a successful `bindParams` binds as many values as parameters.
The local environment is keyed by `FVarId`, whose derived Boolean equality is shown
lawful here, so `eq_of_beq` and `beq_self_eq_true` apply to it.
-/

@[expose] public section

namespace CertiLean

open Lean
open Lean.Compiler.LCNF

/-- The derived Boolean equality of `FVarId` compares the underlying names, so it decides equality. -/
instance instLawfulBEqFVarId : LawfulBEq FVarId where
  eq_of_beq {left right} equal := by
    cases left with
    | mk leftName =>
        cases right with
        | mk rightName =>
            change (leftName == rightName) = true at equal
            exact congrArg FVarId.mk (eq_of_beq equal)
  rfl {id} := by
    cases id with
    | mk name =>
        change (name == name) = true
        exact beq_self_eq_true name

/--
The free variable `_uniq.index`, as the compiler names its binders. `simp`
unfolds it to that name.
-/
@[simp] def uniqFVarId (index : Nat) : FVarId := ⟨.num `_uniq index⟩

/--
The semantic interface between impure LCNF and the concrete Lean runtime model.

Every field is a refinement obligation. The proof will instantiate
this structure with the verified heap/object model and relate each operation to
the corresponding C runtime function.
-/
structure RuntimeModel where
  Value : Type
  State : Type
  erased : Value
  literal : LitValue → State → State → Value → Prop
  read : State → FVarId → Option Value
  write : State → FVarId → Value → State
  allocCtor : CtorInfo → List Value → State → State → Value → Prop
  objectProj : Nat → Value → State → State → Value → Prop
  usizeProj : Nat → Value → State → State → Value → Prop
  scalarProj : Nat → Nat → Expr → Value → State → State → Value → Prop
  call : Name → List Value → State → State → Value → Prop
  partialApply : Name → List Value → State → State → Value → Prop
  applyClosure : Value → List Value → State → State → Value → Prop
  reset : Nat → Value → State → State → Value → Prop
  reuse : Value → CtorInfo → Bool → List Value → State → State → Value → Prop
  box : Expr → Value → State → State → Value → Prop
  unbox : Expr → Value → State → State → Value → Prop
  isShared : Value → State → State → Value → Prop
  tag : Value → State → Option Nat
  objectSet : Value → Nat → Value → State → State → Prop
  usizeSet : Value → Nat → Value → State → State → Prop
  scalarSet : Value → Nat → Nat → Value → Expr → State → State → Prop
  setTag : Value → Nat → State → State → Prop
  increment : Value → Nat → Bool → Bool → State → State → Prop
  decrement : Value → Nat → Bool → Bool → Option Nat → State → State → Prop
  delete : Value → State → State → Prop

/-- Evaluation of one impure argument in a runtime state: the erased argument evaluates to `rt.erased`, and a
free-variable argument to the value `rt.read` gives it. -/
inductive EvalArg (rt : RuntimeModel) (state : rt.State) :
    Arg .impure → rt.Value → Prop where
  | erased : EvalArg rt state .erased rt.erased
  | fvar (h : rt.read state fvarId = some value) :
      EvalArg rt state (.fvar fvarId) value

/-- Invert evaluation of the erased impure argument. -/
theorem EvalArg.erased_value
    {rt : RuntimeModel} {state : rt.State} {value : rt.Value}
    (evaluation : EvalArg rt state .erased value) :
    value = rt.erased := by
  cases evaluation
  rfl

/-- Invert evaluation of one fixed free-variable argument. -/
theorem EvalArg.fvar_read
    {rt : RuntimeModel} {state : rt.State}
    {fvarId : FVarId} {value : rt.Value}
    (evaluation : EvalArg rt state (.fvar fvarId) value) :
    rt.read state fvarId = some value := by
  cases evaluation
  assumption

/-- Pointwise evaluation of a list of impure arguments to a list of values by `EvalArg`. -/
inductive EvalArgs (rt : RuntimeModel) (state : rt.State) :
    List (Arg .impure) → List rt.Value → Prop where
  | nil : EvalArgs rt state [] []
  | cons :
      EvalArg rt state arg value →
      EvalArgs rt state args values →
      EvalArgs rt state (arg :: args) (value :: values)

/-- Big-step semantics for every impure `LetValue` constructor. -/
inductive EvalLet (rt : RuntimeModel) :
    rt.State → Expr → LetValue .impure → rt.State → rt.Value → Prop where
  | literal :
      rt.literal literal state state' value →
      EvalLet rt state resultType (.lit literal) state' value
  | erased :
      EvalLet rt state resultType .erased state rt.erased
  | closureApply
      (hfn : rt.read state fvarId = some fn)
      (hargs : EvalArgs rt state args.toList values)
      (happly : rt.applyClosure fn values state state' result) :
      EvalLet rt state resultType (.fvar fvarId args) state' result
  | constructor
      (hargs : EvalArgs rt state args.toList values)
      (halloc : rt.allocCtor info values state state' result) :
      EvalLet rt state resultType (.ctor info args) state' result
  | objectProjection
      (hobject : rt.read state fvarId = some object)
      (hproj : rt.objectProj index object state state' result) :
      EvalLet rt state resultType (.oproj index fvarId) state' result
  | usizeProjection
      (hobject : rt.read state fvarId = some object)
      (hproj : rt.usizeProj index object state state' result) :
      EvalLet rt state resultType (.uproj index fvarId) state' result
  | scalarProjection
      (hobject : rt.read state fvarId = some object)
      (hproj :
        rt.scalarProj wordIndex offset resultType object state state' result) :
      EvalLet rt state resultType
        (.sproj wordIndex offset fvarId) state' result
  | fullApply
      (hargs : EvalArgs rt state args.toList values)
      (hcall : rt.call functionName values state state' result) :
      EvalLet rt state resultType (.fap functionName args) state' result
  | partialApply
      (hargs : EvalArgs rt state args.toList values)
      (hpartial : rt.partialApply functionName values state state' result) :
      EvalLet rt state resultType (.pap functionName args) state' result
  | reset
      (hobject : rt.read state fvarId = some object)
      (hreset : rt.reset objectFields object state state' result) :
      EvalLet rt state resultType
        (.reset objectFields fvarId) state' result
  | reuse
      (hobject : rt.read state fvarId = some object)
      (hargs : EvalArgs rt state args.toList values)
      (hreuse : rt.reuse object info updateHeader values state state' result) :
      EvalLet rt state resultType
        (.reuse fvarId info updateHeader args) state' result
  | box
      (hvalue : rt.read state fvarId = some value)
      (hbox : rt.box type value state state' result) :
      EvalLet rt state resultType (.box type fvarId) state' result
  | unbox
      (hvalue : rt.read state fvarId = some value)
      (hunbox : rt.unbox resultType value state state' result) :
      EvalLet rt state resultType (.unbox fvarId) state' result
  | isShared
      (hvalue : rt.read state fvarId = some value)
      (hshared : rt.isShared value state state' result) :
      EvalLet rt state resultType (.isShared fvarId) state' result

/-- A literal let evaluates by the runtime model's `literal` transition: the inversion of
`EvalLet` at the `literal` constructor (the converse is the constructor `EvalLet.literal`). -/
theorem EvalLet.literal_inv
    {rt : RuntimeModel} {state state' : rt.State}
    {resultType : Expr} {literal : LitValue} {value : rt.Value}
    (h : EvalLet rt state resultType (.lit literal) state' value) :
    rt.literal literal state state' value := by
  cases h with
  | literal hliteral => exact hliteral

/-- A let of `isShared fvarId` evaluates to `result` and `state'` exactly when `fvarId` reads some value on which the
runtime model's `isShared` transition gives `state'` and `result`. -/
theorem EvalLet.isShared_iff
    (rt : RuntimeModel) (state state' : rt.State)
    (resultType : Expr) (fvarId : FVarId) (result : rt.Value) :
    EvalLet rt state resultType (.isShared fvarId) state' result ↔
      ∃ value,
        rt.read state fvarId = some value ∧
          rt.isShared value state state' result := by
  constructor
  · intro heval
    cases heval with
    | isShared hvalue hshared =>
        exact ⟨_, hvalue, hshared⟩
  · rintro ⟨value, hvalue, hshared⟩
    exact .isShared hvalue hshared

/-- The join-point environment: the join-point declaration, if any, bound to each free variable. -/
abbrev JoinEnv := FVarId → Option (FunDecl .impure)

/-- The join-point environment that binds no free variable. -/
def JoinEnv.empty : JoinEnv := fun _ => none

/-- Bind the free variable of the join-point declaration `decl` to `decl` in `env`, keeping all other bindings. -/
def JoinEnv.insert (env : JoinEnv) (decl : FunDecl .impure) : JoinEnv :=
  fun fvarId => if fvarId == decl.fvarId then some decl else env fvarId

/-- Write the values to the parameters' free variables, in order; `none` when the two lists have different lengths. -/
def bindParams (rt : RuntimeModel) :
    List (Param .impure) → List rt.Value → rt.State → Option rt.State
  | [], [], state => some state
  | param :: params, value :: values, state =>
      bindParams rt params values (rt.write state param.fvarId value)
  | _, _, _ => none

/-- The code of the first constructor alternative whose constructor index is `tag`, skipping default alternatives. -/
def findCtorBody? (tag : Nat) : List (Alt .impure) → Option (Code .impure)
  | [] => none
  | .ctorAlt info code :: alts =>
      if info.cidx = tag then some code else findCtorBody? tag alts
  | .default _ :: alts => findCtorBody? tag alts

/-- The code of the first default alternative, skipping constructor alternatives. -/
def findDefaultBody? : List (Alt .impure) → Option (Code .impure)
  | [] => none
  | .ctorAlt _ _ :: alts => findDefaultBody? alts
  | .default code :: _ => some code

/-- The alternative body selected for the constructor tag `tag`: the matching constructor alternative found by
`findCtorBody?`, else the default alternative found by `findDefaultBody?`. -/
def selectAlt? (tag : Nat) (alts : List (Alt .impure)) : Option (Code .impure) :=
  match findCtorBody? tag alts with
  | some code => some code
  | none => findDefaultBody? alts

/-- A constructor arm selected by `findCtorBody?` is a member of the alternative list. -/
theorem findCtorBody?_mem {tag : Nat} {alternatives : List (Alt .impure)} {body : Code .impure}
    (selection : findCtorBody? tag alternatives = some body) :
    ∃ info, Alt.ctorAlt info body ∈ alternatives := by
  induction alternatives with
  | nil => cases selection
  | cons alternative alternatives induction =>
    cases alternative with
    | alt _ _ _ impossible => cases impossible
    | ctorAlt info code =>
      by_cases hit : info.cidx = tag
      · simp only [findCtorBody?, hit, ↓reduceIte, Option.some.injEq] at selection
        subst selection
        exact ⟨info, List.mem_cons_self ..⟩
      · simp only [findCtorBody?, hit, ↓reduceIte] at selection
        obtain ⟨found, member⟩ := induction selection
        exact ⟨found, List.mem_cons_of_mem _ member⟩
    | default code =>
      simp only [findCtorBody?] at selection
      obtain ⟨found, member⟩ := induction selection
      exact ⟨found, List.mem_cons_of_mem _ member⟩

/-- A default arm selected by `findDefaultBody?` is a member of the alternative list. -/
theorem findDefaultBody?_mem {alternatives : List (Alt .impure)} {body : Code .impure}
    (selection : findDefaultBody? alternatives = some body) :
    Alt.default body ∈ alternatives := by
  induction alternatives with
  | nil => cases selection
  | cons alternative alternatives induction =>
    cases alternative with
    | alt _ _ _ impossible => cases impossible
    | ctorAlt info code =>
      simp only [findDefaultBody?] at selection
      exact List.mem_cons_of_mem _ (induction selection)
    | default code =>
      simp only [findDefaultBody?, Option.some.injEq] at selection
      subst selection
      exact List.mem_cons_self ..

/-- The body selected from an alternative list is the code of one of the alternatives. -/
theorem selectAlt?_mem {tag : Nat} {alternatives : List (Alt .impure)} {body : Code .impure}
    (selection : selectAlt? tag alternatives = some body) :
    ∃ alt ∈ alternatives, alt.getCode = body := by
  unfold selectAlt? at selection
  split at selection
  · next code found =>
    cases selection
    obtain ⟨info, member⟩ := findCtorBody?_mem found
    exact ⟨_, member, rfl⟩
  · exact ⟨_, findDefaultBody?_mem selection, rfl⟩

/--
A property `P` of codes holds of the body `selectAlt?` selects when every alternative has the
property `Q` and `Q` of a constructor arm, or of a default arm, gives `P` of its code. Every
readiness predicate over case alternatives transfers to the selected body by this theorem.
-/
theorem selectAlt?_of_forall {Q : Alt .impure → Prop} {P : Code .impure → Prop}
    {tag : Nat} {alternatives : List (Alt .impure)} {body : Code .impure}
    (ctorAlt : ∀ info code, Q (.ctorAlt info code) → P code)
    (default : ∀ code, Q (.default code) → P code)
    (ready : ∀ alternative ∈ alternatives, Q alternative)
    (selection : selectAlt? tag alternatives = some body) :
    P body := by
  obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
  cases alternative with
  | alt _ _ _ impossible => cases impossible
  | ctorAlt info code => exact ctorAlt info code (ready _ member)
  | default code => exact default code (ready _ member)

/-- The outcome of executing impure code: a returned value with the final state, or reaching `unreachable` in a state.
-/
inductive ExecResult (rt : RuntimeModel) where
  | returned (value : rt.Value) (state : rt.State)
  | unreachable (state : rt.State)

/--
Relational operational semantics for the complete impure LCNF `Code` syntax.

The relation permits recursive join-point derivations and therefore does not
identify fuel exhaustion with source-level divergence.
-/
inductive Exec (rt : RuntimeModel) :
    JoinEnv → rt.State → Code .impure → ExecResult rt → Prop where
  | letStep
      (hvalue : EvalLet rt state decl.type decl.value state' value)
      (hnext : Exec rt joins (rt.write state' decl.fvarId value) next result) :
      Exec rt joins state (.let decl next) result
  | joinPoint
      (hnext : Exec rt (joins.insert decl) state next result) :
      Exec rt joins state (.jp decl next) result
  | jump
      (hjoin : joins fvarId = some decl)
      (hargs : EvalArgs rt state args.toList values)
      (hbind : bindParams rt decl.params.toList values state = some state')
      (hbody : Exec rt joins state' decl.value result) :
      Exec rt joins state (.jmp fvarId args) result
  | cases
      (hdiscr : rt.read state cases.discr = some discr)
      (htag : rt.tag discr state = some tag)
      (hselect : selectAlt? tag cases.alts.toList = some body)
      (hbody : Exec rt joins state body result) :
      Exec rt joins state (.cases cases) result
  | return
      (hvalue : rt.read state fvarId = some value) :
      Exec rt joins state (.return fvarId) (.returned value state)
  | unreachable :
      Exec rt joins state (.unreach type) (.unreachable state)
  | objectSet
      (hobject : rt.read state fvarId = some object)
      (hvalue : EvalArg rt state arg value)
      (hset : rt.objectSet object index value state state')
      (hnext : Exec rt joins state' next result) :
      Exec rt joins state (.oset fvarId index arg next) result
  | usizeSet
      (hobject : rt.read state fvarId = some object)
      (hvalue : rt.read state valueId = some value)
      (hset : rt.usizeSet object index value state state')
      (hnext : Exec rt joins state' next result) :
      Exec rt joins state (.uset fvarId index valueId next) result
  | scalarSet
      (hobject : rt.read state fvarId = some object)
      (hvalue : rt.read state valueId = some value)
      (hset : rt.scalarSet object index offset value type state state')
      (hnext : Exec rt joins state' next result) :
      Exec rt joins state (.sset fvarId index offset valueId type next) result
  | setTag
      (hobject : rt.read state fvarId = some object)
      (hset : rt.setTag object tag state state')
      (hnext : Exec rt joins state' next result) :
      Exec rt joins state (.setTag fvarId tag next) result
  | increment
      (hvalue : rt.read state fvarId = some value)
      (hinc : rt.increment value count check persistent state state')
      (hnext : Exec rt joins state' next result) :
      Exec rt joins state (.inc fvarId count check persistent next) result
  | decrement
      (hvalue : rt.read state fvarId = some value)
      (hdec : rt.decrement value count check persistent objects state state')
      (hnext : Exec rt joins state' next result) :
      Exec rt joins state (.dec fvarId count check persistent objects next) result
  | delete
      (hvalue : rt.read state fvarId = some value)
      (hdelete : rt.delete value state state')
      (hnext : Exec rt joins state' next result) :
      Exec rt joins state (.del fvarId next) result

/-- Inversion of `Exec` at a `let`: the code `.let decl next` executes to `result` exactly when `decl.value` evaluates
to some value and state, and `next` executes to `result` after writing that value to `decl.fvarId`. -/
theorem Exec.let_iff
    (rt : RuntimeModel) (joins : JoinEnv) (state : rt.State)
    (decl : LetDecl .impure) (next : Code .impure)
    (result : ExecResult rt) :
    Exec rt joins state (.let decl next) result ↔
      ∃ state' value,
        EvalLet rt state decl.type decl.value state' value ∧
          Exec rt joins (rt.write state' decl.fvarId value) next result := by
  constructor
  · intro hexec
    cases hexec with
    | letStep hvalue hnext =>
        exact ⟨_, _, hvalue, hnext⟩
  · rintro ⟨state', value, hvalue, hnext⟩
    exact .letStep hvalue hnext

/-- Inversion of `Exec` at an `inc`: the increment executes to `result` exactly when `fvarId` reads a value, the runtime
model's `increment` transition gives some state `state'`, and `next` executes to `result` from `state'`. -/
theorem Exec.increment_iff
    (rt : RuntimeModel) (joins : JoinEnv) (state : rt.State)
    (fvarId : FVarId) (count : Nat) (check persistent : Bool)
    (next : Code .impure) (result : ExecResult rt) :
    Exec rt joins state
        (.inc fvarId count check persistent next) result ↔
      ∃ value state',
        rt.read state fvarId = some value ∧
          rt.increment value count check persistent state state' ∧
          Exec rt joins state' next result := by
  constructor
  · intro hexec
    cases hexec with
    | increment hvalue hincrement hnext =>
        exact ⟨_, _, hvalue, hincrement, hnext⟩
  · rintro ⟨value, state', hvalue, hincrement, hnext⟩
    exact .increment hvalue hincrement hnext

/--
An execution of `dec x n c p k; next` is a read of `x`, a decrement step of its value and
an execution of `next` from the decremented state.
-/
theorem Exec.decrement_iff
    (rt : RuntimeModel) (joins : JoinEnv) (state : rt.State)
    (fvarId : FVarId) (count : Nat) (check persistent : Bool) (objects : Option Nat)
    (next : Code .impure) (result : ExecResult rt) :
    Exec rt joins state (.dec fvarId count check persistent objects next) result ↔
      ∃ value state',
        rt.read state fvarId = some value ∧
          rt.decrement value count check persistent objects state state' ∧
          Exec rt joins state' next result := by
  constructor
  · intro hexec
    cases hexec with
    | decrement hvalue hdecrement hnext =>
        exact ⟨_, _, hvalue, hdecrement, hnext⟩
  · rintro ⟨value, state', hvalue, hdecrement, hnext⟩
    exact .decrement hvalue hdecrement hnext

/-- An evaluated argument list has as many values as arguments. -/
theorem EvalArgs.length_eq
    (hargs : EvalArgs rt state args values) :
    values.length = args.length := by
  induction hargs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The head argument of an evaluated nonempty argument list evaluates to the head value. -/
theorem EvalArgs.head
    {rt : RuntimeModel} {state : rt.State}
    {argument : Arg .impure} {arguments : List (Arg .impure)}
    {value : rt.Value} {values : List rt.Value}
    (evaluation :
      EvalArgs rt state (argument :: arguments) (value :: values)) :
    EvalArg rt state argument value := by
  cases evaluation with
  | cons head _ => exact head

/-- The tail of an evaluated nonempty argument list evaluates to the tail values. -/
theorem EvalArgs.tail
    {rt : RuntimeModel} {state : rt.State}
    {argument : Arg .impure} {arguments : List (Arg .impure)}
    {value : rt.Value} {values : List rt.Value}
    (evaluation :
      EvalArgs rt state (argument :: arguments) (value :: values)) :
    EvalArgs rt state arguments values := by
  cases evaluation with
  | cons _ tail => exact tail

/-- Argument evaluation is deterministic: two evaluations of one argument give the same value. -/
theorem EvalArg.value_eq
    {rt : RuntimeModel} {state : rt.State} {argument : Arg .impure}
    {left right : rt.Value}
    (hleft : EvalArg rt state argument left)
    (hright : EvalArg rt state argument right) :
    left = right := by
  cases hleft with
  | erased =>
      cases hright
      rfl
  | fvar hleftRead =>
      cases hright with
      | fvar hrightRead =>
          exact Option.some.inj (hleftRead.symm.trans hrightRead)

/-- Argument-list evaluation is deterministic: two evaluations of one list give the same values. -/
theorem EvalArgs.values_eq
    {rt : RuntimeModel} {state : rt.State} {arguments : List (Arg .impure)}
    {left right : List rt.Value}
    (hleft : EvalArgs rt state arguments left)
    (hright : EvalArgs rt state arguments right) :
    left = right := by
  induction hleft generalizing right with
  | nil =>
      cases hright
      rfl
  | cons hhead htail ih =>
      cases hright with
      | cons hhead' htail' =>
          cases EvalArg.value_eq hhead hhead'
          cases ih htail'
          rfl

/-- A constructor let evaluates to `result` and `state'` exactly when its arguments evaluate to some values on which the
runtime model's `allocCtor` transition gives `state'` and `result`. -/
theorem EvalLet.constructor_iff
    (rt : RuntimeModel) (state state' : rt.State)
    (resultType : Expr) (info : CtorInfo)
    (args : Array (Arg .impure)) (result : rt.Value) :
    EvalLet rt state resultType (.ctor info args) state' result ↔
      ∃ values,
        EvalArgs rt state args.toList values ∧
          rt.allocCtor info values state state' result := by
  constructor
  · intro heval
    cases heval with
    | constructor hargs halloc =>
        exact ⟨_, hargs, halloc⟩
  · rintro ⟨values, hargs, halloc⟩
    exact .constructor hargs halloc

/-- The erased let evaluates to `result` and `state'` exactly when `state'` is the initial state and `result` is
`rt.erased`. -/
theorem EvalLet.erased_iff
    (rt : RuntimeModel) (state state' : rt.State)
    (resultType : Expr) (result : rt.Value) :
    EvalLet rt state resultType .erased state' result ↔
      state' = state ∧ result = rt.erased := by
  constructor
  · intro heval
    cases heval
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .erased

/-- An object projection let `oproj index fvarId` evaluates to `result` and `state'` exactly when `fvarId` reads an
object on which the runtime model's `objectProj index` transition gives `state'` and `result`. -/
theorem EvalLet.objectProjection_iff
    (rt : RuntimeModel) (state state' : rt.State)
    (resultType : Expr) (index : Nat) (fvarId : FVarId)
    (result : rt.Value) :
    EvalLet rt state resultType (.oproj index fvarId) state' result ↔
      ∃ object,
        rt.read state fvarId = some object ∧
          rt.objectProj index object state state' result := by
  constructor
  · intro heval
    cases heval with
    | objectProjection hobject hprojection =>
        exact ⟨_, hobject, hprojection⟩
  · rintro ⟨object, hobject, hprojection⟩
    exact .objectProjection hobject hprojection

/-- A `USize` projection let `uproj index fvarId` evaluates to `result` and `state'` exactly when `fvarId` reads an
object on which the runtime model's `usizeProj index` transition gives `state'` and `result`. -/
theorem EvalLet.usizeProjection_iff
    (rt : RuntimeModel) (state state' : rt.State)
    (resultType : Expr) (index : Nat) (fvarId : FVarId)
    (result : rt.Value) :
    EvalLet rt state resultType (.uproj index fvarId) state' result ↔
      ∃ object,
        rt.read state fvarId = some object ∧
          rt.usizeProj index object state state' result := by
  constructor
  · intro heval
    cases heval with
    | usizeProjection hobject hprojection =>
        exact ⟨_, hobject, hprojection⟩
  · rintro ⟨object, hobject, hprojection⟩
    exact .usizeProjection hobject hprojection

/-- A scalar projection let `sproj wordIndex offset fvarId` evaluates to `result` and `state'` exactly when `fvarId`
reads an object on which the runtime model's `scalarProj` transition at the let's result type gives `state'` and
`result`. -/
theorem EvalLet.scalarProjection_iff
    (rt : RuntimeModel) (state state' : rt.State)
    (resultType : Expr) (wordIndex offset : Nat)
    (fvarId : FVarId) (result : rt.Value) :
    EvalLet rt state resultType
        (.sproj wordIndex offset fvarId) state' result ↔
      ∃ object,
        rt.read state fvarId = some object ∧
          rt.scalarProj wordIndex offset resultType object state state'
            result := by
  constructor
  · intro heval
    cases heval with
    | scalarProjection hobject hprojection =>
        exact ⟨_, hobject, hprojection⟩
  · rintro ⟨object, hobject, hprojection⟩
    exact .scalarProjection hobject hprojection

/-- A box let `box type fvarId` evaluates to `result` and `state'` exactly when `fvarId` reads a value on which the
runtime model's `box type` transition gives `state'` and `result`. -/
theorem EvalLet.box_iff
    (rt : RuntimeModel) (state state' : rt.State)
    (resultType type : Expr) (fvarId : FVarId) (result : rt.Value) :
    EvalLet rt state resultType (.box type fvarId) state' result ↔
      ∃ value,
        rt.read state fvarId = some value ∧
          rt.box type value state state' result := by
  constructor
  · intro evaluation
    cases evaluation with
    | box valueRead boxing =>
        exact ⟨_, valueRead, boxing⟩
  · rintro ⟨value, valueRead, boxing⟩
    exact .box valueRead boxing

/-- An unbox let `unbox fvarId` evaluates to `result` and `state'` exactly when `fvarId` reads a value on which the
runtime model's `unbox` transition at the let's result type gives `state'` and `result`. -/
theorem EvalLet.unbox_iff
    (rt : RuntimeModel) (state state' : rt.State)
    (resultType : Expr) (fvarId : FVarId) (result : rt.Value) :
    EvalLet rt state resultType (.unbox fvarId) state' result ↔
      ∃ value,
        rt.read state fvarId = some value ∧
          rt.unbox resultType value state state' result := by
  constructor
  · intro evaluation
    cases evaluation with
    | unbox valueRead unboxing =>
        exact ⟨_, valueRead, unboxing⟩
  · rintro ⟨value, valueRead, unboxing⟩
    exact .unbox valueRead unboxing

/--
Successful source parameter binding proves that the parameter and value lists
have identical lengths.
-/
theorem bindParams_length_eq_of_some
    {rt : RuntimeModel}
    {parameters : List (Param .impure)}
    {values : List rt.Value}
    {sourceState finalState : rt.State}
    (binding :
      bindParams rt parameters values sourceState = some finalState) :
    parameters.length = values.length := by
  induction parameters generalizing values sourceState finalState with
  | nil =>
      cases values with
      | nil =>
          rfl
      | cons value values =>
          simp [bindParams] at binding
  | cons parameter parameters inductionHypothesis =>
      cases values with
      | nil =>
          simp [bindParams] at binding
      | cons value values =>
          simp only [bindParams] at binding
          simpa using inductionHypothesis binding

/-- Inversion for one join-point execution. -/
theorem Exec.joinPoint_iff
    (rt : RuntimeModel)
    (joins : JoinEnv)
    (state : rt.State)
    (decl : FunDecl .impure)
    (next : Code .impure)
    (result : ExecResult rt) :
    Exec rt joins state (.jp decl next) result ↔
      Exec rt (joins.insert decl) state next result := by
  constructor
  · intro hexec
    cases hexec with
    | joinPoint hnext =>
        exact hnext
  · exact Exec.joinPoint

/-- Inversion for one return execution. -/
theorem Exec.return_iff
    (rt : RuntimeModel)
    (joins : JoinEnv)
    (state : rt.State)
    (fvarId : FVarId)
    (result : ExecResult rt) :
    Exec rt joins state (.return fvarId) result ↔
      ∃ value,
        rt.read state fvarId = some value ∧
          result = .returned value state := by
  constructor
  · intro hexec
    cases hexec with
    | «return» hvalue =>
        exact ⟨_, hvalue, rfl⟩
  · rintro ⟨value, hvalue, rfl⟩
    exact .return hvalue

/-- Inversion for one unreachable execution. -/
theorem Exec.unreachable_iff
    (rt : RuntimeModel)
    (joins : JoinEnv)
    (state : rt.State)
    (type : Expr)
    (result : ExecResult rt) :
    Exec rt joins state (.unreach type) result ↔
      result = .unreachable state := by
  constructor
  · intro hexec
    cases hexec
    rfl
  · rintro rfl
    exact .unreachable

/-- Inversion for one case execution. -/
theorem Exec.cases_iff
    (rt : RuntimeModel)
    (joins : JoinEnv)
    (state : rt.State)
    (cases : Cases .impure)
    (result : ExecResult rt) :
    Exec rt joins state (.cases cases) result ↔
      ∃ discr tag body,
        rt.read state cases.discr = some discr ∧
          rt.tag discr state = some tag ∧
          selectAlt? tag cases.alts.toList = some body ∧
          Exec rt joins state body result := by
  constructor
  · intro hexec
    cases hexec with
    | cases hdiscr htag hselect hbody =>
        exact ⟨_, _, _, hdiscr, htag, hselect, hbody⟩
  · rintro
      ⟨discr, tag, body, hdiscr, htag, hselect, hbody⟩
    exact .cases hdiscr htag hselect hbody

/-- Inversion for one join invocation. -/
theorem Exec.jump_iff
    (rt : RuntimeModel)
    (joins : JoinEnv)
    (state : rt.State)
    (fvarId : FVarId)
    (args : Array (Arg .impure))
    (result : ExecResult rt) :
    Exec rt joins state (.jmp fvarId args) result ↔
      ∃ decl values state',
        joins fvarId = some decl ∧
          EvalArgs rt state args.toList values ∧
          bindParams rt decl.params.toList values state =
            some state' ∧
          Exec rt joins state' decl.value result := by
  constructor
  · intro hexec
    cases hexec with
    | jump hjoin hargs hbind hbody =>
        exact ⟨_, _, _, hjoin, hargs, hbind, hbody⟩
  · rintro
      ⟨decl, values, state',
        hjoin, hargs, hbind, hbody⟩
    exact .jump hjoin hargs hbind hbody

/-- Inversion for one machine-word field update. -/
theorem Exec.usizeSet_iff
    (rt : RuntimeModel)
    (joins : JoinEnv)
    (state : rt.State)
    (objectId : FVarId)
    (index : Nat)
    (valueId : FVarId)
    (next : Code .impure)
    (result : ExecResult rt) :
    Exec rt joins state
        (.uset objectId index valueId next) result ↔
      ∃ object value state',
        rt.read state objectId = some object ∧
          rt.read state valueId = some value ∧
          rt.usizeSet object index value state state' ∧
          Exec rt joins state' next result := by
  constructor
  · intro hexec
    cases hexec with
    | usizeSet hobject hvalue hset hnext =>
        exact ⟨_, _, _, hobject, hvalue, hset, hnext⟩
  · rintro
      ⟨object, value, state',
        hobject, hvalue, hset, hnext⟩
    exact .usizeSet hobject hvalue hset hnext

/-- Inversion for one scalar-byte field update. -/
theorem Exec.scalarSet_iff
    (rt : RuntimeModel)
    (joins : JoinEnv)
    (state : rt.State)
    (objectId : FVarId)
    (index offset : Nat)
    (valueId : FVarId)
    (type : Expr)
    (next : Code .impure)
    (result : ExecResult rt) :
    Exec rt joins state
        (.sset objectId index offset valueId type next) result ↔
      ∃ object value state',
        rt.read state objectId = some object ∧
          rt.read state valueId = some value ∧
          rt.scalarSet object index offset value type
              state state' ∧
          Exec rt joins state' next result := by
  constructor
  · intro hexec
    cases hexec with
    | scalarSet hobject hvalue hset hnext =>
        exact ⟨_, _, _, hobject, hvalue, hset, hnext⟩
  · rintro
      ⟨object, value, state',
        hobject, hvalue, hset, hnext⟩
    exact .scalarSet hobject hvalue hset hnext

/-- Inversion for one object-field update. -/
theorem Exec.objectSet_iff
    (rt : RuntimeModel)
    (joins : JoinEnv)
    (state : rt.State)
    (objectId : FVarId)
    (index : Nat)
    (arg : Arg .impure)
    (next : Code .impure)
    (result : ExecResult rt) :
    Exec rt joins state
        (.oset objectId index arg next) result ↔
      ∃ object value state',
        rt.read state objectId = some object ∧
          EvalArg rt state arg value ∧
          rt.objectSet object index value state state' ∧
          Exec rt joins state' next result := by
  constructor
  · intro hexec
    cases hexec with
    | objectSet hobject hvalue hset hnext =>
        exact ⟨_, _, _, hobject, hvalue, hset, hnext⟩
  · rintro
      ⟨object, value, state',
        hobject, hvalue, hset, hnext⟩
    exact .objectSet hobject hvalue hset hnext

/-- Inversion for one constructor-tag update. -/
theorem Exec.setTag_iff
    (rt : RuntimeModel)
    (joins : JoinEnv)
    (state : rt.State)
    (objectId : FVarId)
    (tag : Nat)
    (next : Code .impure)
    (result : ExecResult rt) :
    Exec rt joins state
        (.setTag objectId tag next) result ↔
      ∃ object state',
        rt.read state objectId = some object ∧
          rt.setTag object tag state state' ∧
          Exec rt joins state' next result := by
  constructor
  · intro hexec
    cases hexec with
    | setTag hobject hset hnext =>
        exact ⟨_, _, hobject, hset, hnext⟩
  · rintro ⟨object, state', hobject, hset, hnext⟩
    exact .setTag hobject hset hnext

/-- Inversion for one direct deletion. -/
theorem Exec.delete_iff
    (rt : RuntimeModel)
    (joins : JoinEnv)
    (state : rt.State)
    (objectId : FVarId)
    (next : Code .impure)
    (result : ExecResult rt) :
    Exec rt joins state (.del objectId next) result ↔
      ∃ value state',
        rt.read state objectId = some value ∧
          rt.delete value state state' ∧
          Exec rt joins state' next result := by
  constructor
  · intro hexec
    cases hexec with
    | delete hvalue hdelete hnext =>
        exact ⟨_, _, hvalue, hdelete, hnext⟩
  · rintro ⟨value, state', hvalue, hdelete, hnext⟩
    exact .delete hvalue hdelete hnext

end CertiLean

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] Lean.Compiler.LCNF.Alt.getCode Lean.Compiler.LCNF.Cases.discr Lean.Compiler.LCNF.FunDecl.fvarId
  CertiLean.JoinEnv.insert
