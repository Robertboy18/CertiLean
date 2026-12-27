/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.HeapFields

import all Lean.Compiler.LCNF.Basic

/-!
# Typed calls of a body

`OwningCall.closedTyped` asks of every body run that it apply each declaration of the program only
at values that fit the declaration's parameters (`ArgsTyped`). This module derives that from a
decidable check of the body, for every program and every body, join points and jumps included:

* `Primitives.KeepsLocals`: the primitive transitions that `ghostRC` keeps leave the locals alone;
  `prims_keepsLocals` for the source model, `closedCall_keepsLocals` for the closed calls over them.
* `USizeSet.locals`, `ScalarSet.locals`: the word and byte stores keep the locals (as
  `ObjectSet.locals` and `SetTag.locals` do).
* `litKind`, `Primitives.FitsKinds`: the kinds of the results of literals, partial and closure
  applications, `reset`, `reuse`, boxing and unboxing; `prims_fitsKinds` for the source model.
* `letFits`, `letVars`: the `let` values whose value fits their type by their form alone (a field
  read in a state where every object field of the heap is an object), and the typed variables
  after a `let`.
* `ArgsFit`, `callChecked`, `checkedCalls`, `funCheckedCalls`: the condition, and the check of a
  body that every full application of a declaration and every jump passes at each parameter a
  typed variable of the parameter's kind (`argsKind`), that the parameters of every join point have
  the kinds of one table `joinParams` of the body, and that every `return` returns a typed
  variable of a given kind.
* `everyAlt`, `CasesFit.ofEveryAlt`: a decidable check that every alternative of every `cases`
  meets a condition `p`, and `CasesFit` of every code it accepts at a condition `fit` that holds at
  the alternatives of `p`, at jumps that always hold; with `p` false, every code without `cases`.
* `varsCover`, `bodyVars`: the variables in scope at a join point among the typed variables of a
  jump, and the typed variables at the start of the code of a join point.
* `joinTable`, `joinParamsOf`, `joinVarsOf`: the tables of join parameters and of the variables in
  scope at the join points that a body gives itself.
* `ArgsTyped.congr`, `funCheckedCalls_eq`, `jump_typed`, `joins_insert`: a jump that the check
  accepts binds the parameters of its join point to typed variables, and the join points that a
  run binds stay checked.
* `callChecked_args`, `evalLet_locals`, `evalLet_fits`, `VarsTyped.letVars`: a `let` applies
  declarations only where `ArgsFit` holds, and keeps the typed variables (`VarsTyped`).
* `callKinds`: the kinds of the results of the functions with borrow flags and no class that the
  result premise of `OwningCall.closedTyped` gives, for the `let`s of their calls.
* `casesCheckedCalls_alt`, `exec_fieldsObjects`: a body that `checkedCalls` accepts from typed
  variables `vars`, run in a state where every object
  field of the heap is an object (`FieldsObjects`), returns in such a state under calls that keep
  it at values with `ArgsFit` (`checkedCalls` asks that every `let` store only objects,
  `objectArgs`), and, checked at a kind of its returns, returns only values that fit that kind;
  with `callKinds`, the result condition of that body premise.
* `exec_fieldsRestrict`: such a run is a run under calls that apply each function `f` only at
  values with `ArgsFit decls f` and from states of `FieldsObjects`, under every call relation that
  keeps the locals and `FieldsObjects` and returns, at a call of a function `f` with
  `kinds f = some kind` at such values, a value that fits `kind`.
* `exec_typed`: so a body run from typed parameters is the run of `OwningCall.closedTyped`'s body
  premise, and fits the same `cases`.
* `KindResults`, `KindResults.object`: the result condition that every result fits the kind of
  its function in `callKinds`, and the result premise of `OwningCall.closedTyped` at it.
* `closedCall_typed`: every closed call of such a program, at values with `ArgsFit`, from a state
  of `FieldsObjects`, keeps `FieldsObjects` and returns a value that fits the kind of its function,
  when the primitive calls do. The result kind holds only from such a state, not at every heap: a
  field read is typed at `tobj`, and reads an object only where every object field is one.
* `bodies_fields`: the body premise of `OwningCall.closedTyped` from the caller states of
  `FieldsObjects` (at every call condition that gives it) at `KindResults`, for every program whose
  bodies pass `checkedCalls` with their returns at the kind of their declaration and fit their
  `cases`, and whose primitive calls keep `FieldsObjects` and return values of the kinds
  `callKinds`.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- The primitive transitions that the ownership models run besides the reference effects (which
`ghostRC` replaces by the identity) keep the locals: literals, calls, partial and closure
applications, `reset`, `reuse`, boxing and unboxing. -/
structure _root_.CertiLean.Runtime.Primitives.KeepsLocals (primitives : Primitives) : Prop where
  literal : ∀ {literal : LitValue} {state state' : Runtime.State} {value : Runtime.Value},
    primitives.literal literal state state' value → state'.locals = state.locals
  call : ∀ {function : Name} {values : List Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value},
    primitives.call function values state state' value → state'.locals = state.locals
  partialApply : ∀ {function : Name} {values : List Runtime.Value}
    {state state' : Runtime.State} {value : Runtime.Value},
    primitives.partialApply function values state state' value → state'.locals = state.locals
  applyClosure : ∀ {closure : Runtime.Value} {values : List Runtime.Value}
    {state state' : Runtime.State} {value : Runtime.Value},
    primitives.applyClosure closure values state state' value → state'.locals = state.locals
  reset : ∀ {fields : Nat} {object : Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value},
    primitives.reset fields object state state' value → state'.locals = state.locals
  reuse : ∀ {object : Runtime.Value} {info : CtorInfo} {header : Bool}
    {values : List Runtime.Value} {state state' : Runtime.State} {value : Runtime.Value},
    primitives.reuse object info header values state state' value → state'.locals = state.locals
  box : ∀ {type : Expr} {input : Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value},
    primitives.box type input state state' value → state'.locals = state.locals
  unbox : ∀ {type : Expr} {input : Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value},
    primitives.unbox type input state state' value → state'.locals = state.locals

/-- The primitives of the source model keep the locals: every literal, boxing and unboxing step
keeps the state or allocates, the modeled externs keep the locals (`Model.prim?_locals`), and the
partial and closure applications, `reset` and `reuse` have no step. -/
theorem prims_keepsLocals : Model.prims.KeepsLocals where
  literal h := by cases h <;> rfl
  call h := Model.prim?_locals (Model.prim?_iff.2 h)
  partialApply h := h.elim
  applyClosure h := h.elim
  reset h := h.elim
  reuse h := h.elim
  box h := by cases h <;> rfl
  unbox h := by cases h <;> rfl

/-- The kind of the value of a literal: a natural number is a tagged scalar or a big number object
(not definite), a string an object, a fixed-width scalar no reference. -/
def litKind : LitValue → Option Bool
  | .nat _ => some false
  | .str _ => some true
  | _ => none

/-- The primitive transitions whose results have a kind by their form: a literal fits `litKind`, a
partial application and `reuse` return objects that are no tagged scalars, a closure application,
`reset` and boxing objects (tagged scalars or references), and unboxing no reference. -/
structure _root_.CertiLean.Runtime.Primitives.FitsKinds (primitives : Primitives) : Prop where
  literal : ∀ {literal : LitValue} {state state' : Runtime.State} {value : Runtime.Value},
    primitives.literal literal state state' value → ValueFits (litKind literal) value
  partialApply : ∀ {function : Name} {values : List Runtime.Value}
    {state state' : Runtime.State} {value : Runtime.Value},
    primitives.partialApply function values state state' value → ValueFits (some true) value
  applyClosure : ∀ {closure : Runtime.Value} {values : List Runtime.Value}
    {state state' : Runtime.State} {value : Runtime.Value},
    primitives.applyClosure closure values state state' value → ValueFits (some false) value
  reset : ∀ {fields : Nat} {object : Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value},
    primitives.reset fields object state state' value → ValueFits (some false) value
  reuse : ∀ {object : Runtime.Value} {info : CtorInfo} {header : Bool}
    {values : List Runtime.Value} {state state' : Runtime.State} {value : Runtime.Value},
    primitives.reuse object info header values state state' value → ValueFits (some true) value
  box : ∀ {type : Expr} {input : Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value},
    primitives.box type input state state' value → ValueFits (some false) value
  unbox : ∀ {type : Expr} {input : Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value},
    primitives.unbox type input state state' value → ValueFits none value

/-- The primitives of the source model give their results these kinds: a small natural number
literal is a tagged scalar, a large one and a string a new object, a fixed-width literal and an
unboxed value a scalar, a boxed value a tagged scalar or a new object, and the partial
applications, the closure applications, `reset` and `reuse` have no step. -/
theorem prims_fitsKinds : Model.prims.FitsKinds where
  literal h := by
    cases h with
    | natImmediate _ => exact ⟨trivial, fun _ _ => rfl⟩
    | natMPZ _ => exact ⟨trivial, fun _ _ => rfl⟩
    | string => exact ⟨trivial, fun _ heq => by simp [Runtime.State.allocate] at heq⟩
    | _ => exact fun _ heq => by cases heq
  partialApply h := h.elim
  applyClosure h := h.elim
  reset h := h.elim
  reuse h := h.elim
  box h := by cases h <;> exact ⟨trivial, fun _ _ => rfl⟩
  unbox h := by cases h <;> exact fun _ heq => by cases heq

/-- A closed call over primitives whose calls keep the locals keeps the caller's locals: a body
returns in `Model.leave`, which restores them. -/
theorem closedCall_keepsLocals {primitives : Primitives} {decls : List (Decl .impure)}
    (hkeeps : primitives.KeepsLocals) {function : Name} {values : List Runtime.Value}
    {state state' : Runtime.State} {value : Runtime.Value}
    (h : Source.closedCall (rt := ghostRC (model primitives)) decls primitives.call
      Source.Model.enter Source.Model.leave function values state state' value) :
    state'.locals = state.locals :=
  h (fun _ _ (state state' : Runtime.State) _ => state'.locals = state.locals)
    (fun _ _ _ _ _ hcall => hkeeps.call hcall) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)

/-- A word store keeps the locals. -/
theorem _root_.CertiLean.Runtime.USizeSet.locals {target value : Runtime.Value} {index : Nat}
    {state state' : Runtime.State} (h : USizeSet target index value state state') :
    state'.locals = state.locals := by
  cases h
  rfl

/-- A byte store keeps the locals. -/
theorem _root_.CertiLean.Runtime.ScalarSet.locals {byteOrder : ByteOrder}
    {target value : Runtime.Value} {index offset : Nat} {type : Expr} {state state' : Runtime.State}
    (h : ScalarSet byteOrder target index offset value type state state') :
    state'.locals = state.locals := by
  cases h
  rfl

/-- `letFits kinds ty value`: the value of `let x : ty := value` fits the kind of `ty` (`refType`)
by its form: a full application of a function `f` with `kinds f = some kind` where `kindFits kind`
accepts the kind of `ty`; a constructor, which is a boxed scalar when it has no field and a new
object otherwise; the erased value, a tagged value; a field read (`oproj`), an object in a state
whose object fields are objects (`FieldsObjects`), at a type whose kind `kindFits` an object kind
that is not definite; a word or byte projection and `isShared`,
scalars, at a type that is not a reference; a literal, a partial application, a closure
application, `reset`, `reuse`, boxing and unboxing at a type whose kind `kindFits` their kind
(`Primitives.FitsKinds`). -/
def letFits (kinds : Name → Option (Option Bool)) (ty : Expr) : LetValue .impure → Bool
  | .fap f _ => (kinds f).any (kindFits · (refType ty))
  | .ctor info _ =>
      match refType ty with
      | none => info.isScalar
      | some definite => !(info.isScalar && definite)
  | .erased => refType ty != some true
  | .oproj .. => kindFits (some false) (refType ty)
  | .uproj .. | .sproj .. | .isShared _ => (refType ty).isNone
  | .lit literal => kindFits (litKind literal) (refType ty)
  | .pap .. | .reuse .. => kindFits (some true) (refType ty)
  | .fvar .. | .reset .. | .box .. => kindFits (some false) (refType ty)
  | .unbox _ => kindFits none (refType ty)
  | _ => false

/-- The typed variables after `let x : ty := value`: those of `vars` of another name than `x`,
and `x` at `ty` when `letFits` accepts the value. -/
def letVars (kinds : Name → Option (Option Bool)) (vars : List (FVarId × Expr))
    (d : LetDecl .impure) : List (FVarId × Expr) :=
  let rest := vars.filter (·.1.name != d.fvarId.name)
  if letFits kinds d.type d.value then (d.fvarId, d.type) :: rest else rest

/-- `ArgsFit decls f values`: the values fit the parameters of every declaration of `decls` named
`f` (`ArgsTyped`); the condition of `OwningCall.closedTyped` on the calls of a body. -/
def ArgsFit (decls : List (Decl .impure)) (f : Name) (values : List Runtime.Value) : Prop :=
  ∀ d ∈ decls, d.name = f → ArgsTyped d.params.toList values

/-- `callChecked decls vars value`: a full application of a function `f` passes to every
declaration of `decls` named `f` arguments that `argsKind vars` accepts; every other value
passes. -/
def callChecked (decls : List (Decl .impure)) (vars : List (FVarId × Expr)) :
    LetValue .impure → Bool
  | .fap f args => decls.all fun d => d.name != f || argsKind vars d.params.toList args.toList
  | _ => true

/-- `varsCover vars outer`: every variable of `outer` is a variable of `vars` at a type of the same
kind (`refType`). -/
def varsCover (vars outer : List (FVarId × Expr)) : Bool :=
  outer.all fun e => vars.any fun v => v.1 == e.1 && refType v.2 == refType e.2

/-- The typed variables at the start of the code of a join point with the parameters `params`
from the variables `outer` in scope at it: the parameters at their types, then the variables of
`outer` whose names are not parameter names. -/
def bodyVars (params : List (Param .impure)) (outer : List (FVarId × Expr)) :
    List (FVarId × Expr) :=
  params.map (fun param => (param.fvarId, param.type)) ++
    outer.filter fun e => params.all (·.fvarId.name != e.1.name)

mutual
/-- `checkedCalls joinParams joinVars decls kinds returns vars code`: every `let` of `code` passes
`callChecked` and stores as object fields only arguments that `objectArgs` accepts (`fieldArgs`)
at the typed variables before it, starting from `vars` and adding the variables of the `let`s by
`letVars`; with `returns = some kind`, every `return x` of it returns a typed variable whose type
has a kind that `kindFits` `kind`; every join point `jp k params := body` of it passes
`funCheckedCalls` (its parameters have the kinds of `joinParams k` and `body` is checked from
them and the variables `joinVars k`, `bodyVars`), and every jump `jmp k args` passes arguments
that `argsKind vars` accepts at the parameters `joinParams k` and has the variables `joinVars k`
among its typed variables (`varsCover`). `joinParams` and `joinVars` are tables for the whole
body: the check asks nothing of the scopes of join points, so it holds of the runs of `Exec`,
which run the code of a join point under the join points and from the locals of the jump.
-/
def checkedCalls (joinParams : FVarId → List (Param .impure))
    (joinVars : FVarId → List (FVarId × Expr)) (decls : List (Decl .impure))
    (kinds : Name → Option (Option Bool)) (returns : Option (Option Bool))
    (vars : List (FVarId × Expr)) : Code .impure → Bool
  | .let d k =>
      callChecked decls vars d.value && objectArgs vars (fieldArgs d.value) &&
        checkedCalls joinParams joinVars decls kinds returns (letVars kinds vars d) k
  | .fun _ _ _ => true
  | .jp d k => funCheckedCalls joinParams joinVars decls kinds returns d &&
      checkedCalls joinParams joinVars decls kinds returns vars k
  | .jmp j args => argsKind vars (joinParams j) args.toList && varsCover vars (joinVars j)
  | .cases cs => casesCheckedCalls joinParams joinVars decls kinds returns vars cs
  | .return x => returns.all fun kind =>
      (vars.find? (·.1 == x)).any fun var => kindFits (refType var.2) kind
  | .unreach _ => true
  | .oset _ _ _ k _ => checkedCalls joinParams joinVars decls kinds returns vars k
  | .uset _ _ _ k _ => checkedCalls joinParams joinVars decls kinds returns vars k
  | .sset _ _ _ _ _ k _ => checkedCalls joinParams joinVars decls kinds returns vars k
  | .setTag _ _ k _ => checkedCalls joinParams joinVars decls kinds returns vars k
  | .inc _ _ _ _ k _ => checkedCalls joinParams joinVars decls kinds returns vars k
  | .dec _ _ _ _ _ k _ => checkedCalls joinParams joinVars decls kinds returns vars k
  | .del _ k _ => checkedCalls joinParams joinVars decls kinds returns vars k
  termination_by structural c => c
/-- `checkedCalls` of a join point `jp k params := body`: its parameters have distinct names and
the kinds of the parameters `joinParams k` (`refType`), and `checkedCalls` accepts `body` from its
parameters and the variables of `joinVars k` of other names (`bodyVars`). -/
def funCheckedCalls (joinParams : FVarId → List (Param .impure))
    (joinVars : FVarId → List (FVarId × Expr)) (decls : List (Decl .impure))
    (kinds : Name → Option (Option Bool)) (returns : Option (Option Bool)) :
    FunDecl .impure → Bool
  | .mk k _ params _ body =>
      (params.toList.map (refType ·.type) == (joinParams k).map (refType ·.type)) &&
        decide ((params.toList.map (·.fvarId.name)).Nodup) &&
        checkedCalls joinParams joinVars decls kinds returns (bodyVars params.toList (joinVars k))
          body
  termination_by structural d => d
/-- `checkedCalls` of every alternative of a `cases`. -/
def casesCheckedCalls (joinParams : FVarId → List (Param .impure))
    (joinVars : FVarId → List (FVarId × Expr))
    (decls : List (Decl .impure)) (kinds : Name → Option (Option Bool))
    (returns : Option (Option Bool)) (vars : List (FVarId × Expr)) : Cases .impure → Bool
  | .mk _ _ _ alts => altsCheckedCalls joinParams joinVars decls kinds returns vars alts
  termination_by structural cs => cs
/-- `checkedCalls` of every alternative in an array. -/
def altsCheckedCalls (joinParams : FVarId → List (Param .impure))
    (joinVars : FVarId → List (FVarId × Expr))
    (decls : List (Decl .impure)) (kinds : Name → Option (Option Bool))
    (returns : Option (Option Bool)) (vars : List (FVarId × Expr)) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => altListCheckedCalls joinParams joinVars decls kinds returns vars alts
  termination_by structural alts => alts
/-- `checkedCalls` of every alternative in a list. -/
def altListCheckedCalls (joinParams : FVarId → List (Param .impure))
    (joinVars : FVarId → List (FVarId × Expr))
    (decls : List (Decl .impure)) (kinds : Name → Option (Option Bool))
    (returns : Option (Option Bool)) (vars : List (FVarId × Expr)) : List (Alt .impure) → Bool
  | [] => true
  | a :: alts =>
      altCheckedCalls joinParams joinVars decls kinds returns vars a &&
        altListCheckedCalls joinParams joinVars decls kinds returns vars alts
  termination_by structural alts => alts
/-- `checkedCalls` of the code of an alternative. -/
def altCheckedCalls (joinParams : FVarId → List (Param .impure))
    (joinVars : FVarId → List (FVarId × Expr))
    (decls : List (Decl .impure)) (kinds : Name → Option (Option Bool))
    (returns : Option (Option Bool)) (vars : List (FVarId × Expr)) : Alt .impure → Bool
  | .alt _ _ k _ => checkedCalls joinParams joinVars decls kinds returns vars k
  | .ctorAlt _ k _ => checkedCalls joinParams joinVars decls kinds returns vars k
  | .default k => checkedCalls joinParams joinVars decls kinds returns vars k
  termination_by structural a => a
end

mutual
/-- `joinTable kinds vars code`: the variable, the parameters and the typed variables in scope (from
`vars`, by `letVars` and `bodyVars`) of every join point of `code`, also of the join points inside
join points and alternatives, in the order of the code. -/
def joinTable (kinds : Name → Option (Option Bool)) (vars : List (FVarId × Expr)) :
    Code .impure → List (FVarId × List (Param .impure) × List (FVarId × Expr))
  | .let d k => joinTable kinds (letVars kinds vars d) k
  | .fun _ _ _ => []
  | .jp d k => funJoinTable kinds vars d ++ joinTable kinds vars k
  | .jmp _ _ => []
  | .cases cs => casesJoinTable kinds vars cs
  | .return _ => []
  | .unreach _ => []
  | .oset _ _ _ k _ => joinTable kinds vars k
  | .uset _ _ _ k _ => joinTable kinds vars k
  | .sset _ _ _ _ _ k _ => joinTable kinds vars k
  | .setTag _ _ k _ => joinTable kinds vars k
  | .inc _ _ _ _ k _ => joinTable kinds vars k
  | .dec _ _ _ _ _ k _ => joinTable kinds vars k
  | .del _ k _ => joinTable kinds vars k
  termination_by structural c => c
/-- `joinTable` of a join point: its own entry, then those of its code from `bodyVars`. -/
def funJoinTable (kinds : Name → Option (Option Bool)) (vars : List (FVarId × Expr)) :
    FunDecl .impure → List (FVarId × List (Param .impure) × List (FVarId × Expr))
  | .mk k _ params _ b =>
      (k, params.toList, vars) :: joinTable kinds (bodyVars params.toList vars) b
  termination_by structural d => d
/-- `joinTable` of the alternatives of a `cases`. -/
def casesJoinTable (kinds : Name → Option (Option Bool)) (vars : List (FVarId × Expr)) :
    Cases .impure → List (FVarId × List (Param .impure) × List (FVarId × Expr))
  | .mk _ _ _ alts => altsJoinTable kinds vars alts
  termination_by structural cs => cs
/-- `joinTable` of the alternatives in an array. -/
def altsJoinTable (kinds : Name → Option (Option Bool)) (vars : List (FVarId × Expr)) :
    Array (Alt .impure) → List (FVarId × List (Param .impure) × List (FVarId × Expr))
  | ⟨alts⟩ => altListJoinTable kinds vars alts
  termination_by structural alts => alts
/-- `joinTable` of the alternatives in a list. -/
def altListJoinTable (kinds : Name → Option (Option Bool)) (vars : List (FVarId × Expr)) :
    List (Alt .impure) → List (FVarId × List (Param .impure) × List (FVarId × Expr))
  | [] => []
  | a :: alts => altJoinTable kinds vars a ++ altListJoinTable kinds vars alts
  termination_by structural alts => alts
/-- `joinTable` of the code of an alternative. -/
def altJoinTable (kinds : Name → Option (Option Bool)) (vars : List (FVarId × Expr)) :
    Alt .impure → List (FVarId × List (Param .impure) × List (FVarId × Expr))
  | .alt _ _ k _ => joinTable kinds vars k
  | .ctorAlt _ k _ => joinTable kinds vars k
  | .default k => joinTable kinds vars k
  termination_by structural a => a
end

/-- `joinParamsOf kinds vars code`: the table of join parameters of `code` for `checkedCalls`, the
parameters of the first entry of each variable in `joinTable kinds vars code` (none for a variable
of no join point). -/
def joinParamsOf (kinds : Name → Option (Option Bool)) (vars : List (FVarId × Expr))
    (code : Code .impure) (j : FVarId) : List (Param .impure) :=
  (((joinTable kinds vars code).lookup j).map (·.1)).getD []

/-- `joinVarsOf kinds vars code`: the table of the typed variables in scope at the join points of
`code` for `checkedCalls`, from the first entry of each variable in `joinTable kinds vars code`:
with `joinParamsOf`, `checkedCalls (joinParamsOf kinds vars body) (joinVarsOf kinds vars body)`
is a check of the body alone, from the variables `vars`. -/
def joinVarsOf (kinds : Name → Option (Option Bool)) (vars : List (FVarId × Expr))
    (code : Code .impure) (j : FVarId) : List (FVarId × Expr) :=
  (((joinTable kinds vars code).lookup j).map (·.2)).getD []

mutual
/-- `everyAlt p code`: every alternative of every `cases` of `code`, also inside its join points,
meets `p`. -/
def everyAlt (p : Alt .impure → Bool) : Code .impure → Bool
  | .let _ k => everyAlt p k
  | .fun _ _ _ => true
  | .jp d k => funEveryAlt p d && everyAlt p k
  | .jmp _ _ => true
  | .cases cs => casesEveryAlt p cs
  | .return _ => true
  | .unreach _ => true
  | .oset _ _ _ k _ => everyAlt p k
  | .uset _ _ _ k _ => everyAlt p k
  | .sset _ _ _ _ _ k _ => everyAlt p k
  | .setTag _ _ k _ => everyAlt p k
  | .inc _ _ _ _ k _ => everyAlt p k
  | .dec _ _ _ _ _ k _ => everyAlt p k
  | .del _ k _ => everyAlt p k
  termination_by structural c => c
/-- `everyAlt` of the code of a join point. -/
def funEveryAlt (p : Alt .impure → Bool) : FunDecl .impure → Bool
  | .mk _ _ _ _ b => everyAlt p b
  termination_by structural d => d
/-- `everyAlt` at a `cases`. -/
def casesEveryAlt (p : Alt .impure → Bool) : Cases .impure → Bool
  | .mk _ _ _ alts => altsEveryAlt p alts
  termination_by structural cs => cs
/-- `everyAlt` of the alternatives in an array. -/
def altsEveryAlt (p : Alt .impure → Bool) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => altListEveryAlt p alts
  termination_by structural alts => alts
/-- `everyAlt` of the alternatives in a list. -/
def altListEveryAlt (p : Alt .impure → Bool) : List (Alt .impure) → Bool
  | [] => true
  | a :: alts => altEveryAlt p a && altListEveryAlt p alts
  termination_by structural alts => alts
/-- `everyAlt` of an alternative: the alternative meets `p`, and so does the code under it. -/
def altEveryAlt (p : Alt .impure → Bool) : Alt .impure → Bool
  | .alt n ps k h => p (.alt n ps k h) && everyAlt p k
  | .ctorAlt info k h => p (.ctorAlt info k h) && everyAlt p k
  | .default k => p (.default k) && everyAlt p k
  termination_by structural a => a
end

/-- Every alternative of a list that `altListEveryAlt p` accepts meets `p`. -/
theorem altListEveryAlt_mem {p : Alt .impure → Bool} :
    ∀ {alts : List (Alt .impure)}, altListEveryAlt p alts = true → ∀ alt ∈ alts, p alt = true
  | [], _, _, h => nomatch h
  | a :: alts, h, alt, hmem => by
      simp only [altListEveryAlt, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hmem
      · cases alt <;> simp only [altEveryAlt, Bool.and_eq_true] at h <;> exact h.1.1
      · exact altListEveryAlt_mem h.2 alt hmem

section EveryAlt
variable {rt : RuntimeModel} {fit : rt.State → Alt .impure → rt.Value → Prop}
  {p : Alt .impure → Bool}

mutual
/-- `CasesFit` of every code that `everyAlt p` accepts, at a condition `fit` that holds at every
alternative that meets `p`, from every state, at jumps that always hold: for every program and
every runtime model. With `p` false everywhere, every code without `cases` fits. -/
theorem CasesFit.ofEveryAlt (hp : ∀ state alt value, p alt = true → fit state alt value) :
    ∀ (code : Code .impure) {jumps : FVarId → List (Arg .impure) → rt.State → Prop},
      (∀ j args state, jumps j args state) → everyAlt p code = true →
      ∀ state, CasesFit rt fit jumps state code
  | .let _ k, _, hj, h, _ => by
      simp only [everyAlt] at h
      simp only [CasesFit]
      exact fun _ _ _ => CasesFit.ofEveryAlt hp k hj h _
  | .fun .., _, _, _, _ => by simp only [CasesFit]
  | .jp d k, _, hj, h, _ => by
      simp only [everyAlt, Bool.and_eq_true] at h
      simp only [CasesFit]
      refine CasesFit.ofEveryAlt hp k ?_ h.2 _
      intro j args state
      split
      · exact fun _ _ => FunCasesFit.ofEveryAlt hp d hj h.1 _ _
      · exact hj j args state
  | .jmp .., _, hj, _, _ => by
      simp only [CasesFit]
      exact hj _ _ _
  | .cases cs, _, hj, h, _ => by
      simp only [everyAlt] at h
      simp only [CasesFit]
      exact CasesCasesFit.ofEveryAlt hp cs hj h _
  | .return _, _, _, _, _ => by simp only [CasesFit]
  | .unreach _, _, _, _, _ => by simp only [CasesFit]
  | .oset _ _ _ k _, _, hj, h, _ => by
      simp only [everyAlt] at h
      simp only [CasesFit]
      exact fun _ _ _ _ _ _ => CasesFit.ofEveryAlt hp k hj h _
  | .uset _ _ _ k _, _, hj, h, _ => by
      simp only [everyAlt] at h
      simp only [CasesFit]
      exact fun _ _ _ _ _ _ => CasesFit.ofEveryAlt hp k hj h _
  | .sset _ _ _ _ _ k _, _, hj, h, _ => by
      simp only [everyAlt] at h
      simp only [CasesFit]
      exact fun _ _ _ _ _ _ => CasesFit.ofEveryAlt hp k hj h _
  | .setTag _ _ k _, _, hj, h, _ => by
      simp only [everyAlt] at h
      simp only [CasesFit]
      exact fun _ _ _ _ => CasesFit.ofEveryAlt hp k hj h _
  | .inc _ _ _ _ k _, _, hj, h, _ => by
      simp only [everyAlt] at h
      simp only [CasesFit]
      exact fun _ _ _ _ => CasesFit.ofEveryAlt hp k hj h _
  | .dec _ _ _ _ _ k _, _, hj, h, _ => by
      simp only [everyAlt] at h
      simp only [CasesFit]
      exact fun _ _ _ _ => CasesFit.ofEveryAlt hp k hj h _
  | .del _ k _, _, hj, h, _ => by
      simp only [everyAlt] at h
      simp only [CasesFit]
      exact fun _ _ _ _ => CasesFit.ofEveryAlt hp k hj h _
  termination_by structural code => code
/-- `CasesFit.ofEveryAlt` of the code of a join point. -/
theorem FunCasesFit.ofEveryAlt (hp : ∀ state alt value, p alt = true → fit state alt value) :
    ∀ (decl : FunDecl .impure) {jumps : FVarId → List (Arg .impure) → rt.State → Prop},
      (∀ j args state, jumps j args state) → funEveryAlt p decl = true →
      ∀ values state, FunCasesFit rt fit jumps values state decl
  | .mk _ _ _ _ b, _, hj, h, _, _ => by
      simp only [funEveryAlt] at h
      simp only [FunCasesFit]
      exact fun _ _ => CasesFit.ofEveryAlt hp b hj h _
  termination_by structural decl => decl
/-- `CasesFit.ofEveryAlt` at a `cases`. -/
theorem CasesCasesFit.ofEveryAlt (hp : ∀ state alt value, p alt = true → fit state alt value) :
    ∀ (cs : Cases .impure) {jumps : FVarId → List (Arg .impure) → rt.State → Prop},
      (∀ j args state, jumps j args state) → casesEveryAlt p cs = true →
      ∀ state, CasesCasesFit rt fit jumps state cs
  | .mk _ _ _ ⟨alts⟩, _, hj, h, _ => by
      simp only [casesEveryAlt, altsEveryAlt] at h
      simp only [CasesCasesFit, AltsCasesFit]
      exact ⟨fun alt halt _ _ _ _ _ _ => hp _ alt _ (altListEveryAlt_mem h alt halt),
        AltListCasesFit.ofEveryAlt hp alts hj h _⟩
  termination_by structural cs => cs
/-- `CasesFit.ofEveryAlt` of the alternatives in a list. -/
theorem AltListCasesFit.ofEveryAlt (hp : ∀ state alt value, p alt = true → fit state alt value) :
    ∀ (alts : List (Alt .impure)) {jumps : FVarId → List (Arg .impure) → rt.State → Prop},
      (∀ j args state, jumps j args state) → altListEveryAlt p alts = true →
      ∀ state, AltListCasesFit rt fit jumps state alts
  | [], _, _, _, _ => by simp only [AltListCasesFit]
  | a :: alts, _, hj, h, _ => by
      simp only [altListEveryAlt, Bool.and_eq_true] at h
      simp only [AltListCasesFit]
      exact ⟨AltCasesFit.ofEveryAlt hp a hj h.1 _, AltListCasesFit.ofEveryAlt hp alts hj h.2 _⟩
  termination_by structural alts => alts
/-- `CasesFit.ofEveryAlt` of the code of an alternative. -/
theorem AltCasesFit.ofEveryAlt (hp : ∀ state alt value, p alt = true → fit state alt value) :
    ∀ (alt : Alt .impure) {jumps : FVarId → List (Arg .impure) → rt.State → Prop},
      (∀ j args state, jumps j args state) → altEveryAlt p alt = true →
      ∀ state, AltCasesFit rt fit jumps state alt
  | .alt _ _ k _, _, hj, h, _ => by
      simp only [altEveryAlt, Bool.and_eq_true] at h
      simp only [AltCasesFit]
      exact CasesFit.ofEveryAlt hp k hj h.2 _
  | .ctorAlt _ k _, _, hj, h, _ => by
      simp only [altEveryAlt, Bool.and_eq_true] at h
      simp only [AltCasesFit]
      exact CasesFit.ofEveryAlt hp k hj h.2 _
  | .default k, _, hj, h, _ => by
      simp only [altEveryAlt, Bool.and_eq_true] at h
      simp only [AltCasesFit]
      exact CasesFit.ofEveryAlt hp k hj h.2 _
  termination_by structural alt => alt
end

end EveryAlt

section Typed
variable {primitives : Primitives} {decls : List (Decl .impure)}
  {kinds : Name → Option (Option Bool)} {returns : Option (Option Bool)}
  {joinParams : FVarId → List (Param .impure)} {joinVars : FVarId → List (FVarId × Expr)}
  {R : Source.CallRel (ghostRC (model primitives))}

/-- At typed variables, a value that `callChecked` accepts applies each function `f` only at
values that fit the parameters of the declarations named `f` (`argsKind_typed`). -/
theorem callChecked_args {vars : List (FVarId × Expr)} {state : Runtime.State}
    (h : VarsTyped vars state) {value : LetValue .impure}
    (hcheck : callChecked decls vars value = true) :
    ∀ f args, value = .fap f args → ∀ values : List Runtime.Value,
      EvalArgs (Source.withCall (ghostRC (model primitives)) R) state args.toList values →
      ArgsFit decls f values := by
  rintro f args rfl values hev d hd rfl
  simp only [callChecked, List.all_eq_true] at hcheck
  exact argsKind_typed (primitives := primitives) h (by simpa using hcheck d hd)
    (Source.evalArgs_withCall (rt := Source.withCall (ghostRC (model primitives)) R)
      (c := (ghostRC (model primitives)).call) hev)

/-- A `let` value keeps the locals under primitives that keep them and calls `R` that keep them:
the projections and `isShared` keep the state, and a constructor keeps it or allocates. -/
theorem evalLet_locals (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    {state state' : (Source.withCall (ghostRC (model primitives)) R).State} {ty : Expr}
    {value : LetValue .impure} {result : (Source.withCall (ghostRC (model primitives)) R).Value}
    (h : EvalLet (Source.withCall (ghostRC (model primitives)) R) state ty value state' result) :
    Runtime.State.locals state' = Runtime.State.locals state := by
  cases h with
  | literal h => exact hkeeps.literal h
  | erased => rfl
  | closureApply _ _ h => exact hkeeps.applyClosure h
  | constructor _ h =>
      have h := congrArg (fun p : Runtime.State × Runtime.Value => p.1.locals)
        (ConstructorAllocation.iff_constructorAllocation_eq.mp h)
      refine h.symm.trans ?_
      show (Runtime.State.constructorAllocation state _ _).1.locals = state.locals
      unfold Runtime.State.constructorAllocation
      split <;> rfl
  | objectProjection _ h => exact congrArg State.locals (ObjectProjection.preservesState h)
  | usizeProjection _ h =>
      cases h
      rfl
  | scalarProjection _ h =>
      cases h
      rfl
  | fullApply _ h => exact hlocals _ _ _ _ _ h
  | partialApply _ h => exact hkeeps.partialApply h
  | reset _ h => exact hkeeps.reset h
  | reuse _ _ h => exact hkeeps.reuse h
  | box _ h => exact hkeeps.box h
  | unbox _ h => exact hkeeps.unbox h
  | isShared _ h => exact congrArg State.locals (IsShared.preservesState h)

/-- The value of a `let` that `letFits` accepts, in a state of `FieldsObjects`, fits the kind of
its type, when every call of `R`
of a function `f` with `kinds f = some kind`, at values that fit the parameters of the
declarations named `f` (`ArgsFit`), returns a value that fits `kind`, and the `let` applies
functions only at such values. -/
theorem evalLet_fits (hprims : primitives.FitsKinds)
    (hkinds : ∀ f kind, kinds f = some kind → ∀ (vs : List Runtime.Value) (s s' : Runtime.State)
      (v : Runtime.Value), R f vs s s' v → ArgsFit decls f vs → FieldsObjects s →
      ValueFits kind v)
    {state state' : (Source.withCall (ghostRC (model primitives)) R).State} {ty : Expr}
    {value : LetValue .impure} {result : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hargs : ∀ f args, value = .fap f args → ∀ values : List Runtime.Value,
      EvalArgs (Source.withCall (ghostRC (model primitives)) R) state args.toList values →
      ArgsFit decls f values)
    (hfits : letFits kinds ty value = true) (hstate : FieldsObjects state)
    (h : EvalLet (Source.withCall (ghostRC (model primitives)) R) state ty value state' result) :
    ValueFits (refType ty) result := by
  cases h with
  | erased =>
      simp only [letFits] at hfits
      revert hfits
      cases refType ty with
      | none =>
          intro _ address heq
          cases heq
      | some definite =>
          cases definite
          · exact fun _ => ⟨trivial, fun _ _ => rfl⟩
          · exact fun h => absurd h (by decide)
  | constructor _ h =>
      rename_i info _ _
      have h : ConstructorAllocation _ _ state state' result := h
      simp only [letFits] at hfits
      revert hfits
      cases hscalar : info.isScalar
      · have hresult := congrArg Prod.snd ((ConstructorAllocation.reference_iff hscalar).mp h)
        simp only [State.allocateConstructor, State.allocate] at hresult
        subst hresult
        cases refType ty with
        | none => exact fun h => absurd h (by decide)
        | some definite =>
            exact fun _ => ⟨trivial, fun _ heq => by cases heq⟩
      · obtain ⟨-, rfl⟩ := (ConstructorAllocation.scalar_iff hscalar).mp h
        cases refType ty with
        | none =>
            intro _ address heq
            cases heq
        | some definite =>
            cases definite
            · exact fun _ => ⟨trivial, fun _ _ => rfl⟩
            · exact fun h => absurd h (by decide)
  | objectProjection _ h =>
      have h : ObjectProjection _ _ state state' result := h
      simp only [letFits] at hfits
      exact (hstate.objectProjection h).weaken hfits
  | usizeProjection _ h =>
      cases h
      simp only [letFits, Option.isNone_iff_eq_none] at hfits
      rw [hfits]
      intro address heq
      cases heq
  | scalarProjection _ h =>
      cases h
      simp only [letFits, Option.isNone_iff_eq_none] at hfits
      rw [hfits]
      intro address heq
      cases heq
  | isShared _ h =>
      cases h
      simp only [letFits, Option.isNone_iff_eq_none] at hfits
      rw [hfits]
      intro address heq
      cases heq
  | fullApply hev hcall =>
      simp only [letFits, Option.any_eq_true] at hfits
      obtain ⟨kind, hkind, hfit⟩ := hfits
      exact (hkinds _ kind hkind _ _ _ _ hcall (hargs _ _ rfl _ hev) hstate).weaken hfit
  | literal h =>
      simp only [letFits] at hfits
      exact (hprims.literal h).weaken hfits
  | partialApply _ h =>
      simp only [letFits] at hfits
      exact (hprims.partialApply h).weaken hfits
  | closureApply _ _ h =>
      simp only [letFits] at hfits
      exact (hprims.applyClosure h).weaken hfits
  | reset _ h =>
      simp only [letFits] at hfits
      exact (hprims.reset h).weaken hfits
  | reuse _ _ h =>
      simp only [letFits] at hfits
      exact (hprims.reuse h).weaken hfits
  | box _ h =>
      simp only [letFits] at hfits
      exact (hprims.box h).weaken hfits
  | unbox _ h =>
      simp only [letFits] at hfits
      exact (hprims.unbox h).weaken hfits

/-- `let x : ty := value` keeps typed variables: those of another name than `x` read the same
values, and `x` reads a value that fits `ty` where `letFits` accepts the value. -/
theorem VarsTyped.letVars {vars : List (FVarId × Expr)} {state : Runtime.State}
    {d : LetDecl .impure} {value : Runtime.Value} (h : VarsTyped vars state)
    (hv : letFits kinds d.type d.value = true → ValueFits (refType d.type) value) :
    VarsTyped (Invariant.letVars kinds vars d) (state.write d.fvarId value) := by
  have hrest : VarsTyped (vars.filter (·.1.name != d.fvarId.name)) state :=
    fun x ty hmem => h x ty (List.mem_filter.mp hmem).1
  have hfresh : ∀ y ty', (y, ty') ∈ vars.filter (·.1.name != d.fvarId.name) →
      y.name ≠ d.fvarId.name :=
    fun y ty' hmem => by simpa using (List.mem_filter.mp hmem).2
  unfold Invariant.letVars
  split
  · have hfit := hv ‹_›
    refine hrest.write hfresh ?_
    revert hfit
    cases refType d.type <;> exact id
  · intro x ty hmem
    obtain ⟨v, hread, hfit⟩ := hrest x ty hmem
    exact ⟨v, by rw [State.read_write_of_name_ne _ _ _ _ (hfresh x ty hmem), hread], hfit⟩

/-- The kinds of the results of the functions with borrow flags (`signature ctx`) and no class in
`calls` that the result premise `hobject` of `OwningCall.closedTyped` gives: no reference at a
function with `scalar`, else a reference that is definite unless the function has `tagged`; no
kind at every other function. -/
def callKinds (ctx : Ctx) (calls : Name → Option CallClass) (scalar tagged : Name → Bool)
    (f : Name) : Option (Option Bool) :=
  if (calls f).isNone && (signature ctx f).isSome then
    some (if scalar f then none else some (!tagged f))
  else none

/-- `ArgsTyped` asks only the kinds of the parameters (`refType`): values that fit parameters
fit all parameters of the same kinds. -/
theorem ArgsTyped.congr : ∀ {params params' : List (Param .impure)} {values : List Runtime.Value},
    params.map (refType ·.type) = params'.map (refType ·.type) → ArgsTyped params values →
      ArgsTyped params' values
  | [], [], _, _, h => h
  | [], _ :: _, _, heq, _ => nomatch heq
  | _ :: _, [], _, heq, _ => nomatch heq
  | _ :: _, _ :: _, [], _, h => nomatch h.1
  | p :: ps, p' :: ps', v :: vs, heq, h => by
      simp only [List.map_cons, List.cons.injEq] at heq
      have ih := ArgsTyped.congr heq.2 (values := vs)
        ⟨by simpa using h.1, fun q w hmem => h.2 q w (by simp [hmem])⟩
      refine ⟨by simpa using ih.1, fun q w hmem => ?_⟩
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem
      · rw [← heq.1]
        exact h.2 p w (by simp)
      · exact ih.2 q w hmem

/-- `funCheckedCalls` of a join point, by its fields. -/
theorem funCheckedCalls_eq (d : FunDecl .impure) :
    funCheckedCalls joinParams joinVars decls kinds returns d =
      ((d.params.toList.map (refType ·.type) == (joinParams d.fvarId).map (refType ·.type)) &&
        decide ((d.params.toList.map (·.fvarId.name)).Nodup) &&
        checkedCalls joinParams joinVars decls kinds returns
          (bodyVars d.params.toList (joinVars d.fvarId)) d.value) := by
  cases d
  rfl

/-- Typed variables `vars` that cover `outer` (`varsCover`) make the variables of `outer` typed. -/
theorem VarsTyped.cover {vars outer : List (FVarId × Expr)} {state : Runtime.State}
    (h : VarsTyped vars state) (hcover : varsCover vars outer = true) :
    VarsTyped outer state := by
  intro x ty hmem
  simp only [varsCover, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hcover
  obtain ⟨⟨y, ty'⟩, hv, hy, hkind⟩ := hcover (x, ty) hmem
  obtain rfl : y = x := hy
  obtain ⟨value, hread, hfit⟩ := h y ty' hv
  refine ⟨value, hread, ?_⟩
  rw [← hkind]
  exact hfit

/-- Binding parameters of distinct names to values that fit them (`ArgsTyped`) in a state where
the variables `outer` are typed gives a state where the variables `bodyVars params outer` are
typed: the parameters (`ArgsTyped.vars`), and the variables of `outer` of other names, which the
binding keeps. -/
theorem VarsTyped.bindParams {params : List (Param .impure)} {outer : List (FVarId × Expr)}
    {values : List Runtime.Value} {state bound : Runtime.State} (h : VarsTyped outer state)
    (hargs : ArgsTyped params values) (hnames : (params.map (·.fvarId.name)).Nodup)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values state =
      some bound) :
    VarsTyped (bodyVars params outer) bound := by
  intro x ty hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact hargs.vars hnames hbind x ty hmem
  · obtain ⟨hmem, hfresh⟩ := List.mem_filter.mp hmem
    have hbind' := (bindParams_ghostRC (rt := model primitives) params values _).symm.trans hbind
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hfresh
    rw [CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_forall_ne hbind' hfresh]
    exact h x ty hmem

/-- A jump `jmp k args` to a join point `decl` that `funCheckedCalls` accepts at `k`, at arguments
that `checkedCalls` accepts from typed variables `vars` in a state of `FieldsObjects`, binds the
parameters of `decl` in a state where the variables `bodyVars` of its parameters and of
`joinVars k` are typed and every object field of the heap is an object, from which
`checkedCalls` accepts the code of `decl`. -/
theorem jump_typed {vars : List (FVarId × Expr)} {state bound : Runtime.State} {k : FVarId}
    {args : Array (Arg .impure)} {decl : FunDecl .impure} {values : List Runtime.Value}
    (h : VarsTyped vars state) (hf : FieldsObjects state)
    (hcheck : checkedCalls joinParams joinVars decls kinds returns vars (.jmp k args) = true)
    (hdecl : decl.fvarId = k ∧ funCheckedCalls joinParams joinVars decls kinds returns decl = true)
    (hargs : EvalArgs (Source.withCall (ghostRC (model primitives)) R) state args.toList values)
    (hbind : CertiLean.bindParams (Source.withCall (ghostRC (model primitives)) R)
      decl.params.toList values state = some bound) :
    VarsTyped (bodyVars decl.params.toList (joinVars k)) bound ∧ FieldsObjects bound ∧
      checkedCalls joinParams joinVars decls kinds returns
        (bodyVars decl.params.toList (joinVars k)) decl.value = true := by
  obtain ⟨rfl, hfun⟩ := hdecl
  simp only [funCheckedCalls_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfun
  simp only [checkedCalls, Bool.and_eq_true] at hcheck
  have hbind' : CertiLean.bindParams (ghostRC (model primitives)) decl.params.toList values
      state = some bound := (Source.bindParams_withCall R _ _ _).symm.trans hbind
  have htyped := (argsKind_typed (primitives := primitives) h hcheck.1
    (Source.evalArgs_withCall (rt := Source.withCall (ghostRC (model primitives)) R)
      (c := (ghostRC (model primitives)).call) hargs)).congr hfun.1.1.symm
  exact ⟨(h.cover hcheck.2).bindParams htyped hfun.1.2 hbind', hf.bindParams hbind', hfun.2⟩

/-- `funCheckedCalls` of every join point of a join environment, each bound at its own variable;
extended by a `jp` that `checkedCalls` accepts. -/
theorem joins_insert {joins : JoinEnv} {d : FunDecl .impure}
    (hjoins : ∀ j decl, joins j = some decl →
      decl.fvarId = j ∧ funCheckedCalls joinParams joinVars decls kinds returns decl = true)
    (hd : funCheckedCalls joinParams joinVars decls kinds returns d = true) :
    ∀ j decl, joins.insert d j = some decl →
      decl.fvarId = j ∧ funCheckedCalls joinParams joinVars decls kinds returns decl = true := by
  intro j decl hj
  simp only [JoinEnv.insert] at hj
  split at hj
  · cases hj
    exact ⟨(eq_of_beq ‹_›).symm, hd⟩
  · exact hjoins j decl hj

/-- `checkedCalls` of a `cases` gives `checkedCalls` of the code of every alternative, from the
same typed variables. -/
theorem casesCheckedCalls_alt {vars : List (FVarId × Expr)} {cs : Cases .impure}
    (h : casesCheckedCalls joinParams joinVars decls kinds returns vars cs = true) :
    ∀ alt ∈ cs.alts.toList,
      checkedCalls joinParams joinVars decls kinds returns vars alt.getCode = true := by
  obtain ⟨_, _, _, ⟨alts⟩⟩ := cs
  simp only [casesCheckedCalls, altsCheckedCalls] at h
  intro alt hmem
  induction alts with
  | nil => nomatch hmem
  | cons a alts ih =>
      simp only [altListCheckedCalls, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hmem
      · cases alt <;> simpa [altCheckedCalls, Alt.getCode] using h.1
      · exact ih h.2 hmem

/-- A run of a body that `checkedCalls` accepts from typed variables `vars` (`VarsTyped`) in a
state of `FieldsObjects` returns in a state of `FieldsObjects` and, at `returns = some kind`, a
value that fits `kind`, under primitives that keep the locals and `FieldsObjects` and calls `R`
that keep the locals, keep `FieldsObjects` at values with `ArgsFit` and return there values of the
kinds `kinds`: every `let` keeps both (`evalLet_fieldsObjects` at the stored arguments that
`objectArgs` accepts, `evalLet_fits`), every heap operation keeps `FieldsObjects`, and the
returned variable is a typed variable; a jump binds the parameters of a checked join point to
typed variables (`jump_typed`), under every join environment whose join points are checked
(`hjoins`). For every program and every such body. -/
theorem exec_fieldsObjects (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hkinds : ∀ f kind, kinds f = some kind → ∀ (vs : List Runtime.Value) (s s' : Runtime.State)
      (v : Runtime.Value), R f vs s s' v → ArgsFit decls f vs → FieldsObjects s →
      ValueFits kind v)
    (hheap : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → ArgsFit decls f vs →
      FieldsObjects s → FieldsObjects s')
    {joins : JoinEnv} {code : Code .impure}
    {state final : (Source.withCall (ghostRC (model primitives)) R).State}
    {value : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code
      (.returned value final))
    (hjoins : ∀ j decl, joins j = some decl →
      decl.fvarId = j ∧ funCheckedCalls joinParams joinVars decls kinds returns decl = true) :
    ∀ {vars : List (FVarId × Expr)}, VarsTyped vars state → FieldsObjects state →
      checkedCalls joinParams joinVars decls kinds returns vars code = true →
      FieldsObjects final ∧ ∀ kind, returns = some kind → ValueFits kind value := by
  generalize hres : ExecResult.returned value final = res at hexec
  induction hexec with
  | letStep hv _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls, Bool.and_eq_true] at hcheck
      have hargs := callChecked_args (R := R) h hcheck.1.1
      have hf' := evalLet_fieldsObjects hfields (fun f args heq values s' v hev hcall =>
          hheap f values _ s' v hcall (hargs f args heq values hev))
        (fun values hev => objectArgs_values h hcheck.1.2
          (Source.evalArgs_withCall (rt := Source.withCall (ghostRC (model primitives)) R)
            (c := (ghostRC (model primitives)).call) hev)) hv hf
      exact ih hjoins hres ((h.ofLocals (evalLet_locals hkeeps hlocals hv)).letVars
        (evalLet_fits hprims hkinds hargs · hf hv)) (hf'.ofHeap rfl) hcheck.2
  | joinPoint _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls, Bool.and_eq_true] at hcheck
      exact ih (joins_insert hjoins hcheck.1) hres h hf hcheck.2
  | jump hj ha hb _ ih =>
      intro vars h hf hcheck
      obtain ⟨hvars, hf', hbody⟩ := jump_typed h hf hcheck (hjoins _ _ hj) ha hb
      exact ih hjoins hres hvars hf' hbody
  | cases _ _ hs _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hs
      exact ih hjoins hres h hf (casesCheckedCalls_alt hcheck alt hmem)
  | «return» hv =>
      intro vars h hf hcheck
      injection hres with hvalue hfinal
      subst hvalue hfinal
      refine ⟨hf, fun kind hkind => ?_⟩
      subst hkind
      simp only [checkedCalls, Option.all_some, Option.any_eq_true] at hcheck
      obtain ⟨⟨y, ty⟩, hfind, hkind⟩ := hcheck
      have hkey := List.find?_some hfind
      simp only [beq_iff_eq] at hkey
      subst hkey
      obtain ⟨value', hread, hfit⟩ := h y ty (List.mem_of_find?_eq_some hfind)
      obtain rfl : value' = value := Option.some.inj (hread.symm.trans hv)
      refine ValueFits.weaken ?_ hkind
      revert hfit
      cases refType ty <;> exact id
  | unreachable => cases hres
  | objectSet _ _ hset _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact ih hjoins hres (h.ofLocals (ObjectSet.locals hset)) (hf.objectSet hset) hcheck
  | usizeSet _ _ hset _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact ih hjoins hres (h.ofLocals (USizeSet.locals hset)) (hf.usizeSet hset) hcheck
  | scalarSet _ _ hset _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact ih hjoins hres (h.ofLocals (ScalarSet.locals hset)) (hf.scalarSet hset) hcheck
  | setTag _ hset _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact ih hjoins hres (h.ofLocals (SetTag.locals hset)) (hf.setTag hset) hcheck
  | increment _ hinc _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact ih hjoins hres (h.ofLocals (congrArg State.locals hinc))
        (hf.ofHeap (congrArg State.heap hinc))
        hcheck
  | decrement _ hdec _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact ih hjoins hres (h.ofLocals (congrArg State.locals hdec))
        (hf.ofHeap (congrArg State.heap hdec))
        hcheck
  | delete _ hdel _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact ih hjoins hres (h.ofLocals (congrArg State.locals hdel))
        (hf.ofHeap (congrArg State.heap hdel))
        hcheck

/-- A run of a body that `checkedCalls` accepts from typed variables `vars` (`VarsTyped`) in a
state of `FieldsObjects` is a run under the calls of `R` at values with `ArgsFit` from states of
`FieldsObjects`, under primitives that keep the locals and `FieldsObjects` and calls `R` that keep
the locals, keep `FieldsObjects` at values with `ArgsFit` and return there values of the kinds
`kinds`: every step keeps the typed variables and `FieldsObjects` (as in `exec_fieldsObjects`),
and every `let` applies functions only at values with `ArgsFit` (`callChecked_args`,
`evalLet_restrict`), under every join environment whose join points are checked (`hjoins`). For
every program and every such body. -/
theorem exec_fieldsRestrict (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hkinds : ∀ f kind, kinds f = some kind → ∀ (vs : List Runtime.Value) (s s' : Runtime.State)
      (v : Runtime.Value), R f vs s s' v → ArgsFit decls f vs → FieldsObjects s →
      ValueFits kind v)
    (hheap : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → ArgsFit decls f vs →
      FieldsObjects s → FieldsObjects s')
    {joins : JoinEnv} {code : Code .impure}
    {state : (Source.withCall (ghostRC (model primitives)) R).State}
    {res : ExecResult (Source.withCall (ghostRC (model primitives)) R)}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code res)
    (hjoins : ∀ j decl, joins j = some decl →
      decl.fvarId = j ∧ funCheckedCalls joinParams joinVars decls kinds returns decl = true) :
    ∀ {vars : List (FVarId × Expr)}, VarsTyped vars state → FieldsObjects state →
      checkedCalls joinParams joinVars decls kinds returns vars code = true →
      Exec (Source.withCall (Source.withCall (ghostRC (model primitives)) R)
          fun f vs s s' v => R f vs s s' v ∧ ArgsFit decls f vs ∧ FieldsObjects s) joins state
        code
        (Source.ExecResult.withCall (Source.withCall (ghostRC (model primitives)) R) _ res) := by
  induction hexec with
  | letStep hv _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls, Bool.and_eq_true] at hcheck
      have hargs := callChecked_args (R := R) h hcheck.1.1
      have hf' := evalLet_fieldsObjects hfields (fun f args heq values s' v hev hcall =>
          hheap f values _ s' v hcall (hargs f args heq values hev))
        (fun values hev => objectArgs_values h hcheck.1.2
          (Source.evalArgs_withCall (rt := Source.withCall (ghostRC (model primitives)) R)
            (c := (ghostRC (model primitives)).call) hev)) hv hf
      exact .letStep (evalLet_restrict (fun f args hlv vs hev hcall =>
          ⟨hcall, hargs f args hlv vs hev, hf⟩) hv)
        (ih hjoins ((h.ofLocals (evalLet_locals hkeeps hlocals hv)).letVars
          (evalLet_fits hprims hkinds hargs · hf hv)) (hf'.ofHeap rfl) hcheck.2)
  | joinPoint _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls, Bool.and_eq_true] at hcheck
      exact .joinPoint (ih (joins_insert hjoins hcheck.1) h hf hcheck.2)
  | jump hj ha hb _ ih =>
      intro vars h hf hcheck
      obtain ⟨hvars, hf', hbody⟩ := jump_typed h hf hcheck (hjoins _ _ hj) ha hb
      exact .jump hj (Source.evalArgs_withCall ha) ((Source.bindParams_withCall _ _ _ _).trans hb)
        (ih hjoins hvars hf' hbody)
  | cases hd ht hs _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hs
      exact .cases hd ht hs (ih hjoins h hf (casesCheckedCalls_alt hcheck alt hmem))
  | «return» hv => exact fun _ _ _ => .return hv
  | unreachable => exact fun _ _ _ => .unreachable
  | objectSet h1 h2 hset _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact .objectSet h1 (Source.evalArg_withCall h2) hset
        (ih hjoins (h.ofLocals (ObjectSet.locals hset)) (hf.objectSet hset) hcheck)
  | usizeSet h1 h2 hset _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact .usizeSet h1 h2 hset
        (ih hjoins (h.ofLocals (USizeSet.locals hset)) (hf.usizeSet hset) hcheck)
  | scalarSet h1 h2 hset _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact .scalarSet h1 h2 hset
        (ih hjoins (h.ofLocals (ScalarSet.locals hset)) (hf.scalarSet hset) hcheck)
  | setTag h1 hset _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact .setTag h1 hset (ih hjoins (h.ofLocals (SetTag.locals hset)) (hf.setTag hset) hcheck)
  | increment h1 hinc _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact .increment h1 hinc (ih hjoins (h.ofLocals (congrArg State.locals hinc))
        (hf.ofHeap (congrArg State.heap hinc)) hcheck)
  | decrement h1 hdec _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact .decrement h1 hdec (ih hjoins (h.ofLocals (congrArg State.locals hdec))
        (hf.ofHeap (congrArg State.heap hdec)) hcheck)
  | delete h1 hdel _ ih =>
      intro vars h hf hcheck
      simp only [checkedCalls] at hcheck
      exact .delete h1 hdel (ih hjoins (h.ofLocals (congrArg State.locals hdel))
        (hf.ofHeap (congrArg State.heap hdel)) hcheck)

/-- A body run from parameters bound to values that fit their types (`ArgsTyped`) in a state of
`FieldsObjects`, under calls `R` below the closed calls of `decls` over primitives that keep the
locals and `FieldsObjects`, that keep `FieldsObjects` at values with `ArgsFit`, of a body that
`checkedCalls` accepts from the parameters, is a run under calls below `R` that apply each function
`f` only at values with `ArgsFit decls f` and from states of `FieldsObjects`
(`exec_fieldsRestrict`), and fits the same `cases` (`CasesFit.restrict`): the body run that
`OwningCall.closedTyped` asks for at `inv := fun _ _ => FieldsObjects`, for every program and every
body. -/
theorem exec_typed {params : List (Param .impure)} {values : List Runtime.Value}
    {state bound : Runtime.State} {body : Code .impure}
    {res : ExecResult (Source.withCall (ghostRC (model primitives)) R)}
    {fit : Runtime.State → Alt .impure → Runtime.Value → Prop}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hsub : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v →
      Source.closedCall (rt := ghostRC (model primitives)) decls primitives.call
        Source.Model.enter Source.Model.leave f vs s s' v)
    (hkinds : ∀ f kind, kinds f = some kind → ∀ (vs : List Runtime.Value) (s s' : Runtime.State)
      (v : Runtime.Value), R f vs s s' v → ArgsFit decls f vs → FieldsObjects s →
      ValueFits kind v)
    (hheap : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → ArgsFit decls f vs →
      FieldsObjects s → FieldsObjects s')
    (hargs : ArgsTyped params values) (hnames : (params.map (·.fvarId.name)).Nodup)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values state = some bound)
    (hstate : FieldsObjects state)
    (hcheck : checkedCalls joinParams joinVars decls kinds returns
      (params.map fun param => (param.fvarId, param.type))
      body = true)
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body res)
    (hfit : CasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps bound body) :
    ∃ c : Source.CallRel (Source.withCall (ghostRC (model primitives)) R),
      (∀ f vs s s' v, c f vs s s' v → R f vs s s' v ∧ ArgsFit decls f vs ∧ FieldsObjects s) ∧
      Exec (Source.withCall (Source.withCall (ghostRC (model primitives)) R) c) .empty bound body
        (Source.ExecResult.withCall (Source.withCall (ghostRC (model primitives)) R) c res) ∧
      CasesFit (Source.withCall (Source.withCall (ghostRC (model primitives)) R) c) fit jumps
        bound body :=
  ⟨_, fun _ _ _ _ _ h => h,
    exec_fieldsRestrict hkeeps hprims hfields
      (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h)) hkinds hheap hexec
      (fun _ _ h => by simp [JoinEnv.empty] at h) (hargs.vars hnames hbind)
      (hstate.bindParams hbind) hcheck,
    CasesFit.restrict (fun _ _ _ _ _ h => h.1) body (fun _ _ _ h => h) hfit⟩

/-- `KindResults ctx calls scalar tagged`: the result of a call of a function with a kind in
`callKinds` fits that kind; a result condition for `OwningCall.closedTyped`. -/
def KindResults (ctx : Ctx) (calls : Name → Option CallClass) (scalar tagged : Name → Bool) :
    Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop :=
  fun f _ _ _ v => ∀ kind, callKinds ctx calls scalar tagged f = some kind → ValueFits kind v

/-- The result premise `hobject` of `OwningCall.closedTyped` at the result condition
`KindResults`. -/
theorem KindResults.object {ctx : Ctx} {calls : Name → Option CallClass}
    {scalar tagged : Name → Bool} :
    ∀ function flags, signature ctx function = some flags → calls function = none →
      ∀ values state state' result,
      KindResults ctx calls scalar tagged function values state state' result →
      if scalar function then ∀ address, result ≠ .heap address
      else result.IsObject ∧ ∀ payload, result = .tagged payload → tagged function = true := by
  intro function flags hsign hnone values state state' result h
  have hfit := h (if scalar function then none else some (!tagged function))
    (by simp [callKinds, hnone, hsign])
  cases hscalar : scalar function
  · simp only [hscalar, Bool.false_eq_true, ↓reduceIte, ValueFits] at hfit ⊢
    exact ⟨hfit.1, fun payload heq => by simpa using hfit.2 payload heq⟩
  · simp only [hscalar, ↓reduceIte] at hfit ⊢
    exact hfit

/-- Every closed call of `decls` over primitives that keep the locals, the kinds and the fields of
the heap, whose calls at values that fit the parameters keep `FieldsObjects` and return values that
fit the kinds `kinds` of their functions (`hcall`), of a program whose bodies `checkedCalls` accepts
from their parameters at `kinds`, at some tables of join parameters and of variables in scope at
join points of each body, with their returns at the kind of their declaration (`hchecked`), applied
at values that fit the parameters (`ArgsFit`), from a state of `FieldsObjects`, keeps
`FieldsObjects` and returns a value that fits the kind of its function, for every program: by the
induction of `closedCall`, with `exec_fieldsObjects` at each body. Both conclusions are stated
under `FieldsObjects state`, the result kind included: a field read (`oproj`) is typed at `tobj`,
and the value it reads is an object only when every object field of the heap is an object, so
over an arbitrary heap the theorem gives no result kind. -/
theorem closedCall_typed (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hnames : ∀ d ∈ decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind, kinds f = some kind → ValueFits kind v)
    (hchecked : ∀ d ∈ decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars decls kinds (kinds d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    {function : Name} {values : List Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value}
    (h : Source.closedCall (rt := ghostRC (model primitives)) decls primitives.call
      Source.Model.enter Source.Model.leave function values state state' value)
    (hfit : ArgsFit decls function values) :
    FieldsObjects state → FieldsObjects state' ∧
      ∀ kind, kinds function = some kind → ValueFits kind value := by
  let T : Source.CallRel (ghostRC (model primitives)) := fun f vs s s' v =>
    Source.closedCall (rt := ghostRC (model primitives)) decls primitives.call
      Source.Model.enter Source.Model.leave f vs s s' v ∧ (ArgsFit decls f vs →
      FieldsObjects s → FieldsObjects s' ∧ ∀ kind, kinds f = some kind → ValueFits kind v)
  refine (h T (fun f vs s s' v hp => ⟨Source.closedCall_prim hp, fun hf hs =>
    ⟨(hcall f vs s s' v hp hf).1 hs, (hcall f vs s s' v hp hf).2⟩⟩) ?_).2 hfit
  intro d hd body hval vs s s₀ v s₁ hbind hexec
  have hlocals : ∀ f vs (s s' : Runtime.State) v, T f vs s s' v → s'.locals = s.locals :=
    fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps h.1
  have hkinds : ∀ f kind, kinds f = some kind → ∀ (vs : List Runtime.Value)
      (s s' : Runtime.State) (v : Runtime.Value), T f vs s s' v → ArgsFit decls f vs →
      FieldsObjects s → ValueFits kind v :=
    fun _ kind hkind _ _ _ _ h hf hs => (h.2 hf hs).2 kind hkind
  have hheap : ∀ f vs (s s' : Runtime.State) v, T f vs s s' v → ArgsFit decls f vs →
      FieldsObjects s → FieldsObjects s' :=
    fun _ _ _ _ _ h hf hs => (h.2 hf hs).1
  refine ⟨Source.closedCall_body hd hval hbind
    (Source.exec_mono (rt := Source.withCall (ghostRC (model primitives)) T)
      (c := Source.closedCall (rt := ghostRC (model primitives)) decls primitives.call
        Source.Model.enter Source.Model.leave) (fun _ _ _ _ _ h => h.1) hexec), fun hf hs => ?_⟩
  have htyped := (hf d hd rfl).vars (hnames d hd) hbind
  obtain ⟨_, _, hcheck⟩ := hchecked d hd body hval
  have hentry : FieldsObjects s₀ :=
    (hs.ofHeap rfl : FieldsObjects (Source.Model.enter s)).bindParams hbind
  have hrun := exec_fieldsObjects hkeeps hprims hfields hlocals hkinds hheap hexec
    (fun _ _ h => by simp [JoinEnv.empty] at h) htyped hentry hcheck
  exact ⟨hrun.1.ofHeap rfl, hrun.2⟩

/-- The body premise `hbody` of `OwningCall.closedTyped` as in `bodies_fields`, with its premise
on the `cases` of the body runs (`hcases`) asked only at the bindings of the calls from a caller
state of a condition `cond` of the function, the values and the state (the layouts of the
arguments, `CallLayouts`, for `CasesFit.ofLayouts`), where the condition is passed to `hcases`
at the binding. For every program and every condition:
`closedCall_typed` gives the kinds and `FieldsObjects` of the calls, `exec_fieldsRestrict` the run
under calls at typed values from states of `FieldsObjects`, `exec_fieldsObjects` its result. -/
theorem bodies_fieldsAt {pre : Name → List Runtime.Value → Prop}
    {cond : Name → List Runtime.Value → Runtime.State → Prop}
    {P : Source.Program} {W : Witness} {scalar tagged : Name → Bool}
    {calls : Name → Option CallClass}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit P.decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds { program := P, witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v)
    (hpre : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, ArgsFit P.decls function values → pre function values)
    (hchecked : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P.decls
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hcases : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, cond d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps bound body) :
    ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ArgsTyped d.params.toList values → ∀ state bound result final, FieldsObjects state →
        cond d.name values state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        ∃ (R' : Source.CallRel (ghostRC (model primitives)))
          (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop),
          (∀ function values state state' result, R' function values state state' result →
            R function values state state' result ∧ ∀ flags,
              signature { program := P, witness := W, entries := [] } function = some flags →
              calls function = none → pre function values ∧
                (∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) ∧
                FieldsObjects state) ∧
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          CasesFit (ghostRC (model { primitives with call := R' })) AltValue jumps bound body ∧
          KindResults { program := P, witness := W, entries := [] } calls scalar tagged d.name
            values state (Source.Model.leave state final) result := by
  intro R hsub d hd body hval values _ hargs state bound result final hstate hcond hbind hexec
  have htyped : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → ArgsFit P.decls f vs →
      FieldsObjects s → FieldsObjects s' ∧ ∀ kind,
        callKinds { program := P, witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v :=
    fun _ _ _ _ _ h hf => closedCall_typed hkeeps hprims hfields hnames hcall hchecked
      (hsub _ _ _ _ _ h) hf
  have hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals :=
    fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h)
  have hkinds : ∀ f kind, callKinds { program := P, witness := W, entries := [] } calls scalar
      tagged f = some kind → ∀ (vs : List Runtime.Value) (s s' : Runtime.State)
      (v : Runtime.Value), R f vs s s' v → ArgsFit P.decls f vs → FieldsObjects s →
      ValueFits kind v :=
    fun _ kind hkind _ _ _ _ h hf hs => (htyped _ _ _ _ _ h hf hs).2 kind hkind
  have hheap : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → ArgsFit P.decls f vs →
      FieldsObjects s → FieldsObjects s' :=
    fun _ _ _ _ _ h hf hs => (htyped _ _ _ _ _ h hf hs).1
  have hvars := hargs.vars (hnames d hd) hbind
  obtain ⟨_, _, hcheck⟩ := hchecked d hd body hval
  have hentry : FieldsObjects bound :=
    (hstate.ofHeap rfl : FieldsObjects (Source.Model.enter state)).bindParams hbind
  refine ⟨fun f vs s s' v => R f vs s s' v ∧ ArgsFit P.decls f vs ∧ FieldsObjects s, jumps,
    fun f vs s s' v h => ⟨h.1, fun flags hsign hnone =>
        ⟨hpre f flags hsign hnone vs h.2.1, h.2.1, h.2.2⟩⟩,
    exec_fieldsRestrict hkeeps hprims hfields hlocals hkinds hheap hexec
      (fun _ _ h => by simp [JoinEnv.empty] at h) hvars hentry hcheck,
    CasesFit.restrict (fun _ _ _ _ _ h => h.1) body (fun _ _ _ h => h)
      (hcases R hsub d hd body hval values hargs state bound hcond hbind), ?_⟩
  exact (exec_fieldsObjects hkeeps hprims hfields hlocals hkinds hheap hexec
    (fun _ _ h => by simp [JoinEnv.empty] at h) hvars hentry hcheck).2

/-- The body premise `hbody` of `OwningCall.closedTyped` from the caller states of `FieldsObjects`
at the result condition `KindResults` of the kinds `callKinds`, without its premise on the calls of
the run (the run does not use it), so at every call condition `inv` that gives `FieldsObjects` of
the caller state (`fun _ _ => FieldsObjects`, or `FieldsObjects` and `CtorsAt`), at a precondition
`pre` that holds at the functions with borrow flags and no class at values that fit the parameters
(`hpre`), under primitives that keep the locals, the kinds and `FieldsObjects`, whose calls at
values that fit the parameters keep `FieldsObjects` and return values of the kinds `callKinds`
(`hcall`), for every program whose bodies `checkedCalls` accepts from their parameters, at some
tables of join parameters and of variables in scope at join points of each body, with their returns
at the kind of their declaration (`hchecked`) and fit their `cases` under every call relation below
the closed calls (`hcases`, by `CasesFit.ofEveryAlt` for a body without `cases`): `bodies_fieldsAt`
at the condition `True`. -/
theorem bodies_fields {pre : Name → List Runtime.Value → Prop}
    {P : Source.Program} {W : Witness} {scalar tagged : Name → Bool}
    {calls : Name → Option CallClass}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit P.decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds { program := P, witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v)
    (hpre : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, ArgsFit P.decls function values → pre function values)
    (hchecked : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P.decls
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hcases : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps bound body) :
    ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, pre d.name values →
      ArgsTyped d.params.toList values → ∀ state bound result final, FieldsObjects state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        ∃ (R' : Source.CallRel (ghostRC (model primitives)))
          (jumps : FVarId → List (Arg .impure) → Runtime.State → Prop),
          (∀ function values state state' result, R' function values state state' result →
            R function values state state' result ∧ ∀ flags,
              signature { program := P, witness := W, entries := [] } function = some flags →
              calls function = none → pre function values ∧
                (∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) ∧
                FieldsObjects state) ∧
          Exec (Source.withCall (ghostRC (model primitives)) R') .empty bound body
            (.returned result final) ∧
          CasesFit (ghostRC (model { primitives with call := R' })) AltValue jumps bound body ∧
          KindResults { program := P, witness := W, entries := [] } calls scalar tagged d.name
            values state (Source.Model.leave state final) result :=
  fun R hsub d hd body hval values hp hargs state bound result final hstate =>
    bodies_fieldsAt (cond := fun _ _ _ => True) hkeeps hprims hfields hnames hcall hpre hchecked
      (fun R h d hd b hv vs ha s b' _ => hcases R h d hd b hv vs ha s b') R hsub d hd body hval
      values hp hargs state bound result final hstate trivial

end Typed

end CertiLean.Source.Ownership.Invariant
