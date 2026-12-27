/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Base.Names
public meta import Lean

public import CertiLean.Base.Names
public import CertiLean.ToClight.Ready.Section

import all CertiLean.EmitC.Ready.Basic
import all CertiLean.EmitC.Ready.Joins
import all CertiLean.EmitC.Ready.Jumps
import all CertiLean.EmitC.Ready.Names
import all CertiLean.EmitC.Ready.Objects
import all CertiLean.EmitC.Ready.Returns
import all CertiLean.ToClight.Ready.Labels

/-!
# The readiness of a function section in one pass

`FunctionSectionReadiness.check` makes seven checks. Each of them goes through every body and builds a certificate, and
both cost a kernel evaluation more than the tests at the nodes. This module makes all tests of a node at once and gives
a `Bool`:

* `OnePass.codeOk` makes the tests at the nodes of a body, by structural recursion. Whether no two labels of a body are
  equal stays the test of `GeneratedLabelReadiness.distinct`, one walk of its own;
* `OnePass.sectionOk` makes the tests of all declarations of a section;
* `OnePass.check_isSome`: the seven checks accept a section that the pass accepts. A checker of bodies with fuel accepts
  a node when the tests hold there and it accepts the bodies below (`OnePass.Accepts`), and so it accepts a body that
  passes (`OnePass.Accepts.code`).

The pass may reject a section that `check` accepts. `checkOnce` runs `check` then, so it is `check` (`checkOnce_eq`):
a test that rejects too much costs time and changes no result.
-/

@[expose] public section

namespace CertiLean.EmitC.FunctionSectionReadiness

namespace OnePass

open Lean Compiler.LCNF CertiLean.EmitC.Direct

open Elab Term in
/-- The constant that the identifier names, a private one of an imported module included. -/
scoped elab:max "private% " id:ident : term => do
  elabTerm (mkCIdentFrom id (← CertiLean.Tactic.resolveConst id)) none

open Elab Tactic in
/-- Unfold the constant that the identifier names, a private one of an imported module included. -/
scoped elab "unfold_private " id:ident : tactic => do
  evalTactic (← `(tactic| unfold $(mkCIdentFrom id (← CertiLean.Tactic.resolveConst id)):ident))

variable {context : Direct.Context} {binder : FVarId → Option Name} {result : Expr}

/-! ## The tests at the nodes -/

/-- Whether two impure types have one C type. -/
def same (left right : Expr) : Bool :=
  match ofImpureType? left, ofImpureType? right with
  | some a, some b => Readiness.sameImpureSurfaceType a b
  | _, _ => false

/-- Two types that are `same` have one C type, and the translation of each gives it. -/
theorem same_types {left right : Expr} (equal : same left right = true) :
    ∃ type, ofImpureType left = .ok type ∧ ofImpureType right = .ok type := by
  unfold same at equal
  split at equal
  · next a b first second =>
    cases Readiness.sameImpureSurfaceType_eq equal
    exact ⟨a, by simp only [ofImpureType, first], by simp only [ofImpureType, second]⟩
  · cases equal

/-- Whether the local `x` has an object type. -/
def objectLocal (context : Direct.Context) (x : FVarId) : Bool :=
  match context.localType x with
  | some type => isObjectType type
  | none => false

/-- Whether every argument that is a local has an object type. -/
def objects (context : Direct.Context) : List (Arg .impure) → Bool
  | [] => true
  | .erased :: rest => objects context rest
  | .fvar x :: rest => objectLocal context x && objects context rest

/-- The local `x` has the binder `name` and the C type of `type`. -/
def bound (context : Direct.Context) (binder : FVarId → Option Name) (x : FVarId) (name : Name) (type : Expr) : Bool :=
  (match binder x with
    | some raw => Utf8.Name.bytesEq raw name
    | none => false) &&
  match context.localType x with
    | some t => same t type
    | none => false

/-- The tests at the value of a `let`. The locals that a projection, an exclusiveness test and a reuse read have object
types. So have the arguments of an application, a constructor, a reuse and a partial application, and the result of an
application, a boxing, a reuse and a constructor with fields. -/
def valueOk (context : Direct.Context) (d : LetDecl .impure) : Bool :=
  match d.value with
  | .fvar f args => isObjectType d.type && (objectLocal context f && objects context args.toList)
  | .ctor info args =>
      objects context args.toList && ((info.size == 0 && info.usize == 0 && info.ssize == 0) || isObjectType d.type)
  | .reuse x _ _ args => isObjectType d.type && (objectLocal context x && objects context args.toList)
  | .oproj _ x | .uproj _ x | .sproj _ _ x | .isShared x => objectLocal context x
  | .pap _ args => objects context args.toList
  | .box _ _ => isObjectType d.type
  | _ => true

/-- Whether each parameter is `bound`. -/
def paramsOk (context : Direct.Context) (binder : FVarId → Option Name) : List (Param .impure) → Bool
  | [] => true
  | p :: ps => bound context binder p.fvarId p.binderName p.type && paramsOk context binder ps

/-- Whether two lists of parameters have the same binder names and C types. -/
def sameParams : List (Param .impure) → List (Param .impure) → Bool
  | [], [] => true
  | p :: ps, q :: qs => Utf8.Name.bytesEq p.binderName q.binderName && (same p.type q.type && sameParams ps qs)
  | _, _ => false

/-- The tests at a join point: the context has it with its own name and parameters, and each parameter is `bound`. -/
def joinOk (context : Direct.Context) (binder : FVarId → Option Name) (d : FunDecl .impure) : Bool :=
  match context.joinInfo d.fvarId with
  | none => false
  | some resolved => Utf8.Name.bytesEq resolved.binderName d.binderName &&
      (sameParams resolved.params.toList d.params.toList && paramsOk context binder d.params.toList)

/-- No argument has a C name with a number of `names`. -/
noncomputable def apart (context : Direct.Context) (names : List Nat) : List (Arg .impure) → Bool
  | [] => true
  | .erased :: rest => apart context names rest
  | .fvar x :: rest => (match context.localName x with
      | some name => !names.contains (Utf8.nameNumber name)
      | none => true) && apart context names rest

/-- Whether each argument of a jump has the C type of its parameter. An erased argument needs a parameter of object
type. -/
def jumpTypes (context : Direct.Context) : List (Param .impure) → List (Arg .impure) → Bool
  | [], [] => true
  | p :: ps, .erased :: as => isObjectType p.type && jumpTypes context ps as
  | p :: ps, .fvar x :: as => (match context.localType x with
      | some t => same t p.type
      | none => false) && jumpTypes context ps as
  | _, _ => false

/-- The tests at a jump: the context has its join point, the arguments have the types of the parameters, and no argument
has the C name of a parameter. -/
noncomputable def jumpOk (context : Direct.Context) (x : FVarId) (args : Array (Arg .impure)) : Bool :=
  match context.joinInfo x with
  | none => false
  | some join => jumpTypes context join.params.toList args.toList &&
      apart context (join.params.toList.map fun p => Utf8.nameNumber (binderName p.binderName)) args.toList

/-- Whether the local `x` has the C type of the result type `result`. -/
def returnOk (context : Direct.Context) (result : Expr) (x : FVarId) : Bool :=
  match context.localType x with
  | some t => same t result
  | none => false

/-! ## The pass -/

noncomputable section

set_option backward.match.sparseCases false in
mutual

/-- All tests at the nodes of a body with the result type `result`. -/
def codeOk (context : Direct.Context) (binder : FVarId → Option Name) (result : Expr) : Code .impure → Bool
  | .let d next =>
      bound context binder d.fvarId d.binderName d.type && (valueOk context d && codeOk context binder result next)
  | .jp d next => joinBody context binder result d && codeOk context binder result next
  | .jmp x args => jumpOk context x args
  | .cases c => casesOk context binder result c
  | .return x => returnOk context result x
  | .unreach _ => true
  | .oset x _ value next => objectLocal context x && (objects context [value] && codeOk context binder result next)
  | .inc x _ _ _ next | .dec x _ _ _ _ next | .del x next | .setTag x _ next | .uset x _ _ next
  | .sset x _ _ _ _ next =>
      objectLocal context x && codeOk context binder result next
termination_by structural code => code

/-- The tests at a join point and in its body. -/
def joinBody (context : Direct.Context) (binder : FVarId → Option Name) (result : Expr) : FunDecl .impure → Bool
  | .mk x name params type body =>
      joinOk context binder (.mk x name params type body) && codeOk context binder result body
termination_by structural d => d

/-- The tests in the arms of a `cases`. -/
def casesOk (context : Direct.Context) (binder : FVarId → Option Name) (result : Expr) : Cases .impure → Bool
  | .mk _ _ _ arms => arrayOk context binder result arms
termination_by structural c => c

/-- The tests in an array of arms. -/
def arrayOk (context : Direct.Context) (binder : FVarId → Option Name) (result : Expr) : Array (Alt .impure) → Bool
  | ⟨arms⟩ => altsOk context binder result arms
termination_by structural arms => arms

/-- The tests in a list of arms. -/
def altsOk (context : Direct.Context) (binder : FVarId → Option Name) (result : Expr) : List (Alt .impure) → Bool
  | [] => true
  | arm :: arms => altOk context binder result arm && altsOk context binder result arms
termination_by structural arms => arms

/-- The tests in the body of an arm. -/
def altOk (context : Direct.Context) (binder : FVarId → Option Name) (result : Expr) : Alt .impure → Bool
  | .ctorAlt _ code | .default code => codeOk context binder result code
termination_by structural arm => arm

end

end

/-! ## A checker with fuel accepts what the pass accepts -/

/-- `run`, a checker of bodies with fuel, accepts a node when the tests of the pass hold there and it accepts the
bodies below. -/
structure Accepts (context : Direct.Context) (binder : FVarId → Option Name) (result : Expr)
    (run : Nat → Code .impure → Bool) : Prop where
  letDecl {n d next} : bound context binder d.fvarId d.binderName d.type = true → valueOk context d = true →
    run n next = true → run (n + 1) (.let d next) = true
  joinPoint {n d next} : joinOk context binder d = true → run n d.value = true → run n next = true →
    run (n + 1) (.jp d next) = true
  jump {n x args} : jumpOk context x args = true → run (n + 1) (.jmp x args) = true
  cases {n c} : (∀ arm ∈ c.alts.toList, run n arm.getCode = true) → run (n + 1) (.cases c) = true
  returned {n x} : returnOk context result x = true → run (n + 1) (.return x) = true
  unreachable {n type} : run (n + 1) (.unreach type) = true
  oset {n x i value next} : objectLocal context x = true → objects context [value] = true → run n next = true →
    run (n + 1) (.oset x i value next) = true
  uset {n x i y next} : objectLocal context x = true → run n next = true → run (n + 1) (.uset x i y next) = true
  sset {n x i o y t next} : objectLocal context x = true → run n next = true → run (n + 1) (.sset x i o y t next) = true
  setTag {n x t next} : objectLocal context x = true → run n next = true → run (n + 1) (.setTag x t next) = true
  inc {n x k c p next} : objectLocal context x = true → run n next = true → run (n + 1) (.inc x k c p next) = true
  dec {n x k c p o next} : objectLocal context x = true → run n next = true → run (n + 1) (.dec x k c p o next) = true
  del {n x next} : objectLocal context x = true → run n next = true → run (n + 1) (.del x next) = true

/-- In a list of arms that passes, the body of each arm passes and needs less fuel than the list. -/
theorem alts_code : ∀ (arms : List (Alt .impure)), altsOk context binder result arms = true → ∀ arm ∈ arms,
    codeOk context binder result arm.getCode = true ∧ codeFuel arm.getCode < altsFuel arms
  | [], _, _, member => nomatch member
  | arm :: arms, ok, other, member => by
      rw [altsOk, Bool.and_eq_true] at ok
      rw [altsFuel]
      cases member with
      | head =>
        cases arm with
        | ctorAlt _ code | default code =>
          have here := ok.1
          rw [altOk] at here
          refine ⟨here, ?_⟩
          simp only [Alt.getCode, altFuel]
          omega
        | alt _ _ _ impossible => cases impossible
      | tail _ member =>
        have ⟨here, fuel⟩ := alts_code arms ok.2 other member
        exact ⟨here, by omega⟩

/-- Fuel for all nodes of the body is enough. -/
theorem Accepts.code {run : Nat → Code .impure → Bool} (accepts : Accepts context binder result run) :
    ∀ (n : Nat) (code : Code .impure), codeOk context binder result code = true → codeFuel code < n → run n code = true
  | 0, _, _, fuel => absurd fuel (Nat.not_lt_zero _)
  | n + 1, code, ok, fuel => by
      cases code with
      | «let» d next =>
        rw [codeOk, Bool.and_eq_true, Bool.and_eq_true] at ok
        rw [codeFuel] at fuel
        exact accepts.letDecl ok.1 ok.2.1 (accepts.code n next ok.2.2 (by omega))
      | «fun» _ _ impossible => cases impossible
      | jp d next =>
        obtain ⟨x, name, params, type, body⟩ := d
        rw [codeOk, joinBody, Bool.and_eq_true, Bool.and_eq_true] at ok
        rw [codeFuel, funDeclFuel] at fuel
        exact accepts.joinPoint ok.1.1 (accepts.code n body ok.1.2 (by omega)) (accepts.code n next ok.2 (by omega))
      | jmp x args => rw [codeOk] at ok; exact accepts.jump ok
      | cases c =>
        obtain ⟨name, type, x, ⟨arms⟩⟩ := c
        rw [codeOk, casesOk, arrayOk] at ok
        rw [codeFuel, casesFuel] at fuel
        refine accepts.cases fun arm member => ?_
        have ⟨here, less⟩ := alts_code arms ok arm member
        exact accepts.code n _ here (by omega)
      | «return» x => rw [codeOk] at ok; exact accepts.returned ok
      | unreach type => exact accepts.unreachable
      | oset x i value next =>
        rw [codeOk, Bool.and_eq_true, Bool.and_eq_true] at ok
        rw [codeFuel] at fuel
        exact accepts.oset ok.1 ok.2.1 (accepts.code n next ok.2.2 (by omega))
      | uset x i y next =>
        rw [codeOk, Bool.and_eq_true] at ok
        rw [codeFuel] at fuel
        exact accepts.uset ok.1 (accepts.code n next ok.2 (by omega))
      | sset x i o y t next =>
        rw [codeOk, Bool.and_eq_true] at ok
        rw [codeFuel] at fuel
        exact accepts.sset ok.1 (accepts.code n next ok.2 (by omega))
      | setTag x t next =>
        rw [codeOk, Bool.and_eq_true] at ok
        rw [codeFuel] at fuel
        exact accepts.setTag ok.1 (accepts.code n next ok.2 (by omega))
      | inc x k c p next =>
        rw [codeOk, Bool.and_eq_true] at ok
        rw [codeFuel] at fuel
        exact accepts.inc ok.1 (accepts.code n next ok.2 (by omega))
      | dec x k c p o next =>
        rw [codeOk, Bool.and_eq_true] at ok
        rw [codeFuel] at fuel
        exact accepts.dec ok.1 (accepts.code n next ok.2 (by omega))
      | del x next =>
        rw [codeOk, Bool.and_eq_true] at ok
        rw [codeFuel] at fuel
        exact accepts.del ok.1 (accepts.code n next ok.2 (by omega))

/-! ## The six checkers of bodies -/

/-- Two checks in a row accept when the first accepts and the second accepts after each result of the first. -/
theorem isOk_bind {ε α β : Type _} {x : Except ε α} {f : α → Except ε β} (first : x.isOk = true)
    (next : ∀ a, (f a).isOk = true) : (x >>= f).isOk = true := by
  cases x with
  | error => cases first
  | ok a => exact next a

/-- The check of the boxings, `ScalarBoxingReadiness`, accepts a body that passes. -/
theorem boxing : Accepts context binder result fun n code => (ScalarBoxingReadiness.checkCodeWithFuel n code).isOk := by
  have alts {n : Nat} (arms : List (Alt .impure))
      (each : ∀ arm ∈ arms, (ScalarBoxingReadiness.checkCodeWithFuel n arm.getCode).isOk = true) :
      ((private% CertiLean.EmitC.ScalarBoxingReadiness.checkAltsWithFuel)
        (fun code => ScalarBoxingReadiness.checkCodeWithFuel n code) arms).isOk = true := by
    induction arms with
    | nil => rfl
    | cons arm arms tail =>
      refine isOk_bind ?_ fun ⟨_⟩ => isOk_bind (tail fun arm member => each arm (.tail _ member)) fun ⟨_⟩ => rfl
      have here := each arm (.head _)
      cases arm with
      | ctorAlt _ code | default code => exact isOk_bind here fun ⟨_⟩ => rfl
      | alt _ _ _ impossible => cases impossible
  constructor
  case letDecl =>
    intro n d next _ value below
    refine isOk_bind ?_ fun ⟨_⟩ => isOk_bind below fun ⟨_⟩ => rfl
    unfold ScalarBoxingReadiness.checkLet
    unfold valueOk at value
    split
    · next shape =>
      rw [shape] at value
      split
      · next no => rw [show isObjectType d.type = true from value] at no; cases no
      · rfl
    all_goals rfl
  case joinPoint => intro n d next _ body below; exact isOk_bind body fun ⟨_⟩ => isOk_bind below fun ⟨_⟩ => rfl
  case jump => intros; rfl
  case cases => intro n c each; exact isOk_bind (alts _ each) fun ⟨_⟩ => rfl
  case returned => intros; rfl
  case unreachable => intros; rfl
  case oset => intro n _ _ _ next _ _ below; exact isOk_bind below fun ⟨_⟩ => rfl
  all_goals intros; next below => exact isOk_bind below fun ⟨_⟩ => rfl

/-- The check of the objects accepts a local that `objectLocal` accepts. -/
theorem objectLocal_ok {x : FVarId} (object : objectLocal context x = true) :
    (ObjectRepresentationReadiness.checkObjectLocal context x).isOk = true := by
  unfold objectLocal at object
  unfold ObjectRepresentationReadiness.checkObjectLocal
  split
  · next none => rw [none] at object; cases object
  · next type some =>
    rw [some] at object
    split
    · next no => rw [show isObjectType type = true from object] at no; cases no
    · rfl

/-- The check of the objects accepts arguments that `objects` accepts. -/
theorem objects_ok : ∀ {args : List (Arg .impure)}, objects context args = true →
    (ObjectRepresentationReadiness.checkClosureArguments context args).isOk = true
  | [], _ => rfl
  | .erased :: args, ok => isOk_bind (objects_ok (args := args) ok) fun _ => rfl
  | .fvar x :: args, ok => by
      rw [objects, Bool.and_eq_true] at ok
      have object := ok.1
      unfold objectLocal at object
      unfold ObjectRepresentationReadiness.checkClosureArguments
      split
      · next none => rw [none] at object; cases object
      · next type some =>
        rw [some] at object
        split
        · next no => rw [show isObjectType type = true from object] at no; cases no
        · exact isOk_bind (objects_ok ok.2) fun _ => rfl

/-- The check of the objects accepts a `let` whose value `valueOk` accepts. -/
theorem objectValue_ok {d : LetDecl .impure} (value : valueOk context d = true) :
    (ObjectRepresentationReadiness.checkLet context d).isOk = true := by
  unfold valueOk at value
  unfold ObjectRepresentationReadiness.checkLet
  split
  · next shape =>
    rw [shape] at value
    simp only [Bool.and_eq_true] at value
    refine isOk_bind ?_ fun _ => rfl
    unfold ObjectRepresentationReadiness.checkClosureCall
    split
    · next no => rw [value.1] at no; cases no
    · have object := value.2.1
      unfold objectLocal at object
      split
      · next none => rw [none] at object; cases object
      · next type some =>
        rw [some] at object
        split
        · next no => rw [show isObjectType type = true from object] at no; cases no
        · exact isOk_bind (objects_ok value.2.2) fun _ => rfl
  · next shape =>
    rw [shape] at value
    simp only [Bool.and_eq_true, Bool.or_eq_true] at value
    refine isOk_bind (objects_ok value.1) fun _ => ?_
    split
    · next reference =>
      split
      · next no =>
        rcases value.2 with zero | object
        · exact absurd (by simpa using zero) reference
        · rw [object] at no; cases no
      · rfl
    · rfl
  · rfl
  · next shape =>
    rw [shape] at value
    simp only [Bool.and_eq_true] at value
    split
    · next no => rw [value.1] at no; cases no
    · exact isOk_bind (objectLocal_ok value.2.1) fun ⟨_⟩ => isOk_bind (objects_ok value.2.2) fun _ => rfl
  · next shape => rw [shape] at value; exact isOk_bind (objectLocal_ok value) fun ⟨_⟩ => rfl
  · next shape => rw [shape] at value; exact isOk_bind (objectLocal_ok value) fun ⟨_⟩ => rfl
  · next shape => rw [shape] at value; exact isOk_bind (objectLocal_ok value) fun ⟨_⟩ => rfl
  · rfl
  · next shape => rw [shape] at value; exact isOk_bind (objects_ok value) fun _ => rfl
  · rfl
  · rfl
  · next shape => rw [shape] at value; exact isOk_bind (objectLocal_ok value) fun ⟨_⟩ => rfl
  · rfl
  · rfl

/-- The check of the objects, `ObjectRepresentationReadiness`, accepts a body that passes. -/
theorem objectForms : Accepts context binder result fun n code =>
    (ObjectRepresentationReadiness.checkCodeWithFuel n context code).isOk := by
  have alts {n : Nat} (arms : List (Alt .impure))
      (each : ∀ arm ∈ arms, (ObjectRepresentationReadiness.checkCodeWithFuel n context arm.getCode).isOk = true) :
      ((private% CertiLean.EmitC.ObjectRepresentationReadiness.checkAltsWithFuel) context
        (fun code => ObjectRepresentationReadiness.checkCodeWithFuel n context code) arms).isOk = true := by
    induction arms with
    | nil => rfl
    | cons arm arms tail =>
      refine isOk_bind ?_ fun ⟨_⟩ => isOk_bind (tail fun arm member => each arm (.tail _ member)) fun ⟨_⟩ => rfl
      have here := each arm (.head _)
      cases arm with
      | ctorAlt _ code | default code => exact isOk_bind here fun ⟨_⟩ => rfl
      | alt _ _ _ impossible => cases impossible
  constructor
  case letDecl =>
    intro n d next _ value below
    exact isOk_bind (objectValue_ok value) fun ⟨_⟩ => isOk_bind below fun ⟨_⟩ => rfl
  case joinPoint => intro n d next _ body below; exact isOk_bind body fun ⟨_⟩ => isOk_bind below fun ⟨_⟩ => rfl
  case jump => intros; rfl
  case cases => intro n c each; exact isOk_bind (alts _ each) fun ⟨_⟩ => rfl
  case returned => intros; rfl
  case unreachable => intros; rfl
  case oset =>
    intro n x _ value next object stored below
    refine isOk_bind (objectLocal_ok object) fun ⟨_⟩ => isOk_bind ?_ fun ⟨_⟩ => isOk_bind below fun ⟨_⟩ => rfl
    cases value with
    | erased => rfl
    | fvar y =>
      rw [objects, Bool.and_eq_true] at stored
      exact isOk_bind (objectLocal_ok stored.1) fun ⟨_⟩ => rfl
    | type _ impossible => cases impossible
  all_goals
    intros
    next object below => exact isOk_bind (objectLocal_ok object) fun ⟨_⟩ => isOk_bind below fun ⟨_⟩ => rfl

/-- The check of the returned locals, `ReturnTypeReadiness`, accepts a body that passes. -/
theorem returns : Accepts context binder result fun n code =>
    (ReturnTypeReadiness.checkCodeWithFuel n context result code).isOk := by
  have alts {n : Nat} (arms : List (Alt .impure))
      (each : ∀ arm ∈ arms, (ReturnTypeReadiness.checkCodeWithFuel n context result arm.getCode).isOk = true) :
      ((private% CertiLean.EmitC.ReturnTypeReadiness.checkAltsWithFuel) context result
        (fun code => ReturnTypeReadiness.checkCodeWithFuel n context result code) arms).isOk = true := by
    induction arms with
    | nil => rfl
    | cons arm arms tail =>
      refine isOk_bind ?_ fun ⟨_⟩ => isOk_bind (tail fun arm member => each arm (.tail _ member)) fun ⟨_⟩ => rfl
      have here := each arm (.head _)
      cases arm with
      | ctorAlt _ code | default code => exact isOk_bind here fun ⟨_⟩ => rfl
      | alt _ _ _ impossible => cases impossible
  constructor
  case letDecl => intro n d next _ _ below; exact isOk_bind below fun ⟨_⟩ => rfl
  case joinPoint => intro n d next _ body below; exact isOk_bind body fun ⟨_⟩ => isOk_bind below fun ⟨_⟩ => rfl
  case jump => intros; rfl
  case cases => intro n c each; exact isOk_bind (alts _ each) fun ⟨_⟩ => rfl
  case returned =>
    intro n x ok
    refine isOk_bind ?_ fun ⟨_⟩ => rfl
    unfold returnOk at ok
    unfold ReturnTypeReadiness.checkReturn
    split
    · next none => rw [none] at ok; cases ok
    · next type some =>
      rw [some] at ok
      obtain ⟨surface, first, second⟩ := same_types ok
      split
      · next no => rw [first] at no; cases no
      · next one =>
        split
        · next no => rw [second] at no; cases no
        · next other =>
          cases first.symm.trans one
          cases second.symm.trans other
          rw [dite_eq_left rfl]; rfl
  case unreachable => intros; rfl
  case oset => intro n _ _ _ next _ _ below; exact isOk_bind below fun ⟨_⟩ => rfl
  all_goals intros; next below => exact isOk_bind below fun ⟨_⟩ => rfl

/-- Arguments that `jumpTypes` accepts have the types that a jump needs. -/
theorem jumpTypes_ready : ∀ {params : List (Param .impure)} {args : List (Arg .impure)},
    jumpTypes context params args = true → Readiness.JumpArgumentTypesReady context params args
  | [], [], _ => .nil
  | p :: ps, .erased :: as, ok => by
      rw [jumpTypes, Bool.and_eq_true] at ok
      exact .erased (ofImpureType_of_isObjectType _ ok.1) (jumpTypes_ready ok.2)
  | p :: ps, .fvar x :: as, ok => by
      rw [jumpTypes, Bool.and_eq_true] at ok
      have here := ok.1
      split at here
      · next t some =>
        obtain ⟨surface, first, second⟩ := same_types here
        exact .fvar t surface some first second (jumpTypes_ready ok.2)
      · cases here
  | [], _ :: _, ok | _ :: _, [], ok => by cases (show false = true from ok)

/-- The check of the jumps, `Readiness`, accepts a body that passes. -/
theorem jumps : Accepts context binder result fun n code => (Readiness.checkCodeWithFuel n context code).isOk := by
  have alts {n : Nat} (arms : List (Alt .impure))
      (each : ∀ arm ∈ arms, (Readiness.checkCodeWithFuel n context arm.getCode).isOk = true) :
      ((private% CertiLean.EmitC.Readiness.checkAltsWithFuel) n context
        (fun code => Readiness.checkCodeWithFuel n context code) arms).isOk = true := by
    induction arms with
    | nil => rfl
    | cons arm arms tail =>
      refine isOk_bind ?_ fun ⟨_⟩ => isOk_bind (tail fun arm member => each arm (.tail _ member)) fun ⟨_⟩ => rfl
      have here := each arm (.head _)
      cases arm with
      | ctorAlt _ code | default code => exact isOk_bind here fun ⟨_⟩ => rfl
      | alt _ _ _ impossible => cases impossible
  constructor
  case letDecl => intro n d next _ _ below; exact isOk_bind below fun ⟨_⟩ => rfl
  case joinPoint => intro n d next _ body below; exact isOk_bind body fun ⟨_⟩ => isOk_bind below fun ⟨_⟩ => rfl
  case jump =>
    intro n x args ok
    unfold jumpOk at ok
    unfold Readiness.checkCodeWithFuel
    dsimp only
    split
    · next none => rw [none] at ok; cases ok
    · next join some =>
      rw [some] at ok
      simp only [Bool.and_eq_true] at ok
      rw [dite_eq_left (jumpTypes_ready ok.1)]; rfl
  case cases => intro n c each; exact isOk_bind (alts _ each) fun ⟨_⟩ => rfl
  case returned => intros; rfl
  case unreachable => intros; rfl
  case oset => intro n _ _ _ next _ _ below; exact isOk_bind below fun ⟨_⟩ => rfl
  all_goals intros; next below => exact isOk_bind below fun ⟨_⟩ => rfl

/-- The check of the join points accepts two lists of parameters that `sameParams` accepts. -/
theorem sameParams_ok : ∀ {left right : List (Param .impure)}, sameParams left right = true →
    (JoinResolutionReadiness.checkParameters left right).isOk = true
  | [], [], _ => rfl
  | p :: ps, q :: qs, ok => by
      rw [sameParams, Bool.and_eq_true, Bool.and_eq_true] at ok
      obtain ⟨type, first, second⟩ := same_types ok.2.1
      have left : parameterExpression p = .ok (.local (binderName p.binderName) type) := by
        unfold parameterExpression; rw [first]; rfl
      have right : parameterExpression q = .ok (.local (binderName p.binderName) type) := by
        unfold parameterExpression; rw [second, ← Utf8.Name.bytesEq_iff.mp ok.1]; rfl
      have tail := sameParams_ok ok.2.2
      unfold JoinResolutionReadiness.checkParameters
      split
      · next one other =>
        cases left.symm.trans one
        cases right.symm.trans other
        rw [dite_eq_left rfl, dite_eq_left rfl]
        split
        · next error => rw [error] at tail; cases tail
        · rfl
      · next no => exact (no _ _ _ _ left right).elim
  | [], _ :: _, ok | _ :: _, [], ok => by cases (show false = true from ok)

/-- The check of the join points accepts a join point that `joinOk` accepts. -/
theorem join_ok {d : FunDecl .impure} (ok : joinOk context binder d = true) :
    (JoinResolutionReadiness.checkJoin context d).isOk = true := by
  unfold joinOk at ok
  unfold JoinResolutionReadiness.checkJoin
  split
  · next none => rw [none] at ok; cases ok
  · next found =>
    rw [found] at ok
    simp only [Bool.and_eq_true] at ok
    rw [dite_eq_left (congrArg binderName (Utf8.Name.bytesEq_iff.mp ok.1))]
    have parameters := sameParams_ok ok.2.1
    split
    · next error => rw [error] at parameters; cases parameters
    · rfl

/-- The check of the join points, `JoinResolutionReadiness`, accepts a body that passes. -/
theorem joins : Accepts context binder result fun n code =>
    (JoinResolutionReadiness.checkCodeWithFuel n context code).isOk := by
  have alts {n : Nat} (arms : List (Alt .impure))
      (each : ∀ arm ∈ arms, (JoinResolutionReadiness.checkCodeWithFuel n context arm.getCode).isOk = true) :
      ((private% CertiLean.EmitC.JoinResolutionReadiness.checkAltsWithFuel) n context
        (fun code => JoinResolutionReadiness.checkCodeWithFuel n context code) arms).isOk = true := by
    induction arms with
    | nil => rfl
    | cons arm arms tail =>
      refine isOk_bind ?_ fun _ => isOk_bind (tail fun arm member => each arm (.tail _ member)) fun _ => rfl
      have here := each arm (.head _)
      cases arm with
      | ctorAlt _ code | default code => exact isOk_bind here fun _ => rfl
      | alt _ _ _ impossible => cases impossible
  constructor
  case letDecl => intro n d next _ _ below; exact isOk_bind below fun _ => rfl
  case joinPoint =>
    intro n d next join body below
    exact isOk_bind (join_ok join) fun _ => isOk_bind body fun _ => isOk_bind below fun _ => rfl
  case jump => intros; rfl
  case cases => intro n c each; exact isOk_bind (alts _ each) fun _ => rfl
  case returned => intros; rfl
  case unreachable => intros; rfl
  case oset => intro n _ _ _ next _ _ below; exact isOk_bind below fun _ => rfl
  all_goals intros; next below => exact isOk_bind below fun _ => rfl

/-! ### Names -/

/-- What the C name of a local is. -/
abbrev Named (context : Direct.Context) (binder : FVarId → Option Name) : Prop :=
  ∀ x, context.localName x = (binder x).map binderName

/-- A local that is `bound` to `name` and `type` resolves to the C name of `name` and the C type of `type`. -/
theorem bound_local (names : Named context binder) {x : FVarId} {name : Name} {type : Expr}
    (ok : bound context binder x name type = true) :
    ∃ surface, ofImpureType type = .ok surface ∧ context.local x = .ok (.local (binderName name) surface) := by
  unfold bound at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨first, second⟩ := ok
  split at first
  · next raw here =>
    split at second
    · next t found =>
      obtain ⟨surface, left, right⟩ := same_types second
      refine ⟨surface, right, ?_⟩
      unfold Direct.Context.local
      rw [names, here, found, ← Utf8.Name.bytesEq_iff.mp first]
      simp only [Option.map_some, left]
      rfl
    · cases second
  · cases first

/-- The check of the names accepts the local of a `let` that is `bound`. -/
theorem letResolver_ok (names : Named context binder) {d : LetDecl .impure}
    (ok : bound context binder d.fvarId d.binderName d.type = true) :
    (NameReadiness.checkLetResolver context d).isOk = true := by
  obtain ⟨surface, type, here⟩ := bound_local names ok
  unfold NameReadiness.checkLetResolver
  split
  · next no => cases type.symm.trans no
  · next first =>
    cases type.symm.trans first
    split
    · next second =>
      cases here.symm.trans second
      rw [dite_eq_left rfl, dite_eq_left rfl]; rfl
    · next no => exact (no _ _ here).elim

/-- The check of the names accepts a parameter that is `bound`. -/
theorem parameterResolver_ok (names : Named context binder) {p : Param .impure}
    (ok : bound context binder p.fvarId p.binderName p.type = true) :
    (NameReadiness.checkParameterResolver context p).isOk = true := by
  obtain ⟨surface, type, here⟩ := bound_local names ok
  have emitted : parameterExpression p = .ok (.local (binderName p.binderName) surface) := by
    unfold parameterExpression; rw [type]; rfl
  unfold NameReadiness.checkParameterResolver
  split
  · next first =>
    cases emitted.symm.trans first
    rw [dite_eq_left rfl]
    split
    · next second =>
      cases here.symm.trans second
      rw [dite_eq_left rfl, dite_eq_left rfl]; rfl
    · next no => exact (no _ _ here).elim
  · next no => exact (no _ _ emitted).elim

/-- The check of the names accepts the parameters of a join point that `paramsOk` accepts. -/
theorem parametersResolver_ok (names : Named context binder) : ∀ {ps : List (Param .impure)},
    paramsOk context binder ps = true →
      (NameReadiness.checkJoinParametersResolver
        (none : Option (NameReadiness.Binders context)) ps).isOk = true
  | [], _ => rfl
  | p :: ps, ok => by
      rw [paramsOk, Bool.and_eq_true] at ok
      exact isOk_bind (parameterResolver_ok names ok.1) fun ⟨_⟩ =>
        isOk_bind (parametersResolver_ok names ok.2) fun ⟨_⟩ => rfl

/-- No argument has the C name of the parameter `p` when the arguments are `apart` from numbers that contain the one of
`p`. -/
theorem apart_separated {numbers : List Nat} {p : Param .impure}
    (member : Utf8.nameNumber (binderName p.binderName) ∈ numbers) :
    ∀ {args : List (Arg .impure)}, apart context numbers args = true →
      Every (NameReadiness.ParameterSeparatedFromArgument context p) args
  | [], _ => trivial
  | .erased :: args, ok => ⟨trivial, apart_separated member (args := args) ok⟩
  | .fvar x :: args, ok => by
      rw [apart, Bool.and_eq_true] at ok
      refine ⟨?_, apart_separated member ok.2⟩
      have here := ok.1
      show match context.localName x with
        | none => True
        | some name => binderName p.binderName ≠ name
      split
      · trivial
      · next name found =>
        rw [found] at here
        intro equal
        subst equal
        have absent : numbers.contains (Utf8.nameNumber (binderName p.binderName)) = false := by simpa using here
        rw [List.contains_iff_mem.mpr member] at absent
        cases absent

/-- No argument has the C name of a parameter when the arguments are `apart` from the numbers of all parameters. -/
theorem separated {args : List (Arg .impure)} {numbers : List Nat} (ok : apart context numbers args = true) :
    ∀ params : List (Param .impure), (∀ p ∈ params, Utf8.nameNumber (binderName p.binderName) ∈ numbers) →
      NameReadiness.JumpCNamesStable context params args
  | [], _ => trivial
  | p :: ps, each => ⟨apart_separated (each p (.head _)) ok, separated ok ps fun q member => each q (.tail _ member)⟩

/-- Arguments that `jumpTypes` accepts are as many as the parameters. -/
theorem jumpTypes_length : ∀ {params : List (Param .impure)} {args : List (Arg .impure)},
    jumpTypes context params args = true → args.length = params.length
  | [], [], _ => rfl
  | _ :: ps, .erased :: as, ok | _ :: ps, .fvar _ :: as, ok => by
      rw [jumpTypes, Bool.and_eq_true] at ok
      rw [List.length_cons, List.length_cons, jumpTypes_length ok.2]
  | [], _ :: _, ok | _ :: _, [], ok => by cases (show false = true from ok)

/-- The check of the names, `NameReadiness`, accepts a body that passes when `binder` gives the C names of the locals.
-/
theorem nameForms (names : Named context binder) : Accepts context binder result fun n code =>
    (NameReadiness.checkCodeWithFuel n context code).isOk := by
  have alts {n : Nat} (arms : List (Alt .impure))
      (each : ∀ arm ∈ arms, (NameReadiness.checkCodeWithFuel n context arm.getCode).isOk = true) :
      ((private% CertiLean.EmitC.NameReadiness.checkAltsWithFuel) n context
        (fun code => NameReadiness.checkCodeWithFuel n context code) arms).isOk = true := by
    induction arms with
    | nil => rfl
    | cons arm arms tail =>
      refine isOk_bind ?_ fun ⟨_⟩ => isOk_bind (tail fun arm member => each arm (.tail _ member)) fun ⟨_⟩ => rfl
      have here := each arm (.head _)
      cases arm with
      | ctorAlt _ code | default code => exact isOk_bind here fun ⟨_⟩ => rfl
      | alt _ _ _ impossible => cases impossible
  constructor
  case letDecl =>
    intro n d next local? _ below
    exact isOk_bind (letResolver_ok names local?) fun ⟨_⟩ => isOk_bind below fun ⟨_⟩ => rfl
  case joinPoint =>
    intro n d next join body below
    refine isOk_bind (parametersResolver_ok names ?_) fun ⟨_⟩ =>
      isOk_bind body fun ⟨_⟩ => isOk_bind below fun ⟨_⟩ => rfl
    unfold joinOk at join
    split at join
    · cases join
    · simp only [Bool.and_eq_true] at join; exact join.2.2
  case jump =>
    intro n x args ok
    unfold jumpOk at ok
    unfold NameReadiness.checkCodeWithFuel
    unfold_private CertiLean.EmitC.NameReadiness.checkUsing
    dsimp only
    split
    · next none => rw [none] at ok; cases ok
    · next join found =>
      rw [found] at ok
      simp only [Bool.and_eq_true] at ok
      have arity : args.size = join.params.size := by
        rw [← Array.length_toList, ← Array.length_toList]; exact jumpTypes_length ok.1
      have stable := separated ok.2 join.params.toList fun p member =>
        List.mem_map_of_mem (f := fun p : Param .impure => Utf8.nameNumber (binderName p.binderName)) member
      rw [dite_eq_left arity]
      split
      · next no => unfold NameReadiness.certifyJumpCNamesStable at no; rw [dite_eq_left stable] at no; cases no
      · rfl
  case cases => intro n c each; exact isOk_bind (alts _ each) fun ⟨_⟩ => rfl
  case returned => intros; rfl
  case unreachable => intros; rfl
  case oset => intro n _ _ _ next _ _ below; exact isOk_bind below fun ⟨_⟩ => rfl
  all_goals intros; next below => exact isOk_bind below fun ⟨_⟩ => rfl

/-! ## Labels -/

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

open GeneratedLabelReadiness in
/-- No two labels of a body are equal when `GeneratedLabelReadiness.distinct` accepts it. -/
theorem labels_unique {code : Code .impure} (ok : distinct context code = true) :
    Code.GeneratedLabelsUnique context code := by
  rw [distinct_eq, distinctCompiled, decide_eq_true_iff] at ok
  exact ok

end ByteComparisons

/-! ## Declarations and the section -/

/-- The parameters of a boxed entry are objects. -/
def boxedOk (context : Direct.Context) (d : Decl .impure) : Bool :=
  !(Nat.blt context.closureMaxArgs d.params.size) ||
    match requireFunction context d.name with
    | .error _ => true
    | .ok info => !info.boxedName || d.params.toList.all fun p => isObjectType p.type

/-- All tests of one declaration. -/
noncomputable def declOk (base : Direct.Context) (binder : FVarId → Option Name) (d : Decl .impure) : Bool :=
  let context := FunctionContext.forDeclaration base d
  paramsOk context binder d.params.toList && (boxedOk base d &&
    match d.value with
    | .extern _ => true
    | .code code => codeOk context binder d.type code && GeneratedLabelReadiness.distinct context code)

/-- `Readiness.checkEvery` accepts a list when the check accepts each member. -/
theorem every_ok {α ε : Type} {predicate : α → Prop} {checkOne : (value : α) → Except ε (PLift (predicate value))} :
    ∀ {values : List α}, (∀ value ∈ values, (checkOne value).isOk = true) →
      (Readiness.checkEvery checkOne values).isOk = true
  | [], _ => rfl
  | _ :: _, each => isOk_bind (each _ (.head _)) fun ⟨_⟩ =>
      isOk_bind (every_ok fun value member => each value (.tail _ member)) fun ⟨_⟩ => rfl

/-- The check of the names accepts the parameters of a boxed entry when all have object types. -/
theorem boxedRepresentations_ok : ∀ {ps : List (Param .impure)}, (∀ p ∈ ps, isObjectType p.type = true) →
    (NameReadiness.checkBoxedParameterRepresentations ps).isOk = true
  | [], _ => rfl
  | p :: ps, each => by
      have type := ofImpureType_of_isObjectType _ (each p (.head _))
      unfold NameReadiness.checkBoxedParameterRepresentations
      split
      · next no => cases type.symm.trans no
      · next first =>
        cases type.symm.trans first
        rw [dite_eq_left rfl]
        exact isOk_bind (boxedRepresentations_ok fun q member => each q (.tail _ member)) fun ⟨_⟩ => rfl

/-- The check of the names accepts the parameters of a declaration that `boxedOk` accepts. -/
theorem boxed_ok {d : Decl .impure} (ok : boxedOk context d = true) :
    (NameReadiness.checkBoxedEntryParameters context d).isOk = true := by
  unfold boxedOk at ok
  unfold NameReadiness.checkBoxedEntryParameters
  split
  · rfl
  · next info found =>
    split
    · next both =>
      have objects : ∀ p ∈ d.params.toList, isObjectType p.type = true := by
        rw [found] at ok
        simp only [both.2, show Nat.blt context.closureMaxArgs d.params.size = true from Nat.ble_eq.mpr both.1,
          Bool.not_true, Bool.false_or] at ok
        exact List.all_eq_true.mp ok
      have parameters := boxedRepresentations_ok objects
      split
      · next error => rw [error] at parameters; cases parameters
      · rfl
    · rfl

/-- The check of the labels accepts a declaration when `GeneratedLabelReadiness.distinct` accepts its body, if it has
one. -/
theorem declaration_labels {d : Decl .impure}
    (ok : ∀ code, d.value = .code code →
      GeneratedLabelReadiness.distinct (FunctionContext.forDeclaration context d) code = true) :
    (GeneratedLabelCertificate.checkDeclaration context d).isOk = true := by
  obtain ⟨signature, value, recursive, inline⟩ := d
  cases value with
  | extern _ => rfl
  | code code =>
    have unique := labels_unique
      (context := FunctionContext.forDeclaration context ⟨signature, .code code, recursive, inline⟩) (ok code rfl)
    unfold GeneratedLabelCertificate.checkDeclaration
    dsimp only
    split
    · rfl
    · next no => exact (no unique).elim

/-- The tests of a declaration with a body hold at the body. -/
theorem declOk_code {d : Decl .impure} {code : Code .impure} (ok : declOk context binder d = true)
    (shape : d.value = .code code) :
    codeOk (FunctionContext.forDeclaration context d) binder d.type code = true ∧
      GeneratedLabelReadiness.distinct (FunctionContext.forDeclaration context d) code = true := by
  unfold declOk at ok
  rw [shape] at ok
  simp only [Bool.and_eq_true] at ok
  exact ok.2.2

/-- The check of the boxings accepts a declaration that `declOk` accepts. -/
theorem boxing_decl {d : Decl .impure} (ok : declOk context binder d = true) :
    (ScalarBoxingReadiness.checkDecl d).isOk = true := by
  unfold ScalarBoxingReadiness.checkDecl
  split
  · rfl
  · next code shape =>
    exact isOk_bind (boxing.code _ code (declOk_code ok shape).1 (Nat.lt_succ_self _)) fun ⟨_⟩ => rfl

/-- The check of the objects accepts a declaration that `declOk` accepts. -/
theorem objects_decl {d : Decl .impure} (ok : declOk context binder d = true) :
    (ObjectRepresentationReadiness.checkDecl context d).isOk = true := by
  unfold ObjectRepresentationReadiness.checkDecl
  split
  · rfl
  · next code shape =>
    exact isOk_bind (objectForms.code _ code (declOk_code ok shape).1 (Nat.lt_succ_self _)) fun ⟨_⟩ => rfl

/-- The check of the returned locals accepts a declaration that `declOk` accepts. -/
theorem returns_decl {d : Decl .impure} (ok : declOk context binder d = true) :
    (ReturnTypeReadiness.checkDecl context d).isOk = true := by
  unfold ReturnTypeReadiness.checkDecl
  split
  · rfl
  · next code shape =>
    exact isOk_bind (returns.code _ code (declOk_code ok shape).1 (Nat.lt_succ_self _)) fun ⟨_⟩ => rfl

/-- The check of the jumps accepts a declaration that `declOk` accepts. -/
theorem jumps_decl {d : Decl .impure} (ok : declOk context binder d = true) :
    (Readiness.checkDecl context d).isOk = true := by
  unfold Readiness.checkDecl
  split
  · rfl
  · next code shape =>
    exact isOk_bind (jumps.code _ code (declOk_code ok shape).1 (Nat.lt_succ_self _)) fun ⟨_⟩ => rfl

/-- The check of the join points accepts a declaration that `declOk` accepts. -/
theorem joins_decl {d : Decl .impure} (ok : declOk context binder d = true) :
    (JoinResolutionReadiness.checkDecl context d).isOk = true := by
  unfold JoinResolutionReadiness.checkDecl
  split
  · rfl
  · next code shape =>
    have body := joins.code _ code (declOk_code ok shape).1 (Nat.lt_succ_self _)
    unfold JoinResolutionReadiness.checkCode
    split
    · next error => rw [error] at body; cases body
    · rfl

/-- The check of the join points accepts a list of declarations when it accepts each of them. -/
theorem joins_declarations : ∀ {ds : List (Decl .impure)},
    (∀ d ∈ ds, (JoinResolutionReadiness.checkDecl context d).isOk = true) →
      (JoinResolutionReadiness.checkDeclarations context ds).isOk = true
  | [], _ => rfl
  | d :: _, each => isOk_bind (each d (.head _)) fun _ =>
      isOk_bind (joins_declarations fun other member => each other (.tail _ member)) fun _ => rfl

/-- The check of the names accepts a declaration that `declOk` accepts when `binder` gives the C names of the locals. -/
theorem names_decl (names : Named context binder) {d : Decl .impure} (ok : declOk context binder d = true) :
    (NameReadiness.checkDecl context d).isOk = true := by
  have tests := ok
  unfold declOk at tests
  simp only [Bool.and_eq_true] at tests
  unfold NameReadiness.checkDecl
  unfold_private CertiLean.EmitC.NameReadiness.checkDeclWith
  refine isOk_bind (parametersResolver_ok (context := FunctionContext.forDeclaration context d) (binder := binder)
    names tests.1) fun ⟨_⟩ => isOk_bind (boxed_ok tests.2.1) fun ⟨_⟩ => ?_
  split
  split
  · rfl
  · next code shape =>
    exact isOk_bind ((nameForms (context := FunctionContext.forDeclaration context d) (binder := binder)
      (result := d.type) names).code _ code (declOk_code ok shape).1 (Nat.lt_succ_self _)) fun ⟨_⟩ => rfl

/-- All tests of the readiness of a function section, in one pass over each body. -/
noncomputable def sectionOk (resolved : Resolve.FunctionSection) (runtime : Resolve.RuntimeBoundary) : Bool :=
  let locals := resolved.internalized.locals.index
  resolved.internalized.declarations.toList.all
    (declOk (resolved.context runtime) fun x => Resolve.localBinderName? (locals.table x) x)

/-- The seven checks of `check` accept a section that `sectionOk` accepts. -/
theorem check_isSome {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    (ok : sectionOk resolved runtime = true) : (check resolved runtime).isSome = true := by
  have each := List.all_eq_true.mp ok
  have labelsOk : (GeneratedLabelCertificate.checkFunctionSection resolved runtime).isOk = true :=
    every_ok fun d member => declaration_labels fun _ shape => (declOk_code (each d member) shape).2
  have namesOk : (NameReadiness.checkFunctionSection resolved runtime).isOk = true := by
    rw [NameReadiness.checkFunctionSection_eq]
    exact every_ok fun d member => names_decl (fun _ => rfl) (each d member)
  have joinsOk : (JoinResolutionReadiness.checkFunctionSection resolved runtime).isOk = true :=
    joins_declarations fun d member => joins_decl (each d member)
  have jumpsOk : (Readiness.checkSection Readiness.checkDecl resolved runtime).isOk = true :=
    every_ok fun d member => jumps_decl (each d member)
  have objectsOk : (Readiness.checkSection ObjectRepresentationReadiness.checkDecl resolved runtime).isOk = true :=
    every_ok fun d member => objects_decl (each d member)
  have boxingOk : (Readiness.checkSection (fun _ => ScalarBoxingReadiness.checkDecl) resolved runtime).isOk = true :=
    every_ok fun d member => boxing_decl (each d member)
  have returnsOk : (Readiness.checkSection ReturnTypeReadiness.checkDecl resolved runtime).isOk = true :=
    every_ok fun d member => returns_decl (each d member)
  unfold check
  split
  · next error => rw [error] at labelsOk; cases labelsOk
  split
  · next error => rw [error] at namesOk; cases namesOk
  split
  · next error => rw [error] at joinsOk; cases joinsOk
  split
  · next error => rw [error] at jumpsOk; cases jumpsOk
  split
  · next error => rw [error] at objectsOk; cases objectsOk
  split
  · next error => rw [error] at boxingOk; cases boxingOk
  split
  · next error => rw [error] at returnsOk; cases returnsOk
  rfl

end OnePass

/-- `check`, with all tests in one pass over the bodies when they hold. An evaluation asks whether there is a
certificate and never for the certificate, so the kernel does not evaluate `check` in the first case. -/
noncomputable def checkOnce (resolved : Resolve.FunctionSection) (runtime : Resolve.RuntimeBoundary) :
    Option (Certificate resolved runtime) :=
  match ok : OnePass.sectionOk resolved runtime with
  | true => some ((check resolved runtime).get (OnePass.check_isSome ok))
  | false => check resolved runtime

/-- `checkOnce` is `check`: it gives the same certificate, or none. -/
theorem checkOnce_eq : checkOnce = check := by
  funext resolved runtime
  unfold checkOnce
  split
  · exact Option.some_get _
  · rfl

end CertiLean.EmitC.FunctionSectionReadiness
