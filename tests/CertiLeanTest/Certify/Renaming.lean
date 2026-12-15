/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Validation

/-!
# Auxiliary definitions numbered otherwise, and the constants a declaration names

Two elaborations of one module can number its auxiliary definitions (`d._aux_N`, `d.match_N`,
`d._sparseCasesOn_N`, `d._proof_N`) otherwise: Lean's build of `Init.Control.StateRef` names
the `mapConst` field of `StateRefT'.instMonad` `StateRefT'.instMonad._aux_3`, and the
elaboration with `Elab.async` off names its `seq` field so. The comparison of the constants of
a module with those of the environment where certify proves the certificates
(`originDisagreement`) runs here on environments built by hand, in each of which the kernel
checked the declarations:

* `numbered`: `pair := (pair._aux_1, pair._aux_2)`, with `pair._aux_1` the successor and
  `pair._aux_2` the double, both through `helper`, the identity.
* `renumbered`: the same declarations with the two auxiliary names exchanged, so
  `pair := (pair._aux_2, pair._aux_1)`.
* `swapped`: the meanings exchanged under the same names, `pair := (pair._aux_1, pair._aux_2)`
  with `pair._aux_1` the double.
* `otherHelper`: `renumbered` with `helper` the successor.
* `axiomatic`: the axiom `choice : Nat` and `chosen := choice`, compared with a second build of
  the same, as a module of Init that declares an axiom (`Classical.choice` in `Init.Prelude`).
* `quotient`: an environment without imports that has `Eq` and the constants of the quotient,
  compared with a second build of the same, as `Init.Prelude`, which declares them.
* `fieldOf field`: the inductive type `T : Type` with the one constructor `T.mk : field → T`, and
  `idT : T → T := fun x => x`; compared with `field` `Nat` and `Bool`, the two have the same
  inductive type, constructor names and type expressions, and differ in the constructor alone.
* `mutualOf field`: the mutual block of `A`, with `A.mk : A`, and `B`, with `B.mk : field → B`,
  where nothing of `A` mentions `B`.
* `structOf field value`: the structure `S : Prop` with `S.mk : True → field → S`, the theorem
  `S.proof : S`, `S.mk True.intro value`, and `first : True := S.proof.1`, a projection; `S` is
  in `first` only as the structure of the projection.
-/

namespace CertiLean.Tactic.RenamingTests

open Lean CertiLean.Tactic.Certify

/-- The name `RenamingTests.<suffix>` of a definition of the environments built here. -/
def named (suffix : String) : Name := .str `RenamingTests suffix

/-- `pair`, and its auxiliary definitions `pair._aux_1` and `pair._aux_2`. -/
def pair : Name := named "pair"
/-- `pair._aux_<n>`. -/
def aux (n : Nat) : Name := .str pair s!"_aux_{n}"

/-- `Nat → Nat`. -/
def natFn : Expr := .forallE `n (mkConst ``Nat) (mkConst ``Nat) .default

/-- `fun n => helper (f n)` for the function `f` of one argument. -/
def throughHelper (f : Expr) : Expr :=
  .lam `n (mkConst ``Nat) (mkApp (mkConst (named "helper")) (mkApp f (.bvar 0))) .default

/-- The successor, `fun n => helper (Nat.succ n)`. -/
def succ : Expr := throughHelper (mkConst ``Nat.succ)

/-- The double, `fun n => helper (Nat.add n n)`. -/
def double : Expr := throughHelper (.lam `m (mkConst ``Nat)
  (mkApp2 (mkConst ``Nat.add) (.bvar 0) (.bvar 0)) .default)

/-- `(first, second) : (Nat → Nat) × (Nat → Nat)`. -/
def pairOf (first second : Name) : Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natFn natFn (mkConst first) (mkConst second)

/-- The safe definition `name : type := value`, without universe parameters. -/
def definition (name : Name) (type value : Expr) : Declaration :=
  .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }

/-- The current environment with the declarations `decls`, each checked by the kernel. -/
def checked (decls : List Declaration) : CoreM Environment :=
  withoutModifyingEnv do
    for decl in decls do addDecl decl
    getEnv

/-- The current environment with `helper := helperValue` and then the definitions `defs`, each
checked by the kernel. -/
def withDefinitions (helperValue : Expr) (defs : List (Name × Expr × Expr)) :
    CoreM Environment :=
  checked <| ((named "helper", natFn, helperValue) :: defs).map fun (name, type, value) =>
    definition name type value

/-- The type `(Nat → Nat) × (Nat → Nat)` of `pair`. -/
def pairType : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) natFn natFn

/-- The identity on `Nat`. -/
def identity : Expr := .lam `n (mkConst ``Nat) (.bvar 0) .default

/-- `pair._aux_1` the successor, `pair._aux_2` the double. -/
def numbered : CoreM Environment :=
  withDefinitions identity [(aux 1, natFn, succ), (aux 2, natFn, double),
    (pair, pairType, pairOf (aux 1) (aux 2))]

/-- The declarations of `numbered`, with the auxiliary names exchanged. -/
def renumbered : CoreM Environment :=
  withDefinitions identity [(aux 1, natFn, double), (aux 2, natFn, succ),
    (pair, pairType, pairOf (aux 2) (aux 1))]

/-- The names of `numbered`, with the meanings of the auxiliary definitions exchanged. -/
def swapped : CoreM Environment :=
  withDefinitions identity [(aux 1, natFn, double), (aux 2, natFn, succ),
    (pair, pairType, pairOf (aux 1) (aux 2))]

/-- `renumbered` with `helper` the successor, not the identity. -/
def otherHelper : CoreM Environment :=
  withDefinitions (.lam `n (mkConst ``Nat) (mkApp (mkConst ``Nat.succ) (.bvar 0)) .default)
    [(aux 1, natFn, double), (aux 2, natFn, succ), (pair, pairType, pairOf (aux 2) (aux 1))]

/-- The current environment with the axiom `choice : Nat` and the definition `chosen := choice`,
each checked by the kernel. -/
def axiomatic : CoreM Environment :=
  checked [.axiomDecl
      { name := named "choice", levelParams := [], type := mkConst ``Nat, isUnsafe := false },
    definition (named "chosen") (mkConst ``Nat) (mkConst (named "choice"))]

/-- An environment without imports that has `Eq` and the constants of the quotient (`Quot`,
`Quot.mk`, `Quot.lift`, `Quot.ind`), each added by the kernel. -/
def quotient : CoreM Environment :=
  withoutModifyingEnv do
    setEnv (← mkEmptyEnvironment)
    let u := Level.param `u
    let eqType := Expr.forallE `α (.sort u)
      (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) (.sort .zero) .default) .default) .implicit
    let reflType := Expr.forallE `α (.sort u)
      (.forallE `a (.bvar 0) (mkApp3 (.const ``Eq [u]) (.bvar 1) (.bvar 0) (.bvar 0)) .default)
      .implicit
    addDecl <| .inductDecl [`u] 2
      [{ name := ``Eq, type := eqType, ctors := [{ name := ``Eq.refl, type := reflType }] }] false
    addDecl .quotDecl
    getEnv

/-- The first constant on which `module` and `generated` disagree, from `roots`, with why
(`originDisagreement`, with no certificates), or `agree`. -/
def disagreement (module generated : CoreM Environment) (roots : List Name) : CoreM String := do
  return match originDisagreement (← module) (← generated) (fun _ => false) roots {} with
    | .ok _ => "agree"
    | .error (name, why) => s!"{name}: {why}"

-- `pair` is the same declaration in both, its auxiliary definitions numbered otherwise.
/-- info: "agree" -/
#guard_msgs in
#eval disagreement numbered renumbered [pair]

-- `pair._aux_1` itself is not: a certificate of it would be about the double.
/-- info: "RenamingTests.pair._aux_1: RenamingTests.pair._aux_1 differs from its copy in the certifying environment" -/
#guard_msgs in
#eval disagreement numbered renumbered [aux 1]

-- Nor is it when it is checked with `pair`.
/-- info: "RenamingTests.pair._aux_1: RenamingTests.pair._aux_1 differs from its copy in the certifying environment" -/
#guard_msgs in
#eval disagreement numbered renumbered [pair, aux 1]

-- The same names at the same places, with other meanings.
/-- info: "RenamingTests.pair._aux_1: RenamingTests.pair._aux_1 differs from its copy in the certifying environment" -/
#guard_msgs in
#eval disagreement numbered swapped [pair]

-- The auxiliary definitions agree up to the renaming, but through another `helper`, which both
-- have at the same place and which is checked by its name.
/-- info: "RenamingTests.helper: RenamingTests.helper differs from its copy in the certifying environment" -/
#guard_msgs in
#eval disagreement numbered otherHelper [pair]

/-- info: "agree" -/
#guard_msgs in
#eval disagreement numbered numbered [pair]

-- An axiom is the same declaration as an axiom of the same statement.
/-- info: "agree" -/
#guard_msgs in
#eval disagreement axiomatic axiomatic [named "chosen"]

-- A constant of the quotient is the same declaration as one of the same kind and type.
/-- info: "agree" -/
#guard_msgs in
#eval disagreement quotient quotient [``Quot.lift]

/-! ## The constants a declaration names -/

/-- The mutual block of the inductive types `types`, without universe or other parameters, each of
type `sort`, with its constructors and their types. -/
def block (sort : Expr) (types : List (Name × List (Name × Expr))) : Declaration :=
  .inductDecl [] 0 (types.map fun (name, ctors) =>
    { name, type := sort, ctors := ctors.map fun (name, type) => { name, type } }) false

/-- `field → result`. -/
def arrow (field result : Expr) : Expr := .forallE `x field result .default

/-- `T`. -/
def T : Name := named "T"
/-- `idT`. -/
def idT : Name := named "idT"

/-- `T : Type` with `T.mk : field → T`, and `idT : T → T := fun x => x`. -/
def fieldOf (field : Expr) : CoreM Environment :=
  checked [block (.sort 1) [(T, [(T ++ `mk, arrow field (mkConst T))])],
    definition idT (arrow (mkConst T) (mkConst T)) (.lam `x (mkConst T) (.bvar 0) .default)]

-- The inductive types agree in everything but the type of the constructor's field: `T.mk` is
-- compared because `T` names it.
/-- info: "RenamingTests.T.mk: RenamingTests.T.mk differs from its copy in the certifying environment" -/
#guard_msgs in
#eval disagreement (fieldOf (mkConst ``Nat)) (fieldOf (mkConst ``Bool)) [T]

-- The same from a definition over `T`, whose type and value are the same expressions.
/-- info: "RenamingTests.T.mk: RenamingTests.T.mk differs from its copy in the certifying environment" -/
#guard_msgs in
#eval disagreement (fieldOf (mkConst ``Nat)) (fieldOf (mkConst ``Bool)) [idT]

-- The same inductive type agrees, from `T`, from `idT` and from the recursor.
/-- info: "agree" -/
#guard_msgs in
#eval disagreement (fieldOf (mkConst ``Nat)) (fieldOf (mkConst ``Nat)) [T, idT, T ++ `rec]

/-- `A`. -/
def A : Name := named "A"
/-- `B`. -/
def B : Name := named "B"

/-- The mutual block of `A`, with `A.mk : A`, and `B`, with `B.mk : field → B`. -/
def mutualOf (field : Expr) : CoreM Environment :=
  checked [block (.sort 1)
    [(A, [(A ++ `mk, mkConst A)]), (B, [(B ++ `mk, arrow field (mkConst B))])]]

-- The block differs in its second member, which `A` names as a member of its block (`all`).
/-- info: "RenamingTests.B.mk: RenamingTests.B.mk differs from its copy in the certifying environment" -/
#guard_msgs in
#eval disagreement (mutualOf (mkConst ``Nat)) (mutualOf (mkConst ``Bool)) [A]

/-- info: "agree" -/
#guard_msgs in
#eval disagreement (mutualOf (mkConst ``Nat)) (mutualOf (mkConst ``Nat)) [A]

/-- `S`. -/
def S : Name := named "S"
/-- `first`. -/
def first : Name := named "first"

/-- `S : Prop` with `S.mk : True → field → S`, the theorem `S.proof : S := S.mk True.intro value`,
and `first : True := S.proof.1`. -/
def structOf (field value : Expr) : CoreM Environment :=
  checked [block (.sort 0) [(S, [(S ++ `mk, arrow (mkConst ``True) (arrow field (mkConst S)))])],
    .thmDecl
      { name := S ++ `proof, levelParams := [], type := mkConst S,
        value := mkApp2 (mkConst (S ++ `mk)) (mkConst ``True.intro) value },
    definition first (mkConst ``True) (.proj S 0 (mkConst (S ++ `proof)))]

-- `first` has the same type and value in both, and `S` only as the structure of the projection,
-- whose second field has another type.
/-- info: "RenamingTests.S.mk: RenamingTests.S.mk differs from its copy in the certifying environment" -/
#guard_msgs in
#eval disagreement (structOf (mkConst ``Nat) (mkConst ``Nat.zero))
  (structOf (mkConst ``Bool) (mkConst ``Bool.true)) [first]

/-- info: "agree" -/
#guard_msgs in
#eval disagreement (structOf (mkConst ``Nat) (mkConst ``Nat.zero))
  (structOf (mkConst ``Nat) (mkConst ``Nat.zero)) [first]

end CertiLean.Tactic.RenamingTests
