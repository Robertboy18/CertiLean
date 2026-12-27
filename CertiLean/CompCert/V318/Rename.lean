/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Clight

/-!
# Renaming the local names of a Clight function

The names that a C function gives its parameters, local variables, temporaries and labels mean
nothing outside of it. Lean numbers the variables of all functions of a C file in one sequence, so
one function has other local names in the C file of the whole module than in a file with a part of
the module.

* `Renaming`: a bijection of the identifiers, given with its inverse. `Renaming.ofPairs` reads one
  from a list of pairs that is a permutation of finitely many names.
* `Expr.renameLocals`, `Statement.renameLocals`, `Function.renameLocals`, `Fundef.renameLocals`,
  `GlobDef.renameLocals`: the bijection applied to the names of the variables, temporaries,
  parameters and labels. The types and the names of fields and composite types stay.
* `Renaming.Fixes`: the renaming leaves the names of all definitions of a program alone. A body
  names a global function or variable in the same way as a local one (`Expr.variable`), so only such
  a renaming keeps what the body means. The simulation is in `Concrete/Relocate.lean`.

`Clight.Function.rename` (`Simulation/Main/RuntimeExtension.lean`) is the counterpart for the global
names: it renames the functions and variables of the program in a body and keeps the local ones.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Clight

/-- A bijection of the identifiers, given with its inverse `of`. -/
@[ext]
structure Renaming where
  to : Ident → Ident
  of : Ident → Ident
  of_to : ∀ name, of (to name) = name
  to_of : ∀ name, to (of name) = name

namespace Renaming

/-- The renaming that changes no name. -/
def refl : Renaming :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- The inverse of a renaming. -/
def symm (names : Renaming) : Renaming :=
  ⟨names.of, names.to, names.to_of, names.of_to⟩

/-- First `names`, then `next`. -/
def trans (names next : Renaming) : Renaming where
  to name := next.to (names.to name)
  of name := names.of (next.of name)
  of_to name := by rw [next.of_to, names.of_to]
  to_of name := by rw [names.to_of, next.to_of]

/-- A renaming gives different names different images. -/
theorem to_inj (names : Renaming) {left right : Ident} :
    names.to left = names.to right ↔ left = right :=
  ⟨fun same => by rw [← names.of_to left, same, names.of_to], fun same => same ▸ rfl⟩

/-- The renaming leaves the names of all definitions of `program` alone. -/
def Fixes (names : Renaming) (program : ProgramInput) : Prop :=
  ∀ entry ∈ program.definitions, names.to entry.1 = entry.1

/-- The renaming that changes no name leaves those of every program alone. -/
theorem Fixes.refl (program : ProgramInput) : Renaming.refl.Fixes program :=
  fun _ _ => rfl

/-- The inverse of a renaming leaves the same names alone. -/
theorem Fixes.symm {names : Renaming} {program : ProgramInput} (fixes : names.Fixes program) :
    names.symm.Fixes program := fun entry member => by
  show names.of entry.1 = entry.1
  conv => lhs; rw [← fixes entry member]
  exact names.of_to entry.1

/-- One renaming after another leaves the names alone that both do. -/
theorem Fixes.trans {names next : Renaming} {program : ProgramInput} (fixes : names.Fixes program)
    (after : next.Fixes program) : (names.trans next).Fixes program := fun entry member => by
  show next.to (names.to entry.1) = entry.1
  rw [fixes entry member, after entry member]

/-- The second name of the first pair that has `name` first, and `name` when no pair has. -/
def image (pairs : List (Ident × Ident)) (name : Ident) : Ident :=
  ((pairs.find? fun pair => decide (pair.1 = name)).map Prod.snd).getD name

/-- No pair has the name first, so it is its own image. -/
theorem image_of_not_mem {pairs : List (Ident × Ident)} {name : Ident}
    (absent : name ∉ pairs.map Prod.fst) : image pairs name = name := by
  have none : (pairs.find? fun pair => decide (pair.1 = name)) = none :=
    List.find?_eq_none.mpr fun pair member same =>
      absent (of_decide_eq_true same ▸ List.mem_map_of_mem member)
  rw [image, none]
  rfl

/-- When no two pairs have the same first name, the image of a first name is the second name of its
pair. -/
theorem image_of_mem {pairs : List (Ident × Ident)} (nodup : (pairs.map Prod.fst).Nodup)
    {left right : Ident} (member : (left, right) ∈ pairs) : image pairs left = right := by
  induction pairs with
  | nil => cases member
  | cons pair rest inductionHypothesis =>
    obtain ⟨first, second⟩ := pair
    rw [List.map_cons, List.nodup_cons] at nodup
    by_cases same : first = left
    · subst same
      rcases List.mem_cons.mp member with equal | later
      · cases equal
        simp [image]
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) later) nodup.1
    · rcases List.mem_cons.mp member with equal | later
      · cases equal
        exact absurd rfl same
      · have next := inductionHypothesis nodup.2 later
        simpa [image, same] using next

/-- Whether the pairs are a permutation of finitely many names: no name comes first in two pairs or
second in two pairs, and the first names are the second names. -/
def isPermutation (pairs : List (Ident × Ident)) : Bool :=
  decide (pairs.map Prod.fst).Nodup && decide (pairs.map Prod.snd).Nodup &&
    pairs.all (fun pair => decide (pair.1 ∈ pairs.map Prod.snd)) &&
      pairs.all fun pair => decide (pair.2 ∈ pairs.map Prod.fst)

/-- The images under the pairs and under the exchanged pairs are inverse to each other. -/
private theorem image_image {pairs back : List (Ident × Ident)}
    (exchanged : ∀ left right, (left, right) ∈ pairs → (right, left) ∈ back)
    (nodup : (pairs.map Prod.fst).Nodup) (backNodup : (back.map Prod.fst).Nodup)
    (covered : ∀ name ∈ back.map Prod.fst, name ∈ pairs.map Prod.fst) (name : Ident) :
    image back (image pairs name) = name := by
  by_cases listed : name ∈ pairs.map Prod.fst
  · obtain ⟨⟨left, right⟩, member, rfl⟩ := List.mem_map.mp listed
    rw [image_of_mem nodup member, image_of_mem backNodup (exchanged _ _ member)]
  · rw [image_of_not_mem listed, image_of_not_mem fun member => listed (covered _ member)]

/-- **The renaming that takes the first name of each pair to its second one** and leaves every other
name alone, when the pairs are a permutation of finitely many names. -/
def ofPairs (pairs : List (Ident × Ident)) (permutes : isPermutation pairs = true) : Renaming :=
  have facts : ((pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup) ∧
      (∀ pair ∈ pairs, pair.1 ∈ pairs.map Prod.snd) ∧
        ∀ pair ∈ pairs, pair.2 ∈ pairs.map Prod.fst := by
    simpa only [isPermutation, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
      using permutes
  have seconds : (pairs.map Prod.swap).map Prod.fst = pairs.map Prod.snd := by
    rw [List.map_map]
    rfl
  { to := image pairs
    of := image (pairs.map Prod.swap)
    of_to := by exact (image_image (fun _ _ member => List.mem_map.mpr ⟨_, member, rfl⟩) facts.1.1
      (seconds ▸ facts.1.2) fun name listed => by
        rw [seconds] at listed
        obtain ⟨pair, member, rfl⟩ := List.mem_map.mp listed
        exact facts.2.2 pair member)
    to_of := by exact (image_image
      (fun _ _ listed => by
        obtain ⟨⟨_, _⟩, member, same⟩ := List.mem_map.mp listed
        cases same
        exact member)
      (seconds ▸ facts.1.2) facts.1.1 fun name listed => by
        rw [seconds]
        obtain ⟨pair, member, rfl⟩ := List.mem_map.mp listed
        exact facts.2.1 pair member) }

/-- The renaming leaves a name alone that no pair has first. -/
theorem ofPairs_of_not_mem {pairs : List (Ident × Ident)} (permutes : isPermutation pairs = true)
    {name : Ident} (absent : name ∉ pairs.map Prod.fst) : (ofPairs pairs permutes).to name = name :=
  image_of_not_mem absent

end Renaming

/-- The declarations of a function with their names renamed. -/
def renameDeclarations (names : Renaming) (declarations : List (Ident × CType)) :
    List (Ident × CType) :=
  declarations.map fun entry => (names.to entry.1, entry.2)

/-- The expression with its variables and temporaries renamed. -/
def Expr.renameLocals (names : Renaming) : Expr → Expr
  | .constInt bits type => .constInt bits type
  | .constFloat bits type => .constFloat bits type
  | .constSingle bits type => .constSingle bits type
  | .constLong bits type => .constLong bits type
  | .variable name type => .variable (names.to name) type
  | .tempVariable name type => .tempVariable (names.to name) type
  | .dereference pointer type => .dereference (pointer.renameLocals names) type
  | .addressOf value type => .addressOf (value.renameLocals names) type
  | .unary operation value type => .unary operation (value.renameLocals names) type
  | .binary operation left right type =>
      .binary operation (left.renameLocals names) (right.renameLocals names) type
  | .cast value type => .cast (value.renameLocals names) type
  | .field value name type => .field (value.renameLocals names) name type
  | .sizeOf measured type => .sizeOf measured type
  | .alignOf measured type => .alignOf measured type

mutual

/-- The statement with its variables, temporaries and labels renamed. -/
def Statement.renameLocals (names : Renaming) : Statement → Statement
  | .skip => .skip
  | .assign left right => .assign (left.renameLocals names) (right.renameLocals names)
  | .setTemp name value => .setTemp (names.to name) (value.renameLocals names)
  | .call result function arguments =>
      .call (result.map names.to) (function.renameLocals names)
        (arguments.map (Expr.renameLocals names))
  | .builtin result function types arguments =>
      .builtin (result.map names.to) function types (arguments.map (Expr.renameLocals names))
  | .sequence first second => .sequence (first.renameLocals names) (second.renameLocals names)
  | .ifThenElse condition thenBranch elseBranch =>
      .ifThenElse (condition.renameLocals names) (thenBranch.renameLocals names)
        (elseBranch.renameLocals names)
  | .loop body increment => .loop (body.renameLocals names) (increment.renameLocals names)
  | .break => .break
  | .continue => .continue
  | .return value => .return (value.map (Expr.renameLocals names))
  | .switch discriminant cases =>
      .switch (discriminant.renameLocals names) (cases.renameLocals names)
  | .label name body => .label (names.to name) (body.renameLocals names)
  | .goto name => .goto (names.to name)

/-- The cases of a `switch` with the variables, temporaries and labels of their bodies renamed. -/
def LabeledStatements.renameLocals (names : Renaming) : LabeledStatements → LabeledStatements
  | .nil => .nil
  | .cons value body tail => .cons value (body.renameLocals names) (tail.renameLocals names)

end

/-- **The function with its parameters, local variables, temporaries and labels renamed**: the same
type, the same constants, calls, fields and composite types. -/
def Function.renameLocals (names : Renaming) (function : Function) : Function where
  returnType := function.returnType
  callingConvention := function.callingConvention
  parameters := renameDeclarations names function.parameters
  variables := renameDeclarations names function.variables
  temporaries := renameDeclarations names function.temporaries
  body := function.body.renameLocals names

/-- The definition with the local names of its body renamed, when it has one. -/
def Fundef.renameLocals (names : Renaming) : Fundef → Fundef
  | .internal function => .internal (function.renameLocals names)
  | .external function arguments result convention =>
      .external function arguments result convention

/-- The global definition with the local names of its body renamed, when it is a function with
one. -/
def GlobDef.renameLocals (names : Renaming) : GlobDef → GlobDef
  | .function definition => .function (definition.renameLocals names)
  | .variable definition => .variable definition

/-- Renaming keeps the type annotation of an expression. -/
@[simp]
theorem Expr.typeOf_renameLocals (names : Renaming) (expression : Expr) :
    (expression.renameLocals names).typeOf = expression.typeOf := by
  cases expression <;> rfl

/-- The types of renamed declarations are those of the declarations. -/
@[simp]
theorem renameDeclarations_types (names : Renaming) (declarations : List (Ident × CType)) :
    (renameDeclarations names declarations).map Prod.snd = declarations.map Prod.snd := by
  rw [renameDeclarations, List.map_map]
  rfl

/-- The names of renamed declarations are the images of the names. -/
theorem renameDeclarations_names (names : Renaming) (declarations : List (Ident × CType)) :
    (renameDeclarations names declarations).map Prod.fst =
      (declarations.map Prod.fst).map names.to := by
  rw [renameDeclarations, List.map_map, List.map_map]
  rfl

/-- Renaming one list of declarations after another is renaming the joined list. -/
theorem renameDeclarations_append (names : Renaming) (first second : List (Ident × CType)) :
    renameDeclarations names first ++ renameDeclarations names second =
      renameDeclarations names (first ++ second) :=
  List.map_append.symm

section Laws

variable {first second both : Renaming}

/-- Two renamings of declarations one after the other are the renaming with their composition. -/
theorem renameDeclarations_trans (compose : ∀ name, second.to (first.to name) = both.to name)
    (declarations : List (Ident × CType)) :
    renameDeclarations second (renameDeclarations first declarations) =
      renameDeclarations both declarations := by
  rw [renameDeclarations, renameDeclarations, renameDeclarations, List.map_map]
  exact List.map_congr_left fun entry _ => Prod.ext (compose entry.1) rfl

/-- Two renamings of an expression one after the other are the renaming with their composition. -/
theorem Expr.renameLocals_trans (compose : ∀ name, second.to (first.to name) = both.to name)
    (expression : Expr) :
    (expression.renameLocals first).renameLocals second = expression.renameLocals both := by
  induction expression <;> simp only [Expr.renameLocals, *]

private theorem renameResult (compose : ∀ name, second.to (first.to name) = both.to name)
    (result : Option Ident) : (result.map first.to).map second.to = result.map both.to := by
  cases result with
  | none => rfl
  | some name => exact congrArg some (compose name)

private theorem renameArguments (compose : ∀ name, second.to (first.to name) = both.to name)
    (arguments : List Expr) :
    (arguments.map (Expr.renameLocals first)).map (Expr.renameLocals second) =
      arguments.map (Expr.renameLocals both) := by
  rw [List.map_map]
  exact List.map_congr_left fun expression _ => expression.renameLocals_trans compose

mutual

/-- Two renamings of a statement one after the other are the renaming with their composition. -/
theorem Statement.renameLocals_trans (compose : ∀ name, second.to (first.to name) = both.to name) :
    ∀ statement : Statement,
      (statement.renameLocals first).renameLocals second = statement.renameLocals both
  | .skip | .break | .continue => rfl
  | .assign left right => by
      simp only [Statement.renameLocals, Expr.renameLocals_trans compose]
  | .setTemp name value => by
      simp only [Statement.renameLocals, Expr.renameLocals_trans compose, compose]
  | .call result function arguments => by
      simp only [Statement.renameLocals, Expr.renameLocals_trans compose, renameResult compose,
        renameArguments compose]
  | .builtin result function types arguments => by
      simp only [Statement.renameLocals, renameResult compose, renameArguments compose]
  | .sequence one two => by
      simp only [Statement.renameLocals, one.renameLocals_trans compose,
        two.renameLocals_trans compose]
  | .ifThenElse condition thenBranch elseBranch => by
      simp only [Statement.renameLocals, Expr.renameLocals_trans compose,
        thenBranch.renameLocals_trans compose,
        elseBranch.renameLocals_trans compose]
  | .loop body increment => by
      simp only [Statement.renameLocals, body.renameLocals_trans compose,
        increment.renameLocals_trans compose]
  | .return value => by
      cases value <;>
        simp only [Statement.renameLocals, Option.map, Expr.renameLocals_trans compose]
  | .switch discriminant cases => by
      simp only [Statement.renameLocals, Expr.renameLocals_trans compose,
        cases.renameLocals_trans compose]
  | .label name body => by
      simp only [Statement.renameLocals, compose, body.renameLocals_trans compose]
  | .goto name => by
      simp only [Statement.renameLocals, compose]

/-- `Statement.renameLocals_trans` for the cases of a `switch`. -/
theorem LabeledStatements.renameLocals_trans
    (compose : ∀ name, second.to (first.to name) = both.to name) :
    ∀ cases : LabeledStatements,
      (cases.renameLocals first).renameLocals second = cases.renameLocals both
  | .nil => rfl
  | .cons value body tail => by
      simp only [LabeledStatements.renameLocals, body.renameLocals_trans compose,
        tail.renameLocals_trans compose]

end

/-- Two renamings of a function one after the other are the renaming with their composition. -/
theorem Function.renameLocals_trans (compose : ∀ name, second.to (first.to name) = both.to name)
    (function : Function) :
    (function.renameLocals first).renameLocals second = function.renameLocals both := by
  simp only [Function.renameLocals, renameDeclarations_trans compose,
    Statement.renameLocals_trans compose]

/-- Two renamings of a definition one after the other are the renaming with their composition. -/
theorem Fundef.renameLocals_trans (compose : ∀ name, second.to (first.to name) = both.to name)
    (definition : Fundef) :
    (definition.renameLocals first).renameLocals second = definition.renameLocals both := by
  cases definition with
  | internal function => exact congrArg Fundef.internal (function.renameLocals_trans compose)
  | external => rfl

/-- Two renamings of a global definition one after the other are the renaming with their
composition. -/
theorem GlobDef.renameLocals_trans (compose : ∀ name, second.to (first.to name) = both.to name)
    (definition : GlobDef) :
    (definition.renameLocals first).renameLocals second = definition.renameLocals both := by
  cases definition with
  | function definition => exact congrArg GlobDef.function (definition.renameLocals_trans compose)
  | «variable» => rfl

end Laws

/-- The renaming that changes no name leaves every expression as it is. -/
@[simp]
theorem Expr.renameLocals_refl (expression : Expr) :
    expression.renameLocals .refl = expression := by
  induction expression <;> simp only [Expr.renameLocals, *] <;> rfl

mutual

/-- The renaming that changes no name leaves every statement as it is. -/
@[simp]
theorem Statement.renameLocals_refl :
    ∀ statement : Statement, statement.renameLocals .refl = statement
  | .skip | .break | .continue | .goto _ => rfl
  | .assign left right => by simp only [Statement.renameLocals, Expr.renameLocals_refl]
  | .setTemp name value => by simp only [Statement.renameLocals, Expr.renameLocals_refl]; rfl
  | .call result function arguments => by
      simp only [Statement.renameLocals, Expr.renameLocals_refl, List.map_id_fun', id_eq,
        funext Expr.renameLocals_refl]
      cases result <;> rfl
  | .builtin result function types arguments => by
      simp only [Statement.renameLocals, List.map_id_fun', id_eq, funext Expr.renameLocals_refl]
      cases result <;> rfl
  | .sequence first second => by
      simp only [Statement.renameLocals, Statement.renameLocals_refl first,
        Statement.renameLocals_refl second]
  | .ifThenElse condition thenBranch elseBranch => by
      simp only [Statement.renameLocals, Expr.renameLocals_refl,
        Statement.renameLocals_refl thenBranch,
        Statement.renameLocals_refl elseBranch]
  | .loop body increment => by
      simp only [Statement.renameLocals, Statement.renameLocals_refl body,
        Statement.renameLocals_refl increment]
  | .return value => by
      cases value <;> simp only [Statement.renameLocals, Option.map, Expr.renameLocals_refl]
  | .switch discriminant cases => by
      simp only [Statement.renameLocals, Expr.renameLocals_refl,
        LabeledStatements.renameLocals_refl cases]
  | .label name body => by
      simp only [Statement.renameLocals, Statement.renameLocals_refl body]
      rfl

/-- `Statement.renameLocals_refl` for the cases of a `switch`. -/
@[simp]
theorem LabeledStatements.renameLocals_refl :
    ∀ cases : LabeledStatements, cases.renameLocals .refl = cases
  | .nil => rfl
  | .cons value body tail => by
      simp only [LabeledStatements.renameLocals, Statement.renameLocals_refl body,
        LabeledStatements.renameLocals_refl tail]

end

/-- The renaming that changes no name leaves every list of declarations as it is. -/
@[simp]
theorem renameDeclarations_refl (declarations : List (Ident × CType)) :
    renameDeclarations .refl declarations = declarations :=
  List.map_id _

/-- The renaming that changes no name leaves every function as it is. -/
@[simp]
theorem Function.renameLocals_refl (function : Function) :
    function.renameLocals .refl = function := by
  simp only [Function.renameLocals, renameDeclarations_refl, Statement.renameLocals_refl]

/-- The renaming that changes no name leaves every definition of a function as it is. -/
@[simp]
theorem Fundef.renameLocals_refl (definition : Fundef) :
    definition.renameLocals .refl = definition := by
  cases definition with
  | internal function => exact congrArg Fundef.internal function.renameLocals_refl
  | external => rfl

/-- The renaming that changes no name leaves every global definition as it is. -/
@[simp]
theorem GlobDef.renameLocals_refl (definition : GlobDef) :
    definition.renameLocals .refl = definition := by
  cases definition with
  | function definition => exact congrArg GlobDef.function definition.renameLocals_refl
  | «variable» => rfl

/-- The inverse of a renaming takes the renamed function back. -/
@[simp]
theorem Function.renameLocals_symm (names : Renaming) (function : Function) :
    (function.renameLocals names).renameLocals names.symm = function :=
  (function.renameLocals_trans (both := .refl) names.of_to).trans function.renameLocals_refl

/-- The inverse of a renaming takes the renamed definition back. -/
@[simp]
theorem Fundef.renameLocals_symm (names : Renaming) (definition : Fundef) :
    (definition.renameLocals names).renameLocals names.symm = definition :=
  (definition.renameLocals_trans (both := .refl) names.of_to).trans definition.renameLocals_refl

/-- The inverse of a renaming takes the renamed global definition back. -/
@[simp]
theorem GlobDef.renameLocals_symm (names : Renaming) (definition : GlobDef) :
    (definition.renameLocals names).renameLocals names.symm = definition :=
  (definition.renameLocals_trans (both := .refl) names.of_to).trans definition.renameLocals_refl

end CertiLean.CompCert.V318.Clight
