/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Base.KernelForm

/-!
# `structural_form` and `kernel_form`

`structural_form` on a mutual block over a nested type, where one definition recurses below a pair, and on a single
definition. `kernel_form` on a definition that reaches the block through another definition and through a structural
recursion, with a rule for a constant and one for an applied constant. `reaches` checks that the form does not reach
what was replaced. A definition keeps a term on which a type depends, and what else it reaches is replaced. The commands
refuse a definition that does not recurse by a measure, a part of a block, a theorem that is not an equation of closed
terms and a rule that replaces nothing.
-/

namespace CertiLeanTest.Tactic.KernelForm

open Lean Elab Command

/-! ## Structural forms -/

/-- A named tree; a node has groups of children, each with a number. -/
inductive Tree where
  | leaf (name : String)
  | node (name : String) (groups : List (Nat × List Tree))

mutual

/-- The length of all names of a tree, `unit` for each character. -/
def Tree.weight (unit : Nat) : Tree → Nat
  | .leaf name => unit * name.length
  | .node name groups => unit * name.length + groupsWeight unit groups
termination_by tree => 2 * sizeOf tree

/-- The weights of the groups, each as often as its number says. -/
def groupsWeight (unit : Nat) : List (Nat × List Tree) → Nat
  | [] => 0
  | (count, trees) :: groups => count * treesWeight unit trees + groupsWeight unit groups
termination_by groups => 2 * sizeOf groups

/-- The weight of a list of trees. -/
def treesWeight (unit : Nat) : List Tree → Nat
  | [] => 0
  | tree :: trees => tree.weight unit + treesWeight unit trees
termination_by trees => 2 * sizeOf trees

end

structural_form Tree.weight groupsWeight treesWeight

/-- info: CertiLeanTest.Tactic.KernelForm.Tree.weight.structural_eq : Tree.weight.structural = Tree.weight -/
#guard_msgs in
#check Tree.weight.structural_eq

/-- info: CertiLeanTest.Tactic.KernelForm.groupsWeight.structural_eq : groupsWeight.structural = groupsWeight -/
#guard_msgs in
#check groupsWeight.structural_eq

/-- `n` times `size`, by a measure. -/
def times (size : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => size + times size n
termination_by n => n

structural_form times

/-- info: CertiLeanTest.Tactic.KernelForm.times.structural_eq : times.structural = times -/
#guard_msgs in
#check times.structural_eq

/--
info: 'CertiLeanTest.Tactic.KernelForm.Tree.weight.structural_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tree.weight.structural_eq

/-! ## Forms with replaced parts -/

/-- `List.contains` for names, by their lengths first. -/
def containsByLength (names : List String) (name : String) : Bool :=
  names.any fun other => other.length == name.length && other == name

theorem containsByLength_eq : containsByLength = @List.contains String _ := by
  funext names name
  apply Bool.eq_iff_iff.mpr
  simp only [containsByLength, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨other, member, _, rfl⟩
    exact member
  · exact fun member => ⟨name, member, rfl, rfl⟩

/-- The name of a tree. -/
def Tree.name : Tree → String
  | .leaf name | .node name _ => name

/-- The weight of a tree whose name is in `names`. -/
def Tree.weightIn (names : List String) (tree : Tree) : Nat :=
  if names.contains tree.name then tree.weight 2 else 0

/-- The weights of the trees whose names are in `names`. -/
def total (names : List String) : List Tree → Nat
  | [] => 0
  | tree :: trees => tree.weightIn names + total names trees

/-- `total` for the kernel. -/
kernel_form totalInKernel : total using Tree.weight.structural_eq, containsByLength_eq

/-- info: CertiLeanTest.Tactic.KernelForm.totalInKernel_eq : totalInKernel = total -/
#guard_msgs in
#check totalInKernel_eq

example : totalInKernel ["ab", "root"]
    [.leaf "ab", .leaf "abc", .node "root" [(3, [.leaf "x", .leaf "yz"]), (0, [.leaf "z"])]] = 30 := by
  decide +kernel

/-- Whether the value of `root`, or of a definition that it reaches, has the constant `target`. -/
elab "reaches " root:ident target:ident : command => liftTermElabM do
  let root ← realizeGlobalConstNoOverload root
  let target ← realizeGlobalConstNoOverload target
  let mut seen : NameSet := {}
  let mut open_ := [root]
  repeat
    let c :: rest := open_ | break
    open_ := rest
    if seen.contains c then continue
    seen := seen.insert c
    if let some (.defnInfo d) := (← getEnv).find? c then open_ := d.value.getUsedConstants.toList ++ open_
  logInfo m!"{seen.contains target}"

/-- info: true -/
#guard_msgs in reaches total Tree.weight
/-- info: false -/
#guard_msgs in reaches totalInKernel Tree.weight
/-- info: true -/
#guard_msgs in reaches total List.contains
/-- info: false -/
#guard_msgs in reaches totalInKernel List.contains

/-! ## A type that depends on what is replaced -/

/-- A number below `times 2 n + 1`. -/
def bounded (n : Nat) : Fin (times 2 n + 1) := 0

/-- Three times `n`. -/
def triple (n : Nat) : Nat := times 3 n

/-- `times` occurs in the type of `bounded n` and below `triple`. -/
def mixed (n : Nat) : Nat := triple n + (bounded n).val

kernel_form mixedForm : mixed using times.structural_eq

/-- info: CertiLeanTest.Tactic.KernelForm.mixedForm_eq : mixedForm = mixed -/
#guard_msgs in
#check mixedForm_eq

/-- info: false -/
#guard_msgs in reaches mixedForm triple
/-- info: true -/
#guard_msgs in reaches mixedForm times
/-- info: true -/
#guard_msgs in reaches mixedForm bounded

/-! ## Refusals -/

/--
error: duplicate rule for
  times
-/
#guard_msgs in
kernel_form duplicate : mixed using times.structural_eq, times.structural_eq

/-- A match on a whole application masks any replacement of its argument. -/
def inner : Nat := 2

def outer : Nat := Nat.succ inner

theorem inner_eq : 2 = inner := rfl
theorem outer_eq : 3 = Nat.succ inner := rfl

/--
error: outer does not reach
  inner
or only where a type depends on it
-/
#guard_msgs in
kernel_form shadowed : outer using outer_eq, inner_eq

/-- error: total does not recurse by a measure -/
#guard_msgs in
structural_form total

mutual

/-- Whether a number is even, by a measure. -/
def even : Nat → Bool
  | 0 => true
  | n + 1 => odd n
termination_by n => n

/-- Whether a number is odd, by a measure. -/
def odd : Nat → Bool
  | 0 => false
  | n + 1 => even n
termination_by n => n

end

/-- error: the block of even consists of [even, odd] -/
#guard_msgs in
structural_form even

theorem odd_zero : odd 0 = false := by rw [odd]

theorem odd_all (n : Nat) (_ : n = 0) : odd n = false := by subst n; exact odd_zero

/--
error: odd_all is not an equation between closed terms:
  ∀ (n : Nat), n = 0 → odd n = false
-/
#guard_msgs in
kernel_form oddForm : odd using odd_all

/--
error: Tree.weight does not reach
  times
or only where a type depends on it
-/
#guard_msgs in
kernel_form weightForm : Tree.weight using times.structural_eq

/--
error: bounded does not reach
  times
or only where a type depends on it
-/
#guard_msgs in
kernel_form boundedForm : bounded using times.structural_eq

end CertiLeanTest.Tactic.KernelForm
