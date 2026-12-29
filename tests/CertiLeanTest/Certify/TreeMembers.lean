/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Members of the module that call themselves on a recursive field of their parameter

The module imports only `Init`. `allZero` has an object `cases` on its list parameter and calls
itself on the tail, an object field at a position whose field type is `List` again
(`Shaped.recursiveFields`); the call is not a tail call, as the body tests its result before the
head. So it is a shaped member with the tree shape (`ObjectShape.tree`). The
signature of the module claims that shape for the parameter and for the local of the tail
(`Module.treeLocals`). The shape checker accepts the call on the tail, because the read of a
recursive field of a tree value is a tree value again (`fieldShape`, `codeShapeOk`,
`checkModule`).

`zeroList` passes its parameter to `allZero` and returns the result, as `List.and` passes its list
to a specialization of `List.all`; `bothZero` passes its two parameters to `allZero`. Their shape
contexts claim the tree shape for those parameters (`Shaped.treeArguments`), and they are
certified by `Closing.Input.shapedModuleCallRefines_of_members_linked`
(`ShapedModuleCallRefines`, compiler IR → C refinement): `allZero` compares the head with `==` of `UInt32`, a
function of `lean.h` with a header row. The functions are examples: the closing theorem and the
checkers hold for every body of this shape.

`zeroListTail` passes its parameter to `allZeroTail`, whose call of itself is a tail call, which
the emitter lowers to a jump to the start of its function. The body of `allZeroTail` is certified
by the shaped validator with self tail calls (`BodyModule.validateShapedWith true`, a `hole` at the
call, `BodyProfile.checkSelfTails`), its located body holds on shaped entries
(`SelfTailCallee.shapedModuleBody_of_ready`), and `zeroListTail` is certified by
`Closing.Input.shapedModuleCallRefines_of_tails_linked` (`ShapedModuleCallRefines`, claim level
1). `andAll` passes its parameter to `allTrue`, which tests the head of a `List Bool` and calls
itself on the tail in tail position; it is certified the same way. They are examples too: the
theorems hold for every shaped member with self tail calls.

`lastOr` calls itself on the tail in tail position and increments the head that it passes on, a
nonpersistent increment, which a shaped member may not have (`Module.persistentCounts`).
`lastOrHead` passes its parameters to `lastOr` and returns the result: it is certified by the
wrapper route with the counted callee with self tail calls (`Shaped.tailCandidate?`): `lastOr` by
`Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails` at the tree shape of its
list parameter (`CountedShapedCallRefines`), and `lastOrHead` by
`CountedShapedCallRefines.wrapper_of_readyCallee` (`CountedShapedModuleCallRefines`, claim level
1). It is an example: the theorems hold for every such callee and wrapper.

`lastOrZero` binds the literal `0` before its call of `lastOr`: the shape checker accepts the
body of `lastOr` and that of `lastOrZero` (`checkModule`, `codeShapeOk`), so its calls are on
shaped arguments, and it is certified by `CountedShapedCallRefines.checkedWrapper_of_readyCallee`
(`CountedShapedModuleCallRefines`, compiler IR → C refinement), for every body with literals before such a
call.

`Tree.iterNat`, the shape of `Std.DTreeMap.Internal.Impl.iterOfTree` at `Nat` keys and values,
binds the constructor `NatPath.done`, which has no fields, before its call of
`NatPath.prependMap`. Such a constructor is the boxed tag of the constructor and allocates
nothing: the wrapper route takes it as it takes a literal (`afterLiterals`), and `Tree.iterNat` is
certified the same way, for every body with literals and constructors without fields before such
a call.

`Tree.iter`, the function of `Tree.iterNat` at every key and value type, is emitted as a call of
`Tree.iter._redArg`, which binds `Path.done` and calls `Path.prependMap._redArg`: its module has
three members, and its callee is itself a wrapper of the counted route (`Candidate.wrapped`). The
claim of `Tree.iter._redArg` at the module of `Path.prependMap._redArg` holds at the module of both
(`CountedShapedModuleCallRefines.cons_of_letsAll`), and `Tree.iter` is certified over that module
by `CountedShapedModuleCallRefines.wrapper_of_readyCallee_cons` (`CountedShapedModuleCallRefines`,
compiler IR → C refinement). It is an example: the theorems hold for every wrapper of such a wrapper.

`Tree.minKey`, the shape of `Std.DTreeMap.Internal.Impl.minKey`, is emitted as a call of
`Tree.minKey._redArg`. That body reads the left subtree of its parameter (`let l := oproj[3] t`),
has its object `cases` on the read, calls itself on it in tail position and increments the key
that it returns, a nonpersistent increment. The counted route with self tail calls takes the
projections before the `cases` (`Shaped.leadingReads?`, `Shaped.tailCandidate?`): the signature
claims the tree shape for the parameter and for the local of the read, the read of a recursive
field of a tree value is a tree value again (`fieldShape`), and the validator checks the read as a
`value` node (`BodyModule.validateCountedShapedWith`, `checkFieldProjection`). `Tree.minKey` and
`Tree.maxKey` are certified by the wrapper route (`CountedShapedModuleCallRefines`, compiler IR → C refinement).
They are examples: the theorems hold for every body with object projections before such a
`cases`.

`Poly.getConst`, the shape of `Int.Linear.Poly.getConst`, is emitted as one function, without a
`_redArg` callee: its own body has the object `cases` on its parameter, increments the field it
returns and calls itself on a recursive field in tail position. The shaped route takes the body of
such a declaration, which reaches no other definition, as a candidate with self tail calls
(`Shaped.tailCandidate?` at `counts = false`), and certifies it by
`Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails`
(`CountedShapedCallRefines`, compiler IR → C refinement). `Nm.hasNum` has that form with no increment or
decrement. `Nm.getRoot`, the shape of `Lean.Name.getRoot`, has default alternatives in its `cases`
on the parameter and on the field it reads, and the tree shape has the layouts of all the
constructors of the type (`Candidate.defaultType?`). Both are certified the same way. They are
examples: the theorem holds for every such body.

`hasU32` calls itself in tail position in an arm of a `cases` on the result of `x == y`, a call of
the function `UInt32.decEq` of `lean.h` with a header row. The search with the header targets
leaves holes only at the self tail calls (`Candidate.headerCalls`), and the body is certified by
`Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_linked` at the call table of
the header targets over the links of the C file (`CountedShapedCallRefines`, compiler IR → C refinement). It is
an example: the theorem holds for every such body and every list of links.

`countU32` makes the comparison of `hasU32` and adds `1` to the result of a self call outside tail
position by `UInt32.add`, also a function of `lean.h` with a header row. The shaped route takes the
module of `countU32` alone, at the call table of `countU32` followed by the header targets of the C
file (`Shaped.selfCandidate?`), and it is certified by
`Closing.Input.shapedModuleCallRefines_of_tail_linked` (`ShapedModuleCallRefines`, compiler IR → C refinement).
It is an example: the theorem holds for every self recursive member alone whose body the shaped
validator accepts with self tail calls, and for every list of links.

These routes do not take two calls. `lastOrSucc` computes `d + 1` before its call of `lastOr`, and
the wrapper route takes only literals and constructors without fields before the call. `Poly.depth`
calls itself outside tail position and adds `1` by `Nat.add`, a call that the shaped route does
not take, and the body validator leaves a hole at that call. The counted route
(`Tactic.Certify.CountedRoute`), one of the last passes, certifies both. `Poly.coeff`, the shape of
`Int.Linear.Poly.coeff`, compares two `Nat`s with `Nat.decEq`, whose C function reads memory, and
returns the `Int` literal `0` in its other arm: the contract route takes its shaped body with the
self call in tail position, and certifies it by `EndToEnd.HeaderContractWarmShapedCallRefines`
(compiler IR → C refinement under `ParametersShaped entry`, `CountsReady caller`, `MpzTied caller` and
`OnceStatics.Warm caller`, at the generated-main data runtime with the assumed big-number
contracts). It is one example of that route.
-/

namespace CertiLeanTest.Certify.TreeMembers

open CertiLean.CompCert.V318.Concrete.Runtime

/-- Whether every element of a list is zero: an object `cases` on the parameter, and a call of
itself on the tail, whose result the body tests before the head. -/
def allZero : List UInt32 → Bool
  | [] => true
  | x :: xs => allZero xs && x == 0

/-- Whether every element of a list is zero: passes the parameter to `allZero` and returns the
result, as `List.and` passes its list to a specialization of `List.all`. -/
def zeroList (xs : List UInt32) : Bool := allZero xs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean zeroList

example := (zeroList.certified.refines : ShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- Whether every element of two lists is zero: passes both parameters to `allZero`, the second in
an arm of the `cases` on the result of the first call. -/
def bothZero (xs ys : List UInt32) : Bool := allZero xs && allZero ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bothZero

example := (bothZero.certified.refines : ShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- Whether every element of a list is zero: an object `cases` on the parameter, and a tail call of
itself on the tail. -/
def allZeroTail : List UInt32 → Bool
  | [] => true
  | x :: xs => x == 0 && allZeroTail xs

/-- Whether every element of a list is zero: passes the parameter to `allZeroTail`. -/
def zeroListTail (xs : List UInt32) : Bool := allZeroTail xs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean zeroListTail

example := (zeroListTail.certified.refines : ShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- Whether every flag of a list holds: an object `cases` on the parameter, the test of the head,
and a tail call of itself on the tail. -/
def allTrue : List Bool → Bool
  | [] => true
  | b :: bs => b && allTrue bs

/-- Whether every flag of a list holds: passes the parameter to `allTrue`. -/
def andAll (xs : List Bool) : Bool := allTrue xs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean andAll

example := (andAll.certified.refines : ShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The last element of a list, or `d` for the empty list: a call of itself on the tail with the
head. -/
def lastOr : List Nat → Nat → Nat
  | [], d => d
  | x :: xs, _ => lastOr xs x

/-- The last element of `xs`, or `d` for the empty list: passes its parameters to `lastOr` and
returns the result. -/
def lastOrHead (xs : List Nat) (d : Nat) : Nat := lastOr xs d

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lastOrHead

example := (lastOrHead.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The last element of a list, or `0`: binds the literal `0` and passes it with its parameter
to `lastOr`. -/
def lastOrZero (xs : List Nat) : Nat := lastOr xs 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lastOrZero

example := (lastOrZero.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The last element of a list, or `d + 1`: computes `d + 1` before its call of `lastOr`. -/
def lastOrSucc (xs : List Nat) (d : Nat) : Nat := lastOr xs (d + 1)

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.TreeMembers.lastOrSucc (witness value (hole), without node checks): let _x.9 := Nat.add d.7 _uniq.8; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: the witness hole of the member CertiLeanTest.Certify.TreeMembers.lastOr has holes under the contract profile with node checks: cases on x.1 : tobj; the body validator takes a `cases` only on a discriminant of the type `UInt8` (`checkCases`), and a `cases` on an object is a node of the validator of bodies with object `cases` (`BodyModule.validateShaped`), which the route does not run
-/
#guard_msgs (drop warning, all) in
certilean_before_passes lastOrSucc

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lastOrSucc

example := (lastOrSucc.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ .none false
    (Contract.registry ++ Contract.NatArith.family.entries))

/-- A binary tree with a size, a key and a value at each inner node, the shape of the trees of
`Std.DTreeMap.Internal.Impl`. -/
inductive Tree (α : Type) (β : Type) where
  | inner (size : Nat) (k : α) (v : β) (l r : Tree α β)
  | leaf

/-- Whether the tree is a leaf. -/
def Tree.isEmpty {α β : Type} : Tree α β → Bool
  | .leaf => true
  | .inner .. => false

/-- The key of the leftmost inner node of a tree that is not a leaf. -/
def Tree.minKey {α β : Type} : (t : Tree α β) → t.isEmpty = false → α
  | .inner _ k _ .leaf _, _ => k
  | .inner _ _ _ l@(.inner ..) _, _ => l.minKey (by simp_all [Tree.isEmpty])

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Tree.minKey
#assert_axioms Tree.minKey.certified.refines Tree.minKey.certified.total

example := (Tree.minKey.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The key of the rightmost inner node of a tree that is not a leaf. -/
def Tree.maxKey {α β : Type} : (t : Tree α β) → t.isEmpty = false → α
  | .inner _ k _ _ .leaf, _ => k
  | .inner _ _ _ _ r@(.inner ..), _ => r.maxKey (by simp_all [Tree.isEmpty])

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Tree.maxKey
#assert_axioms Tree.maxKey.certified.refines Tree.maxKey.certified.total

example := (Tree.maxKey.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The key of the leftmost inner node of a tree, or `none` at a leaf. Its body has the `cases`
on the tree first, and in the arm of an inner node the projection of the left subtree and a
`cases` on it. -/
def Tree.minKey? {α β : Type} : Tree α β → Option α
  | .leaf => none
  | .inner _ k _ .leaf _ => some k
  | .inner _ _ _ l@(.inner ..) _ => l.minKey?

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Tree.minKey?
#assert_axioms Tree.minKey?.certified.refines Tree.minKey?.certified.total

example := (Tree.minKey?.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The key of the leftmost inner node of a tree, or `d` at a leaf. -/
def Tree.minKeyD {α β : Type} : Tree α β → α → α
  | .leaf, d => d
  | .inner _ k _ .leaf _, _ => k
  | .inner _ _ _ l@(.inner ..) _, d => l.minKeyD d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Tree.minKeyD
#assert_axioms Tree.minKeyD.certified.refines Tree.minKeyD.certified.total

example := (Tree.minKeyD.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The last element of a list, or `d` for the empty list: the same form on a list. -/
def lastD {α : Type} : List α → α → α
  | [], d => d
  | [a], _ => a
  | _ :: b :: as, d => lastD (b :: as) d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lastD
#assert_axioms lastD.certified.refines lastD.certified.total

example := (lastD.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- A path to the leftmost inner node of a tree of `Nat` keys and values, with the key, the value
and the right subtree of every inner node on the way, the shape of `Std.DTreeMap.Internal.Zipper`
at `Nat` keys and values: `done` is a constructor without fields. -/
inductive NatPath where
  | done
  | cons (k : Nat) (v : Nat) (tree : Tree Nat Nat) (next : NatPath)

/-- The path of a tree before a path: a call of itself on the left subtree in tail position, with
the key, the value and the right subtree before the path. -/
def NatPath.prependMap : Tree Nat Nat → NatPath → NatPath
  | .leaf, p => p
  | .inner _ k v l r, p => prependMap l (.cons k v r p)

/-- The path to the leftmost inner node of a tree, the shape of
`Std.DTreeMap.Internal.Impl.iterOfTree` at `Nat` keys and values: binds the constructor
`NatPath.done` and passes it with its parameter to `NatPath.prependMap`. -/
def Tree.iterNat (t : Tree Nat Nat) : NatPath := NatPath.prependMap t .done

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Tree.iterNat

example := (Tree.iterNat.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- A path to the leftmost inner node of a tree at every key and value type. -/
inductive Path (α : Type) (β : Type) where
  | done
  | cons (k : α) (v : β) (tree : Tree α β) (next : Path α β)

/-- The path of a tree before a path, at every key and value type. -/
def Path.prependMap {α β : Type} : Tree α β → Path α β → Path α β
  | .leaf, p => p
  | .inner _ k v l r, p => prependMap l (.cons k v r p)

/-- The path to the leftmost inner node of a tree, the shape of
`Std.DTreeMap.Internal.Impl.iterOfTree`: emitted as a call of `Tree.iter._redArg`, whose body
binds `Path.done` and calls `Path.prependMap._redArg`. -/
def Tree.iter {α β : Type} (t : Tree α β) : Path α β := Path.prependMap t .done

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Tree.iter

example := (Tree.iter.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- A polynomial: a constant, or a coefficient and a variable before a polynomial. -/
inductive Poly where
  | num (k : Int)
  | add (k : Int) (v : Nat) (p : Poly)

/-- The constant of a polynomial: one function that calls itself on the polynomial after the
first coefficient in tail position. -/
def Poly.getConst : Poly → Int
  | .num k => k
  | .add _ _ p => p.getConst

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Poly.getConst

example := (Poly.getConst.certified.refines : CountedShapedCallRefines _ _ _ _ _ _ _ _)

/-- A name: anonymous, or a name and a string or a number after it. -/
inductive Nm where
  | anonymous
  | str (pre : Nm) (s : String)
  | num (pre : Nm) (i : Nat)

/-- Whether a name ends with a number after its strings, with no increment or decrement. -/
def Nm.hasNum : Nm → Bool
  | .anonymous => false
  | .num .. => true
  | .str p _ => p.hasNum

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Nm.hasNum

example := (Nm.hasNum.certified.refines : CountedShapedCallRefines _ _ _ _ _ _ _ _)

/-- The first component of a name: default alternatives in the `cases` on the name and on its
prefix. -/
def Nm.getRoot : Nm → Nm
  | .anonymous => .anonymous
  | n@(.str .anonymous _) => n
  | n@(.num .anonymous _) => n
  | .str n _ => n.getRoot
  | .num n _ => n.getRoot

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Nm.getRoot

example := (Nm.getRoot.certified.refines : CountedShapedCallRefines _ _ _ _ _ _ _ _)

/-- The number of coefficients of a polynomial: its self call is not in tail position. -/
def Poly.depth : Poly → Nat
  | .num _ => 0
  | .add _ _ p => p.depth + 1

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.TreeMembers.Poly.depth (witness cases [value (leaf), value (hole)], without node checks): let _x.4 := CertiLeanTest.Certify.TreeMembers.Poly.depth _uniq.3; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation -/
#guard_msgs (drop warning, all) in
certilean_before_passes Poly.depth

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Poly.depth

example := (Poly.depth.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ .none false
    (Contract.registry ++ Contract.NatArith.family.entries))

/-- Whether a list of `UInt32` has an element equal to `y`: its self call in tail position is in an
arm of a `cases` on the comparison `x == y`, a call of the function `UInt32.decEq` of `lean.h` with
a header row. -/
def hasU32 (xs : List UInt32) (y : UInt32) : Bool :=
  match xs with
  | [] => false
  | x :: xs => bif x == y then true else hasU32 xs y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hasU32

example := (hasU32.certified.refines : CountedShapedCallRefines _ _ _ _ _ _ _ _)

/-- The number of elements of a list of `UInt32` equal to `y`: after the same comparison, a self
call is not in tail position, and the body adds `1` to its result by `UInt32.add`, a function of
`lean.h` with a header row. -/
def countU32 (xs : List UInt32) (y : UInt32) : UInt32 :=
  match xs with
  | [] => 0
  | x :: xs => bif x == y then countU32 xs y + 1 else countU32 xs y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean countU32

example := (countU32.certified.refines : ShapedModuleCallRefines _ _ _ _ _
  ([countU32.certified.input].map CertiLean.EndToEnd.Closing.Input.declaration) _ _ _)

/-- The coefficient of a variable in a polynomial, the shape of `Int.Linear.Poly.coeff`: its self
call in tail position is in an arm of a `cases` on the comparison `x == y` of `Nat`, a call of
`Nat.decEq`, whose C function reads memory (`MpzTied`), and its other arm returns the `Int`
literal `0`. -/
def Poly.coeff (p : Poly) (x : Nat) : Int :=
  match p with
  | .add a y p => bif x == y then a else p.coeff x
  | .num _ => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Poly.coeff

example := (Poly.coeff.certified.refines : ∀ value, _ →
  CertiLean.EndToEnd.HeaderContractWarmShapedCallRefines _ _ _ _ _ _ value _ _ _)

end CertiLeanTest.Certify.TreeMembers
