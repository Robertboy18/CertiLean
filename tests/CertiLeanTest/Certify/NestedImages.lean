/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify

/-! # Retained objects and fresh results chosen on a projected field -/

namespace CertiLeanTest.Certify.NestedImages

structure Tray where
  changed : Bool
  entries : List (Option String)

def leading (t : Tray) : Option String :=
  match t.entries with
  | [] => none
  | head :: _ => head

inductive Section where
  | single (cell : Option String)
  | group (cells : List (Option String))

structure Batch where
  session : Nat
  part : Section

def start (b : Batch) : Option String :=
  match b.part with
  | .single cell => cell
  | .group [] => none
  | .group (first :: _) => first

structure TrayOf (α : Type) where
  fixed : Bool
  entries : List (Option α)

def first? {α : Type} (t : TrayOf α) : Option α :=
  match t.entries with
  | [] => none
  | head :: _ => head

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean leading

example := @leading.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean start

example := @start.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean first?

example := @first?.certified.total

open CertiLean.Source.Claim

private noncomputable def read (slots : List Image) :=
  FieldLayout.direct 12 leading.certified.declaration.params.toList
    [.record ⟨.anonymous, 0, 1, 0, 1⟩ slots] leading.certified.code

/-- The empty list branch constructs a new immediate. -/
example : read [.tagged 0] = some (.tagged 0) := rfl

/-- The other branch returns precisely the observed first child. -/
example (head : Image) : read [.ctor 1 [head, .tagged 0]] = some head := rfl

/-- The selecting path is required even for a constant result. -/
example : read [] = none := rfl

/-- A child with the right tag and no head cannot justify the projection. -/
example : read [.ctor 1 []] = none := rfl

inductive Origin where
  | localFile (name : String)
  | remote (name : String) (flag : Bool) (rev : Option String)

structure Entry where
  revision : Option String
  origin : Origin
  count : UInt16

def revision? (entry : @& Entry) : Option String :=
  match entry.origin with
  | .localFile _ => none
  | .remote _ _ rev => rev

inductive Query where
  | empty
  | lookup (entry : Entry)

def fromQuery (q : @& Query) : Option String :=
  match q with
  | .empty => none
  | .lookup entry => entry.revision

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean revision?

example := @revision?.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fromQuery

example := @fromQuery.certified.total

open Lean Compiler.LCNF CertiLean CertiLean.EndToEnd

private noncomputable def checkOrigin (origin : FieldLayout.Root) :=
  let parent : NestedRoot.Parent :=
    ⟨⟨.anonymous, 0, 2, 0, 2⟩, [.full erasedRoot, origin], by unfold CtorReady; decide, rfl⟩
  NestedRoot.select? parent revision?.certified.declaration.params.back!.fvarId
    12 revision?.certified.code

/-- A matching tag on a word with no payload is insufficient. -/
example : checkOrigin (.full (Dispatch.taggedRoot 1 (by decide))) = none := rfl

/-- Both object slots of a mixed child are available at their actual indices. -/
example (name rev : RootImage) :
    checkOrigin (.record ⟨.anonymous, 1, 2, 0, 1⟩ [name, rev]
      (by unfold CtorReady; decide) rfl) = some rev.val := rfl

end CertiLeanTest.Certify.NestedImages
