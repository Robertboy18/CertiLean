/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Closing.Covered.Cases
public import CertiLean.EndToEnd.Claim.ImageCall
public import CertiLean.Tactic.Certify.Route.ScalarPath

/-! # Caller images for nested constructor tests

A trace records the actual constructor at each switch and the object
slot followed after each nonterminal switch. To show that the inputs
are inhabited, build one image from the leaves up and check every
layout, tagged immediate and ownership count. The represented calls
may use any admissible image that exhibits the same observations.
-/

@[expose] public section
namespace CertiLean.EndToEnd.TagImage
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight
open CertiLean.Source.Ownership.Invariant (ImageUnshared)
open CertiLean.Source.Claim
open CertiLean.Runtime (State Heap)
open Closing Closing.Input

/-- A chain of switches with one projection between neighboring tests. -/
inductive Path where
  | last (info : CtorInfo)
  | child (info : CtorInfo) (slot : Nat) (next : Path)

/-- The tag read from an object slot in the heap. -/
def tag? (heap : Heap) : SourceValue → Option Nat
  | .tagged n => some n
  | .heap address => (heap address).map (·.header.tag)
  | _ => none

/-- The slot must belong to an actual live constructor object. -/
def field? (heap : Heap) (slot : Nat) : SourceValue → Option SourceValue
  | .heap a => do
    let o ← heap a
    let .constructor fields _ _ := o.payload | none
    fields[slot]?
  | _ => none

/-- Observe precisely the tags and the traversed object slots. -/
def reads (heap : Heap) : Path → SourceValue → Bool
  | .last info, v => tag? heap v == some info.cidx
  | .child info slot tail, v =>
    tag? heap v == some info.cidx && (field? heap slot v).any (reads heap tail)

/-- One concrete constructor with a zero for every unobserved slot. -/
def object (info : CtorInfo) (fields : List ImageValue) : ConstructorImage :=
  ⟨info.cidx, fields, List.replicate info.usize 0, List.replicate info.ssize 0⟩

/-- Allocate children before parents, preserving the immediate encoding
of nullary constructors. -/
def sample : Path → HeapImage × ImageValue
  | .last info =>
    if info.size + info.usize + info.ssize == 0 then ([], .tagged info.cidx)
    else ([object info (List.replicate info.size (.tagged 0))], .ref 0)
  | .child info slot tail =>
    let (image, value) := sample tail
    let fields := (List.replicate info.size (ImageValue.tagged 0)).set slot value
    (image ++ [object info fields], .ref image.length)

def validValue (objects : Nat) : ImageValue → Bool
  | .tagged n => decide (n < UInt32.size)
  | .ref i => decide (i < objects)

private theorem valueOk {n v} (h : validValue n v = true) :
    v.WellFormed n ∧ ∀ k, v = .tagged k → k < UInt32.size := by
  cases v with
  | tagged payload =>
    have small : payload < UInt32.size := of_decide_eq_true h
    exact ⟨Nat.lt_trans small (by decide), by intro k eq; cases eq; exact small⟩
  | ref i => exact ⟨(show i < n from of_decide_eq_true h), by intro k eq; cases eq⟩

/-- Check all constructor bounds and that every reference points to
a previously allocated object. -/
def validImage : Nat → HeapImage → Bool
  | _, [] => true
  | n, o :: os =>
    decide (o.tag ≤ RuntimeLimits.lean64.maxCtorTag) &&
      decide (o.objectFields.length < RuntimeLimits.lean64.maxCtorFields) &&
      o.objectFields.all (validValue n) &&
      decide (RuntimeLimits.lean64.wordBytes * o.usizeFields.length + o.scalarBytes.length <
        RuntimeLimits.lean64.maxCtorScalarBytes) && validImage (n + 1) os

def Small (image : HeapImage) : Prop :=
  ∀ o ∈ image, ∀ k, ImageValue.tagged k ∈ o.objectFields → k < UInt32.size

private theorem imageOk {n image} (h : validImage n image = true) :
    HeapImage.WellFormedFrom n image ∧ Small image := by
  induction image generalizing n with
  | nil => exact ⟨trivial, by simp [Small]⟩
  | cons o os ih =>
    simp only [validImage, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨tag, size⟩, fields⟩, bytes⟩, tail⟩ := h
    obtain ⟨wf, small⟩ := ih tail
    refine ⟨⟨⟨tag, size, fun v mem => (valueOk (fields v mem)).1, bytes⟩, wf⟩, ?_⟩
    intro y mem k found
    rcases List.mem_cons.mp mem with eq | prior
    · subst y
      exact (valueOk (fields _ found)).2 k rfl
    · exact small y prior k found

/-- Even counting the root as owned, no object of the sample is shared. -/
def unique (image : HeapImage) (root : ImageValue) : Bool :=
  let values := (image.flatMap (·.objectFields) ++ [root]).map ImageValue.source
  (List.range image.length).all fun i => decide (Runtime.ownedAddressCount i values ≤ 1)

/-- The witness is checked independently of the actual represented calls. -/
def valid (path : Path) : Bool :=
  let (image, root) := sample path
  validImage 0 image && validValue image.length root && unique image root &&
    reads image.source.heap path root.source

/-- Every permitted caller meets the covered route's actual bounds. -/
structure Represents (borrows : List Bool) (path : Path) (image : HeapImage) (v : ImageValue) : Prop where
  complete : image.WellFormed
  root : v.WellFormed image.length
  fits : ∀ k, v = .tagged k → k < UInt32.size
  small : Small image
  unshared : ImageUnshared image (Runtime.ownedArguments borrows [v])
  read : reads image.source.heap path v.source = true

theorem witness (borrows : List Bool) {path} (ok : valid path = true) :
    Represents borrows path (sample path).1 (sample path).2 := by
  unfold valid at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨graph, arg⟩, free⟩, read⟩ := ok
  obtain ⟨formed, small⟩ := imageOk graph
  obtain ⟨wf, fits⟩ := valueOk arg
  refine ⟨formed, wf, fits, small, ?_, read⟩
  apply ImageUnshared.sublist _ (Runtime.ownedArguments_sublist borrows [(sample path).2])
  intro i lt
  exact of_decide_eq_true (List.all_eq_true.mp free i (List.mem_range.mpr lt))

/-- The final pointer can be placed in any initial memory. -/
noncomputable def inputs (i : Input) (path : Path) (ok : valid path = true) :
    Inputs Unit (ClightCall i.program i.treeRuntime) where
  Rep _ x := ∃ (image : HeapImage) (v : ImageValue) (initial : Memory.State),
    Represents (i.declaration.params.toList.map (·.borrow)) path image v ∧
    (image.target initial).1 = x.memory ∧
    [v.target (image.target initial).2] = x.arguments
  covers _ := by
    obtain ⟨initial, _⟩ := i.emptyInitialWorld
    exact ⟨⟨_, _, .stop⟩, _, _, initial, witness _ ok, rfl, rfl⟩

end CertiLean.EndToEnd.TagImage
