/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.EarlierDecision
import CertiLeanCertify.Claim

/-!
# Reads of scalar fields on the counted route

The counted route (`Tactic.Certify.CountedRoute`) takes reads of scalar fields (`sproj`) and of
`size_t` fields (`uproj`) when the switch `scalars` of its tie is on: the scalar fields of every
constructor object of the heap are then at its block (`ScalarHeapReady`).

* `levelAfter` reads a `UInt32` field, `posAfter` a `USize` field, each after a `cases` on another
  field;
* `dimmed` also builds a constructor with 5 scalar bytes and fills them;
* `advance` fills both a `size_t` field and a 64-bit scalar field.

Each has two claims at the reached memories. `refines_reached_complete` has no premise: it is from
the memories where every constructor object is placed together with all its scalar fields, which
have any values (`CompleteFrom`). `refines_reached` is from every reached memory, with the caller
premise `ScalarsFilled`, which the report names: every scalar field is set. `lean_alloc_ctor` leaves
an area of 8 bytes or more undefined, and a reached memory may have one that no setter has filled
yet. The constructor objects of the argument trees have the scalar fields zero, so these bodies have
no claim on them.

The route takes `bump`, which builds a constructor with 16 scalar bytes beside reads of scalar
fields. Without the switch no read passes the check, for every body and every profile.
-/

namespace CertiLeanTest.Certify.CountedScalars

open Lean
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- An object field and 5 scalar bytes. -/
structure Mark where
  names : List Nat
  level : UInt32
  strong : Bool

/-- Reads a `UInt32` field after a `cases` on another field. -/
def levelAfter (n : Nat) (s : Mark) : UInt32 :=
  match s.names with
  | [] => 0
  | m :: _ => if n < m then s.level else 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean levelAfter

example := (levelAfter.certified.refines : HeaderRouteModuleCallRefines
  { drops := false, closures := false, tags := true, scalars := true, arrays := false } _ _ _ _ _
    (asked := Contract.registry))

/-- At the reached memories the one premise is that every scalar field is set. -/
example (codes : Name → Concrete.Value) : ∃ runtime projectionIds model view,
    CountedStaticReachedRunsAt codes levelAfter.certified.program runtime projectionIds model view
      (ScalarsFilled fun _ _ _ => True) levelAfter.certified.function
      levelAfter.certified.declaration levelAfter.certified.code :=
  ⟨_, _, _, _, levelAfter.certified.refines_reached _ (.least _ _ _) codes⟩

/-- At the memories where every constructor object is placed with all its scalar fields there is
none. -/
example (codes : Name → Concrete.Value) : ∃ runtime projectionIds model view,
    CountedStaticReachedRunsAt codes levelAfter.certified.program runtime projectionIds model view
      (AtComplete levelAfter.certified.program codes fun _ _ _ => True)
      levelAfter.certified.function levelAfter.certified.declaration levelAfter.certified.code :=
  ⟨_, _, _, _, levelAfter.certified.refines_reached_complete _ (.least _ _ _) codes⟩

/-- Reads a scalar field and builds a constructor with scalar bytes. -/
def dimmed (n : Nat) (s : @& Mark) : Mark :=
  match s.names with
  | [] => { names := [n], level := s.level, strong := false }
  | _ :: ms => { names := ms, level := s.level, strong := s.strong }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dimmed

/-- An object field and a `size_t` field. -/
structure Cursor where
  items : List Nat
  pos : USize

/-- Reads a `size_t` field after a `cases` on another field. -/
def posAfter (n : Nat) (c : Cursor) : USize :=
  match c.items with
  | [] => 0
  | m :: _ => if n < m then c.pos else 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean posAfter

example := (posAfter.certified.refines : HeaderRouteModuleCallRefines
  { drops := false, closures := false, tags := true, scalars := true, arrays := false } _ _ _ _ _
    (asked := Contract.registry))

/-- Every value of a `size_t` field is in a reached memory: the store of `word` into the field of a
constructor object of a reached memory gives one, with `word` in the source object. -/
example {program : Concrete.CheckedProgram} {code : Name → Concrete.Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory stored : Concrete.Memory.State}
    (reached : ClosureEntryReached program code allocation state memory) {address : Nat}
    {object : CertiLean.Runtime.HeapObject} {fields : List CertiLean.Runtime.Value} {old : UInt64}
    (found : state.heap address = some object)
    (payload : object.payload = .constructor fields [old] []) (word : UInt64)
    (inRange : 8 + 8 * fields.length < 2 ^ 64)
    (written : memory.store .int64 (allocation.embedding address)
      (Int.ofNat (8 + 8 * fields.length)) (.long word) = some stored) :
    ClosureEntryReached program code allocation
      (state.replaceObject address { object with payload := .constructor fields [word] [] })
      stored :=
  reached.setScalar (.intro found payload rfl rfl (Nat.le_refl _) inRange written)

/-- A constructor with full words in both parts of its scalar area. -/
structure Position where
  names : List Nat
  pos : USize
  hash : UInt64

/-- Read both fields of the borrowed object and initialize the fresh result in each arm. -/
def advance (n : Nat) (s : @& Position) : Position :=
  match s.names with
  | [] => { names := [n], pos := s.pos, hash := s.hash }
  | _ :: ms => { names := ms, pos := s.pos, hash := s.hash }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean advance

/-! ## The report -/

run_meta do
  let env ← getEnv
  for function in [``levelAfter, ``dimmed, ``posAfter, ``advance] do
    let refines := function ++ `certified.refines
    let filled := refines.appendAfter "_reached"
    let complete := filled.appendAfter "_complete"
    -- The report reads the claim at the complete memories and lists the other one beside it.
    let added := #[refines, filled, complete]
    unless CertiLeanCertify.claimTheorem env refines added == complete do
      throwError "{function}: {CertiLeanCertify.claimTheorem env refines added}"
    unless CertiLeanCertify.claimFilled? refines added == some filled do
      throwError "{function} lists no {filled}"
    for (claim, stated, memories) in [(filled, #[CertiLeanCertify.scalarsPremise],
        "ClosureStaticReached"), (complete, #[], "CompleteFrom")] do
      let ((premises?, _), reached?) := CertiLeanCertify.claimReportWithReached env claim
      unless premises? == some stated do throwError "{claim}: {premises?}"
      unless reached?.map (·.predicate) == some memories do
        throwError "{claim}: {reached?.map (·.predicate)}"
      -- At any other memory: the parts of the tie, with the scalar fields among them.
      let others := (reached?.map (·.others)).getD #[]
      unless others.contains CertiLeanCertify.scalarsPremise do throwError "{claim}: {others}"
    if env.contains (function ++ `certified.refines_trees) then
      throwError "{function} has a claim on argument trees"

/-! ## Reuse and scalar reads -/

/-- An object field and 16 scalar bytes. -/
structure Two where
  names : List Nat
  a : UInt64
  b : UInt64

/-- Builds a constructor with 16 scalar bytes beside reads of scalar fields. -/
def bump (n : Nat) (t : Two) : Two :=
  match t.names with
  | [] => t
  | m :: ms => if n < m then { names := ms, a := t.a, b := t.b } else t

/-- What the counted route says of `f` before the kernel sees its bodies: the reason of a rejection,
or that it takes the module. -/
def candidateText (f : Name) : Elab.Term.TermElabM Unit := do
  match ← (CertiLean.Tactic.Certify.recordDeclaration f).run with
  | .error rejection => logInfo m!"{rejection.phase}: {rejection.reason}"
  | .ok recording =>
      match evaluate Config.lp64InlineClosure recording with
      | .error _ => logInfo m!"no evaluation of {f}"
      | .ok evaluation =>
          match CertiLean.Tactic.Certify.CountedRoute.candidate f recording evaluation with
          | .ok _ => logInfo m!"{f} is a candidate"
          | .error reason => logInfo m!"{reason}"

/- Earlier candidate output
info: the counted route has no case for a constructor with a `size_t` field or more than 7 scalar
bytes beside reads of scalar fields, in CertiLeanTest.Certify.CountedScalars.bump:
let reuseFailAlloc.14 := CertiLeanTest.Certify.CountedScalars.Two.mk tail.7
-/
/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment
casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors:
cases on _uniq.3 : tobj: the discriminant has the type tobj in the emitter context, not UInt8
  line: join point resetjp.9 is not a let, a cases block, an inc, a dec, a scalar set, a return or
  unreachable
-/
#guard_msgs (whitespace := lax) in
certilean_before_passes bump

/-- info: CertiLeanTest.Certify.CountedScalars.bump is a candidate -/
#guard_msgs (whitespace := lax) in
#eval candidateText ``bump

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bump

/-! ## A constructor initialized at a join point -/

/-- The fallback allocation in the reuse test jumps to a common setter. -/
def tick (t : Two) : Two :=
  { names := 1 :: t.names, a := t.a + 1, b := t.b + 2 }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tick

/-- When reuse fails the fresh arm copies `hash` and jumps to the shared
`size_t` store. Both writes are necessary for a complete scalar readback. -/
def move (s : Position) (p : USize) : Position :=
  { s with pos := s.pos + p }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean move

/-- In the opposite direction the fresh arm supplies the `size_t` field. -/
def rehash (s : Position) (h : UInt64) : Position :=
  { s with hash := h }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean rehash

/-- A split initialization still gives the full claim at complete memories. -/
example (codes : Name → Concrete.Value) : ∃ runtime projectionIds model view,
    CountedStaticReachedRunsAt codes rehash.certified.program runtime projectionIds model view
      (AtComplete rehash.certified.program codes fun _ _ _ => True)
      rehash.certified.function rehash.certified.declaration rehash.certified.code :=
  ⟨_, _, _, _, rehash.certified.refines_reached_complete _ (.least _ _ _) codes⟩

/-- One wide constructor with one object field and two words of scalar data. -/
private def fresh (target arg : FVarId) : Code .impure :=
  let shape : CtorInfo := ⟨``Two.mk, 0, 1, 0, 16⟩
  .let ⟨⟨`x⟩, `x, ImpureType.object, .ctor shape #[.fvar ⟨`names⟩]⟩
    (.jmp target #[.fvar arg])

/-- The join sets the first word. The second store is supplied by the test. -/
private def fill (next : Code .impure) : FunDecl .impure :=
  .mk ⟨`j⟩ `j #[⟨⟨`p⟩, `p, ImpureType.object, false⟩] ImpureType.object
    (.sset ⟨`p⟩ 1 0 ⟨`a⟩ ImpureType.uint64 next)

private def both : FunDecl .impure :=
  fill (.sset ⟨`p⟩ 1 8 ⟨`b⟩ ImpureType.uint64 (.return ⟨`p⟩))

example : RouteWitness.joinFill? both (fresh ⟨`j⟩ ⟨`x⟩) = some (.return ⟨`p⟩) := by rfl

example : RouteWitness.joinFill? both (fresh ⟨`other⟩ ⟨`x⟩) = none := by rfl

example : RouteWitness.joinFill? both (fresh ⟨`j⟩ ⟨`other⟩) = none := by rfl

example : RouteWitness.joinFill? (fill (.return ⟨`p⟩)) (fresh ⟨`j⟩ ⟨`x⟩) = none := by rfl

example : RouteWitness.joinFill?
    (fill (.sset ⟨`q⟩ 1 8 ⟨`b⟩ ImpureType.uint64 (.return ⟨`p⟩))) (fresh ⟨`j⟩ ⟨`x⟩) =
      none := by rfl

/-- Initialize a single word of the new object and jump to the shared setter. -/
private def partialWrite (x : FVarId) (offset : Nat) : Code .impure :=
  let shape : CtorInfo := ⟨``Two.mk, 0, 1, 0, 16⟩
  .let ⟨⟨`x⟩, `x, ImpureType.object, .ctor shape #[.fvar ⟨`names⟩]⟩
    (.sset x 1 offset ⟨`b⟩ ImpureType.uint64 (.jmp ⟨`j⟩ #[.fvar ⟨`x⟩]))

example : RouteWitness.joinFill? (fill (.return ⟨`p⟩)) (partialWrite ⟨`x⟩ 8) =
    some (.return ⟨`p⟩) := by rfl

/-- Repeating the first write, or writing the second word on a different
object, cannot establish that the second word has been initialized. -/
example : RouteWitness.joinFill? (fill (.return ⟨`p⟩)) (partialWrite ⟨`x⟩ 0) = none := by rfl

example : RouteWitness.joinFill? (fill (.return ⟨`p⟩)) (partialWrite ⟨`q⟩ 8) = none := by rfl

/-! ## Reading heap boxes during allocation -/

/-- Two unboxes interleaved with a `size_t` store and a packed word store.
Both fields come from the borrowed pair. -/
def fromWords (names : List Nat) (words : @& (USize × UInt64)) : Position :=
  ⟨names, words.1, words.2⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fromWords

/-- The compiler drops the owned hash box between its unbox and the store. -/
def fromHash (names : List Nat) (hash : Option UInt64) : Option Position :=
  match hash with
  | some value => some ⟨names, 3, value⟩
  | none => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fromHash

/-- Enough scalar payload to distinguish this record from a box even in
the absence of object fields. -/
structure Point where
  x : Float
  y : Float

def fromPair (p : Float × Float) : Point := ⟨p.1, p.2⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fromPair

#assert_axioms fromWords.certified.refines_reached_complete
  fromHash.certified.refines_reached_complete fromPair.certified.refines_reached_complete

section Switch

variable {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers}
  {runtimeHeader : CertiLean.EmitC.Program.HeaderBoundary}
  {primitives : CertiLean.Runtime.Primitives}
  (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
  (callee : JoinedCallee program runtime) (drops closures : Bool)
  {declaration : LetDecl .impure} {next : Code .impure}

/-- Without the switch no read of a scalar field passes the check. -/
example {n k : Nat} {object : FVarId} (read : declaration.value = .sproj n k object) :
    RouteWitness.plainCheck profile callee drops false closures (.let declaration next) =
      false := by
  simp [RouteWitness.plainCheck, read]

/-- Without the switch no read of a `size_t` field passes the check. -/
example {n : Nat} {object : FVarId} (read : declaration.value = .uproj n object) :
    RouteWitness.plainCheck profile callee drops false closures (.let declaration next) =
      false := by
  simp [RouteWitness.plainCheck, read]

/-- At the switch the single-node check rejects every constructor
with a `size_t` field or more than 7 scalar bytes. -/
example {info : CtorInfo} {arguments : Array (Arg .impure)} {excluded : List Name}
    {checked : List (Decl .impure)} (value : declaration.value = .ctor info arguments)
    (wide : info.usize ≠ 0 ∨ 8 ≤ info.ssize) :
    RouteWitness.letCheck callee true closures excluded checked declaration next = false := by
  have : RouteWitness.smallCheck (.ctor info arguments) = false := by
    rcases wide with wide | wide <;> simp [RouteWitness.smallCheck, wide] <;> omega
  simp [RouteWitness.letCheck, value, this]

end Switch

end CertiLeanTest.Certify.CountedScalars
