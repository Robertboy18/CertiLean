/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-! # Heap and tagged unboxes in counted calls -/

namespace CertiLeanTest.Certify.CountedUnbox

open Lean Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The same pair holds a heap box and a tagged word. -/
def choose (p : UInt64 × Bool) (fallback : UInt64) := if p.2 then p.1 else fallback

def word (xs : List USize) : USize := match xs with | [] => 0 | x :: _ => x
def double (f : Nat → Float) (a : Nat) := f a
def single (f : Nat → Float32) (a : Nat) := f a

/-- The shift and xor each unbox the result of one application. -/
def foldWord (f : Nat → UInt64) (n : Nat) : UInt64 :=
  let w := f n
  w ^^^ (w >>> 32)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean foldWord

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean choose

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean word

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean double

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean single

example := (foldWord.certified.refines : ∀ gives, HeaderRouteClosuresModuleCallRefines
  { drops := true, closures := true, tags := false, scalars := true, arrays := false }
  _ _ _ _ _ _ _ _ _ _ _ _ (.tables gives))

example := (choose.certified.refines : ∀ gives, HeaderRouteModuleCallRefines
  { drops := false, closures := false, tags := true, scalars := true, arrays := false } _ _ _ _ _ (.tables gives))

example := (word.certified.refines : ∀ gives, HeaderRouteModuleCallRefines
  { drops := false, closures := false, tags := true, scalars := true, arrays := false } _ _ _ _ _ (.tables gives))

/-- A heap read needs both scalar memory and the contracts, even at an otherwise full profile. -/
example {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : CertiLean.EmitC.ProjectionHeaderClight.Identifiers}
    {header : CertiLean.EmitC.Program.HeaderBoundary} {primitives : CertiLean.Runtime.Primitives}
    (profile : RouteProfile program runtime ids header primitives)
    (callee : JoinedCallee program runtime) (drops scalars closures : Bool)
    {decl : LetDecl .impure} {next : Code .impure} {x : FVarId}
    {type : CertiLean.EmitC.Correspondence.ScalarBoxingType}
    (read : decl.value = .unbox x) (typed : decl.type = type.expr)
    (heap : taggedBoxType? type.expr = false)
    (missing : scalars = false ∨ profile.objectUnboxes = none) :
    RouteWitness.plainCheck profile callee drops scalars closures (.let decl next) = false := by
  have small : ScalarUnbox.check type.expr = false := by
    cases type <;> first | contradiction | rfl
  rcases missing with off | off <;> simp [RouteWitness.plainCheck, read, typed, small, off]

#assert_axioms CertiLean.EndToEnd.Closing.Input.unboxMembers objectUnbox_mem_routeTableEntries
  RouteBodyReady.map RouteBodyReady.recursive RouteWitness.plainCheck_sound RouteWitness.check_sound

end CertiLeanTest.Certify.CountedUnbox
