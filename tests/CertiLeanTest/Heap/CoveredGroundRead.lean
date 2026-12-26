/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# The covered route after reads of ground statics

`nameIf` reads the constant `names`, which the module initializer computes, projects its first
component, takes a reference to it and passes it with an owned string to `keepIf`, which owns both:
certify takes it by the covered route after reads (`CoveredReadRoute`), whose claim
`CoveredEntryRefinesWarmFrom` holds for every value of the constant at its global. `greetIf` passes
the constant `greeting` itself to `keepIf` after a persistent increment, so its read stays borrowed
for the covered check: certify takes it by the owned reads of the route (`checkPersistentReads`),
whose claim `ReadCallRefines true` holds at every closed call from a source state where the value of
the constant is persistent. `pickFlag` passes a string literal, a ground static, to a call that
borrows it, whose `cases` is on a flag: certify takes it by the owned reads too. So does
`pickBigX`, which passes a big integer literal, a closed term that the body reads from its once
cell, to such a call: the claim `ReadCallRefines true` holds from every source state where the
value of the once cell is persistent too. The earlier passes reject `pickHello`, `pickName`
and `pickBig`, whose callees branch on a field of a borrowed parameter, and `chooseFlags`, which
branches on a read. The full search certifies all four.
-/

namespace CertiLeanTest.Heap.CoveredGroundRead

/-- The second component of a pair, or `a` when the first is empty; not inlined. -/
@[noinline]
def pickS (a : String) (p : List Nat × String) : String := match p.1 with
  | [] => a
  | _ => p.2

/-- Calls `pickS` on a string literal and its owned argument, then releases it. -/
@[export certilean_test_pick_hello]
def pickHello (p : List Nat × String) : String := pickS "hello" p

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLeanTest.Heap.CoveredGroundRead.pickHello (witness read (hole), without node checks): let
_x.8 := CertiLeanTest.Heap.CoveredGroundRead.pickS _uniq.7 p.6; the search has no case for this
node, and the search with node checks leaves a hole at it or above it, so certify stops before the
kernel evaluation
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean_before_passes pickHello

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickHello

/-- The second component of a pair, or `a` when the first is empty; not inlined. -/
@[noinline]
def pick (a : Int) (p : List Nat × Int) : Int := match p.1 with
  | [] => a
  | _ => p.2

/-- Calls `pick` on a big integer literal, a closed term, and its owned argument. -/
@[export certilean_test_pick_big]
def pickBig (p : List Nat × Int) : Int := pick 100000000000000000000 p

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLeanTest.Heap.CoveredGroundRead.pickBig (witness read (hole), without node checks): let _x.10
:= CertiLeanTest.Heap.CoveredGroundRead.pick _uniq.9 p.8; the search has no case for this node,
and the search with node checks leaves a hole at it or above it, so certify stops before the kernel
evaluation
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean_before_passes pickBig

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickBig

/-- A list constant whose value the module initializer computes. -/
initialize flags : List Nat ← pure [1, 2]

/-- A component of an owned pair, chosen by the constant `flags`. -/
@[export certilean_test_choose_flags]
def chooseFlags (p : String × String) : String := match flags with
  | [] => p.1
  | _ => p.2

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLeanTest.Heap.CoveredGroundRead.chooseFlags (witness hole): let _x.11 :=
CertiLeanTest.Heap.CoveredGroundRead.flags; the residual
CertiLeanTest.Heap.CoveredGroundRead.chooseFlags.certified.residual is open: ∀ (hole :
Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ chooseFlags.certified.holes →
CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady
chooseFlags.certified.input.programCertificate chooseFlags.certified.program
(CertiLean.EndToEnd.dispatcher chooseFlags.certified.program) CertiLean.EndToEnd.dispatcherIds
[chooseFlags.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply
(CertiLean.GlobalInfo.ofDecls [chooseFlags.certified.declaration]))
chooseFlags.certified.input.functions (chooseFlags.certified.ready.callee chooseFlags.certified.program
(CertiLean.EndToEnd.dispatcher chooseFlags.certified.program)) hole
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean_before_passes chooseFlags

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean chooseFlags

/-- A pair constant whose value the module initializer computes. -/
initialize names : String × String ← pure ("left", "right")

/-- The first component of the constant `names` passed to a call that borrows it. -/
@[export certilean_test_pick_name]
def pickName (p : List Nat × String) : String := pickS names.1 p

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLeanTest.Heap.CoveredGroundRead.pickName (witness read (value (hole)), without node checks):
let _x.16 := CertiLeanTest.Heap.CoveredGroundRead.pickS _uniq.15 p.13; the search has no case for
this node, and the search with node checks leaves a hole at it or above it, so certify stops before
the kernel evaluation
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean_before_passes pickName

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickName

/-- One of two owned strings, chosen by a flag. -/
@[noinline, export certilean_test_keep_if]
def keepIf (c : Bool) (a b : String) : String := if c then a else b

/-- The first component of the constant `names` or an owned string, chosen by a flag. -/
@[export certilean_test_name_if]
def nameIf (c : Bool) (p : String) : String := keepIf c names.1 p

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean nameIf

/-- A string constant whose value the module initializer computes. -/
initialize greeting : String ← pure "hello"

/-- The constant `greeting` or an owned string, chosen by a flag. -/
@[export certilean_test_greet_if]
def greetIf (c : Bool) (p : String) : String := keepIf c greeting p

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean greetIf

/-- The second component of a pair, or `a` when the flag is set; borrows both. -/
@[noinline]
def pickT (c : Bool) (a : String) (p : String × String) : String := if c then a else p.2

/-- Passes a string literal to `pickT`, which borrows it. -/
@[export certilean_test_pick_flag]
def pickFlag (c : Bool) (p : String × String) : String := pickT c "hello" p

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean pickFlag

/-- The second component of a pair, or `a` when the flag is set; not inlined. -/
@[noinline]
def pickI (c : Bool) (a : Int) (p : String × Int) : Int := if c then a else p.2

/-- Passes a big integer literal, a closed term read from its once cell, to `pickI`. -/
@[export certilean_test_pick_big_x]
def pickBigX (c : Bool) (p : String × Int) : Int := pickI c 100000000000000000000 p

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean pickBigX

-- Pin the full claim and its small-tag check, including which calls read a once cell and which claims
-- are over the runtime without contracts for numbers.
local macro "checkGroundRead " f:ident cells:term:max asked:term:max : command => do
  let proof := Lean.mkIdent (f.getId ++ `certified.refines)
  `(example := fun value typed => ($proof value typed :
    CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines
      { drops := true, closures := false, tags := true, scalars := false, arrays := false }
      _ _ _ $cells value _ _ _ _ .none true $asked))

checkGroundRead pickHello [] []
checkGroundRead pickBig pickBig.certified.cells []
checkGroundRead chooseFlags [] []
checkGroundRead pickName [] []

-- `nameIf` has the claim of borrowed reads, `greetIf`, `pickFlag` and `pickBigX` the one of owned
-- reads.
run_meta do
  let states (theorem_ claim : Lean.Name) : Lean.MetaM Bool := do
    return ((← Lean.getConstInfo theorem_).type.find? (·.isConstOf claim)).isSome
  unless ← states ``nameIf.certified.refines
      ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredEntryRefinesWarmFrom do
    throwError "nameIf.certified.refines is not stated in CoveredEntryRefinesWarmFrom"
  unless ← states ``greetIf.certified.refines
      ``CertiLean.CompCert.V318.Concrete.Runtime.ReadCallRefines do
    throwError "greetIf.certified.refines is not stated in ReadCallRefines"
  unless ← states ``pickFlag.certified.refines
      ``CertiLean.CompCert.V318.Concrete.Runtime.ReadCallRefines do
    throwError "pickFlag.certified.refines is not stated in ReadCallRefines"
  unless ← states ``pickBigX.certified.refines
      ``CertiLean.CompCert.V318.Concrete.Runtime.ReadCallRefines do
    throwError "pickBigX.certified.refines is not stated in ReadCallRefines"

end CertiLeanTest.Heap.CoveredGroundRead
