/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Info
import CertiLean.Tactic.Certify.OpenCalls.Address
import CertiLean.Tactic.Certify.OpenCalls.Scalars
import CertiLean.Tactic.Certify.OpenCalls.Tags

/-!
# A caller with an external word operation

The operation has no global row. Check the generated caller statement,
discharge its import for every unary word function and reject a second
declaration at the same name.
-/

namespace CertiLeanTest.ImportedCalls

open Lean CertiLean CertiLean.EndToEnd CertiLeanCertify
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls

/-- A declaration supplied by the linking context. -/
@[extern "word_call"] opaque onWord : UInt64 → UInt64

/-- The arithmetic in the caller must still be checked. -/
def afterWord (x : UInt64) : UInt64 := onWord x + 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.openCalls true in
certilean afterWord

/-- The lowering supplies both Boolean bodies in this caller. Only
the word operation needs a contract from the surrounding runtime. -/
def both (x : UInt64) (p q : Bool) : Bool :=
  strictAnd (strictOr p q) (onWord x == x)

set_option certified.openCalls true in
certilean both

open both.certified in
example (impl : imports.Index → Implementation) :
    (imports.entries impl).length = 1 ∧ imports.items.length = 3 := by
  exact ⟨rfl, rfl⟩

#assert_axioms both.certified.refines OpenCalls.Header.runs

open afterWord.certified in
/-- The caller proof names the same table in its implementation and source calls. -/
example (gives : Source.Model.ForeignAnswers) (origin : BlockAllocation)
    (impl : imports.Index → Implementation)
    (agree : imports.Agreement origin impl) (base : MpzGhost → Runtime.Interface)
    (installed : RouteRuntime input.program base (.tables gives) ([] ++ imports.entries impl))
    (value : Name → SourceValue) (typed : checkedFile.TypedCells value) (codes : Name → Value) :
    CountedStaticReachedRunsAt codes input.program
      (fun a heap => base (MpzGhost.withMalloc a heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection
      ((checkedFile.source (imports.table impl) value
        (Source.Model.primsAt checkedFile.smallTags).applyClosure gives).closeCallsAt
          checkedFile.globals checkedFile.declarations)
      (nonvoidEntries input.declaration.params.toList)
      (fun _ reserved a m => checkedFile.warm value reserved a m ∧ origin.Extends a)
      input.function input.declaration input.code :=
  afterWord.certified.refines gives origin impl agree base installed value typed codes

/-- An imported word operation followed by a bounds-checked array update. -/
def storeWord (xs : Array UInt64) (i : Nat) (x : UInt64) : Array UInt64 :=
  xs.set! i (onWord x)

set_option certified.openCalls true in
certilean storeWord

open storeWord.certified in
/-- The checked store has its own runtime contract and stays enabled
in the body alongside the imported operation. -/
example : Verified checkedFile input Tactic.Certify.OwnedCall.entries imports true ∧
    checkedFile.excluded = [] ∧ checkedFile.need.hasArrayCall .set = true :=
  ⟨verified, rfl, rfl⟩

/-- The ABI conversion commutes with any operation on unsigned 64-bit words. -/
def unary (item : OpenCalls.Import) (tag : item.scalar = some ``UInt64) (f : UInt64 → UInt64) :
    Scalars item where
  accepts xs := ∃ x, xs = [.uint64 x]
  eval xs := match xs with
    | [.uint64 x] => .uint64 (f x)
    | _ => .uint64 0
  words xs := match xs with
    | [.long x] => .long (f x)
    | _ => .long 0
  result := by
    rintro _ ⟨x, rfl⟩ ty h
    rw [tag] at h
    exact Eq.symm h
  commutes := by rintro _ ⟨x, rfl⟩; rfl

/-- No hypothesis about the caller or its answer is needed for the import. -/
example (f : UInt64 → UInt64) (a : BlockAllocation) :
    ∃ providers, afterWord.certified.imports.Agreement a providers ∧
      ∀ op x s, (providers op).step [.scalar (.uint64 x)] s s (.scalar (.uint64 (f x))) := by
  let i := afterWord.certified.imports
  have valid (op : i.Index) : (i.get op).scalar = some ``UInt64 := by
    have one : i.items.length = 1 := rfl
    obtain ⟨k, hk⟩ := op
    have : k = 0 := by omega
    subst k
    rfl
  let provider := fun op => unary (i.get op) (valid op) f
  refine ⟨fun op => (provider op).implementation, fun op _ => (provider op).agrees a, ?_⟩
  intro op x s
  obtain ⟨k, hk⟩ := op
  have one : afterWord.certified.imports.items.length = 1 := rfl
  have : k = 0 := by omega
  subst k
  exact ⟨rfl, [.uint64 x], ⟨x, rfl⟩, rfl, rfl⟩

/-- Distinct table slots cannot silently give the same source name two meanings. -/
example : available [address, address] = false := by decide

#assert_axioms afterWord.certified.refines CheckedTable.importCheck_sound
  CheckedTable.Refines.step Scalars.agrees observe_agrees

/-- Test two constructor tags, using the compiler's pointer shortcut. -/
def sameAppKind (a b : Expr) : Bool :=
  withPtrEq a b (fun _ => a.isApp == b.isApp) (by rintro rfl; simp)

set_option certified.openCalls true in
certilean sameAppKind

namespace sameAppKind

open certified

private abbrev appSlot : imports.Index := ⟨1, by decide⟩

/-- The type checks the name, C symbol, mask and prototype in the
actual generated list. -/
private def appQuery : Tags (imports.get appSlot) :=
  Tags.predicate ``Expr.isApp "l_Lean_Expr_isApp" (· == 5)

/-- The tag operation agrees with the Lean predicate on every constructor. -/
example (e : Expr) (s : Runtime.State) (v : SourceValue)
    (tag : Source.Model.objectTag? s v = some e.ctorIdx) :
    appQuery.implementation.step [v] s s (.scalar (.uint8 e.isApp.toUInt8)) := by
  refine ⟨rfl, v, _, rfl, tag, ?_⟩
  cases e <;> rfl

private noncomputable def provided (origin : BlockAllocation) : Assignment imports origin :=
  (Assignment.empty imports origin).insert appSlot (appQuery.agrees origin).provider

/-- Filling the tag slot leaves the address slot open. -/
example (origin : BlockAllocation) : (provided origin).get ⟨0, by decide⟩ = none := by
  unfold provided
  rw [Assignment.get_insert_of_ne _ (by decide)]
  rfl

/-- Only the other slot can still require a provider. -/
private theorem remaining (origin : BlockAllocation) (op : (provided origin).Missing) :
    imports.get op.1 = address := by
  obtain ⟨⟨i, bound⟩, missing⟩ := op
  change i < 2 at bound
  have ne : i ≠ 1 := by
    rintro rfl
    change some _ = none at missing
    cases missing
  have : i = 0 := by omega
  subst i
  rfl

/-- Specialize the actual caller to both providers. Its runtime still
has to implement their contracts. -/
example (gives : Source.Model.ForeignAnswers) (origin : BlockAllocation) (p : Address.Placement) :=
  refines gives origin _ ((provided origin).agreement (fun _ => observe p origin)
    (by
      intro op _
      rw [remaining]
      exact observe_agrees p origin))

#assert_axioms refines Assignment.agreement Tags.agrees Tags.read_of_related Tags.deterministic

end sameAppKind

end CertiLeanTest.ImportedCalls
