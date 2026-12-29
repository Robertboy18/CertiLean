import Lean.Data.PersistentHashMap
import CertiLean.Tactic.Certify.Certify

/-!
# Source equality and a compiled replacement

Run `lake env lean audit/NewEntries.lean` to compare the public operation
with its defining expression. See leanprover/lean4#17597. Keep this outside
the default build so a future compiler fix can change the observed pair.
-/

namespace CertiLean.Toolchain.NewEntries

open Lean

/-- A call through the public API, with both arguments sharing the map. -/
def count {α : Type} [BEq α] [Hashable α] (m : PersistentHashMap α Nat) :=
  m.foldlNewEntries (fun n _ _ => n + 1) m 0

/-- The same computation written using only the defining fold. -/
def byDefinition {α : Type} [BEq α] [Hashable α] (m : PersistentHashMap α Nat) :=
  m.foldl (init := 0) fun n key _ => if m.contains key then n else n + 1

/-- Source equality requires no reflexivity law for the key comparison. -/
theorem agree {α : Type} [BEq α] [Hashable α] (m : PersistentHashMap α Nat) :
    count m = byDefinition m := rfl

#print axioms agree

private inductive Key where | only
private instance : BEq Key := ⟨fun _ _ => false⟩
private instance : Hashable Key := ⟨fun _ => 0⟩

-- Compare both compiled results on a map constructed through the public API.
#eval show Nat × Nat from
  let m : PersistentHashMap Key Nat := PersistentHashMap.empty.insert .only 4
  (count m, byDefinition m)

-- The compiled replacement needs its own source agreement proof.
/--
error: certilean: R (record): implemented_by _private.Lean.Data.PersistentHashMap.0.Lean.PersistentHashMap.foldlNewEntriesUnsafe: Lean's compiler emits no code for Lean.PersistentHashMap.foldlNewEntries and runs the code of _private.Lean.Data.PersistentHashMap.0.Lean.PersistentHashMap.foldlNewEntriesUnsafe at each of its calls
-/
#guard_msgs in
certilean Lean.PersistentHashMap.foldlNewEntries

end CertiLean.Toolchain.NewEntries
