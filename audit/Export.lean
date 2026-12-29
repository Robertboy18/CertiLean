/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import all Lean.Data.Json.Basic
import all Init.System.IO
import all Init.System.ST
import all Init.Control.State
import all Init.Control.Reader
import all LeanExport.Basic
import all LeanExport.Parse

import CertiLean.Tactic.Axioms

/-!
# Lean 4.37 proof export

Run `lake env lean audit/Export.lean`. These equations use the installed
writer and reader. The writer's index allocation includes recursive output
and IO failure. The reader theorem starts at a successfully decoded JSON line.
The partial recursion of `dumpConstant` and the byte stream are outside it.
-/

namespace CertiLean.Export
open Lean LeanExport.Parse

/-- The theorem payload in Lean 4.37. Indices are arbitrary, as are the
lengths of the universe parameter and mutual declaration arrays. -/
def record (n t v : Nat) (params group : Array Json) : Std.TreeMap.Raw String Json :=
  Std.TreeMap.Raw.ofList [("name", (n : Json)), ("levelParams", .arr params), ("type", (t : Json)),
    ("value", (v : Json)), ("all", .arr group)]

/-- Even with metadata export enabled, the installed reader reconstructs
an empty metadata map. Exact expression equality would be too strong. -/
theorem metadata (kv : KVMap) (i : Nat) :
    parseExprMdata (.mkObj [("data", kv.toJson), ("expr", i)]) =
      (do return .mdata {} (← getExpr i)) := by
  rfl

/-- Each binder annotation survives the writer and reader unchanged. -/
theorem binder (b : BinderInfo) :
    (match b.toJson with
    | .str s => parseBinderInfo s
    | _ => fail "not a string") = pure b := by
  cases b <;> rfl

section
variable {α : Type} [Hashable α] [BEq α] (x : α) (key : String)
    (table : LeanExport.State → Std.HashMap α Nat)
    (set : LeanExport.State → Std.HashMap α Nat → LeanExport.State)
    (children : LeanExport.M Json) (ctx : LeanExport.Context) (s : LeanExport.State)

private theorem readTable (k : Std.HashMap α Nat → LeanExport.M Nat) :
    ((table <$> get) >>= k : LeanExport.M Nat) ctx s = k (table s) ctx s := by rfl

/-- An existing index short-circuits the writer, including its recursive
calls and output. The whole state and the IO action are unchanged. -/
theorem cacheHit (i : Nat) (hit : (table s)[x]? = some i) :
    LeanExport.getIdx x key table set children ctx s = (pure (i, s) : IO _) := by
  unfold LeanExport.getIdx
  rw [readTable]
  simp only [hit]
  rfl

/-- A new index is allocated *after* exporting the children. Both the
printed index and the one saved in the table use the updated size. -/
theorem cacheMiss (miss : (table s)[x]? = none) :
    LeanExport.getIdx x key table set children ctx s = (do
      let (payload, next) ← children ctx s
      let idx := (table next).size
      IO.println (payload.setObjVal! key idx).compress
      return (idx, set next ((table next).insert x idx))) := by
  unfold LeanExport.getIdx
  rw [readTable]
  simp only [miss]
  have bindChildren (k : Json → LeanExport.M Nat) :
      (children >>= k) ctx s = (do
        let (payload, next) ← children ctx s
        k payload ctx next) := by rfl
  rw [bindChildren]
  apply congrArg (Bind.bind (children ctx s))
  funext p
  rcases p with ⟨payload, next⟩
  dsimp only
  rw [readTable]
  have write (act : IO Unit) (k : Unit → LeanExport.M Nat) :
      (liftM act >>= k) ctx next = (act >>= fun u => k u ctx next) := by
    change ((act >>= fun u => pure (u, next)) >>= fun p => k p.1 ctx p.2) = _
    have runBind {A B : Type} (a : IO A) (b : A → IO B) (w : ST.Internal.Void IO.RealWorld) :
        (a >>= b) w = match a w with
          | .ok v s => b v s
          | .error e s => .error e s := by
      change EST.bind a b w = _
      unfold EST.bind
      cases a w <;> rfl
    funext w
    simp only [runBind]
    cases act w <;> rfl
  rw [write]
  rfl

end

/-- The line dispatcher routes a decoded theorem to the theorem reader. -/
theorem dispatch (line : String) (data : Std.TreeMap.Raw String Json)
    (h : Json.parse line = .ok (.mkObj [("thm", .obj data)])) :
    parseItem line = parseThmInfo data := by
  unfold parseItem parseJsonObj
  rw [h]
  simp only [Json.mkObj]
  rfl

/-- A theorem line looks up its type and proof in their respective slots
and registers the resulting declaration through Lean's duplicate check. -/
theorem readTheorem (line : String) (n t v : Nat) (params group : Array Json)
    (h : Json.parse line = .ok (.mkObj [("thm", .obj (record n t v params group))])) :
    parseItem line = (do
      let name ← getName n
      let levelParams ← getNameList params
      let type ← getExpr t
      let value ← getExpr v
      let all ← getNameList group
      addConst name (.thmInfo { name, levelParams, type, value, all })) := by
  rw [dispatch line _ h]
  rfl

#assert_axioms cacheMiss cacheHit readTheorem binder metadata

end CertiLean.Export
