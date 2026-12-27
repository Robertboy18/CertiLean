/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EmitC.Direct.Basic
public import CertiLean.EmitC.NumberTrie

/-!
# A structural fold for emitted labels

The two lists contain the labels in the basic block and its deferred
join points, respectively. The proof in `Ready.Labels` identifies both
with the emitter's original inventories for every direct context.
-/

@[expose] public section

namespace CertiLean.EmitC.GeneratedLabelReadiness

open Lean Lean.Compiler.LCNF

/-- Compute the basic-block labels and the labels of its deferred joins in
one walk. A join contributes its own label followed by both parts of its
body, then the remaining suffix. A self tail call ends in a return,
so its continuation adds no labels in any context. -/
noncomputable def inventory :
    Code .impure → List String × List String :=
  Code.rec (pu := .impure)
    (motive_1 := fun _ => List String)
    (motive_2 := fun _ => List String)
    (motive_3 := fun _ => List String)
    (motive_4 := fun _ => List String × List String)
    (motive_5 := fun _ => List String)
    (motive_6 := fun _ => List String)
    -- Alternatives and join bodies contribute both lists.
    (fun _ _ _ _ a => a.1 ++ a.2)
    (fun _ _ _ a => a.1 ++ a.2)
    (fun _ a => a.1 ++ a.2)
    (fun _ name _ _ _ a => Direct.binderName name :: (a.1 ++ a.2))
    (fun _ _ _ _ names => names)
    -- Lets and heap operations inherit the continuation.
    (fun _ _ a => a)
    (fun _ _ _ _ a => a)
    (fun _ _ body a => (a.1, body ++ a.2))
    (fun _ _ => ([], []))
    (fun _ names => (names, []))
    (fun _ => ([], []))
    (fun _ => ([], []))
    (fun _ _ _ _ _ a => a)
    (fun _ _ _ _ _ a => a)
    (fun _ _ _ _ _ _ _ a => a)
    (fun _ _ _ _ a => a)
    (fun _ _ _ _ _ _ a => a)
    (fun _ _ _ _ _ _ _ a => a)
    (fun _ _ _ a => a)
    -- Walk the array of alternatives and its underlying list.
    (fun _ a => a)
    []
    (fun _ _ head tail => head ++ tail)

/-- The UTF-8 integer encodes every byte and the length. Distinct label
names therefore have distinct numbers and conversely. -/
theorem number_nodup (xs : List String) :
    (xs.map (fun s => Utf8.number (Utf8.bytes s))).Nodup ↔ xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map,
      Utf8.number_inj, Utf8.bytes_inj, ih]
    simp

end CertiLean.EmitC.GeneratedLabelReadiness
