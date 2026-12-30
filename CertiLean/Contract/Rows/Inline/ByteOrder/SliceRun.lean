/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteOrder.Slice

/-!
# Discharging the string-slice contracts

The Clight comparison of the two windows implements the existing
external rules of all three wrappers. The derived body claims thus
require no comparison contract from the surrounding runtime.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteOrder.Slice

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (stringObjectRep)
open ObjectBody (object)

local notation "cName" => LP64ClightContext.sourceIdentifier

variable {p : CheckedProgram} {rt : Runtime.Interface}
    {m : Memory.State} {a b : Block} {x y : _root_.String} {i j n : Nat} {q : Reply}

theorem reads (within : (code q).In p) (first : m.validBlock a) (second : m.validBlock b)
    (hx : stringObjectRep.holds m x (.pointer a Offset.zero))
    (hy : stringObjectRep.holds m y (.pointer b Offset.zero))
    (hi : i < Source.Model.bound) (hj : j < Source.Model.bound) (hn : n < Source.Model.bound)
    (lx : i + n ≤ x.utf8ByteSize) (ly : j + n ≤ y.utf8ByteSize) :
    Reads p rt m (code q).function (args a b i j n)
      (.int (q.encode (compare (part x i n) (part y j n)))) := by
  have typed : ∀ par ∈ params, ByValueType par.2 := by
    intro par mem
    simp only [params, parameters, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> constructor
  have len : ∀ t, HasValue p rt m (reader a b i j n) t count (.long (UInt64.ofNat n)) :=
    fun _ => unbox hn (.named rfl)
  rw [← ByteArray.compare_data_data, Array.compare_eq_compare_toList]
  exact q.reads (by decide +kernel) typed rfl
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩
    (input (id := cName "a1") (pos := cName "lstart") within first hx hi lx
      (fun _ => .named rfl) (fun _ => .named rfl) len)
    (input (id := cName "a2") (pos := cName "rstart") within second hy hj ly
      (fun _ => .named rfl) (fun _ => .named rfl) len)

def entry (q : Reply) : Contract.Entry := Contract.stringMemcmpEntry (symbol q) q.encode

theorem meets {ghost : MpzGhost} (within : (code q).In p) :
    Meets Live [0, 1] p rt ghost (code q).function (entry q) := by
  rintro _ memory _ _ valid _ _ ⟨_, _, text, text', i, j, n, rfl, holds, holds',
    hi, hj, hn, lx, ly, rfl, rfl⟩
  obtain ⟨a, rfl, _⟩ := id holds
  obtain ⟨b, rfl, _⟩ := id holds'
  exact (reads within (valid 0 (.head _) a _ rfl).1 (valid 1 (.tail _ (.head _)) b _ rfl).1
    holds holds' hi hj hn lx ly).meets

end CertiLean.Tactic.Header.Inline.ByteOrder.Slice
