/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Built.Inline
public import CertiLean.Contract.Rows.Inline.ByteHash.Bytes
public import CertiLean.Contract.Rows.Inline.ExprCache.Projection

/-!
# Constructor scalars and byte-array pointers on caller graphs

Construction stores every constructor scalar area. It also stores the
capacity of a byte array even when no element is live. In particular,
the data pointer used for the first loop comparison in the hash
function is at least a one-past pointer in that case.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

instance ExprCache.onGraphs : OnGraphs ExprCache.tie Untied where
  ghost := fun _ => exists_untied
  tied := fun _ held _ _ a o found => (held.objects a o found).scalars rfl

instance ByteHash.onGraphs : OnGraphs ByteHash.arrays Untied where
  ghost := fun _ => exists_untied
  tied := fun graph held scalars _ => by
    refine ⟨scalars_of_held .byte held, ?_⟩
    intro a o found n c payload
    have plain := graph.plain (fun _ _ => nofun) a o found
    rw [CertiLean.Runtime.HeapObject.Plain, payload] at plain
    have storage := scalars a o found (fun _ => plain.1) 1 n c [] payload
    exact ByteHash.emptyEnd.of_capacity storage.capacity n c payload

end CertiLean.Tactic.Header.Inline
