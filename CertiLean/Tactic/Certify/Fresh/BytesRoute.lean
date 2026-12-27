/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Fresh.Bytes

/-! # What the tie of the counted route has for the calls that return a text or its bytes -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.RouteTie

open Lean CertiLean.EmitC
open CertiLean.Source.Model (FreshBytesOp)
open CertiLean.Tactic.Certify.FreshBytes

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {base : BlockAllocation}

def hasFreshBytes (need : RouteConfig) : FreshBytesOp → Bool
  | .decimal => true
  | .chars => need.drops
  | .encode => need.drops && need.arrays
  | .decode => need.drops && need.bytes

/-- The decimal case needs no input tie. The constructor fields for a list
already belong to the state relation. Only the conversions read scalar objects. -/
theorem freshBytesLaws {op : FreshBytesOp} (framed : ghost.Framed)
    (on : hasFreshBytes need op = true) (used : op = .encode → strings) :
    Laws op (RouteTie need code strings ghost.headed base) where
  releases := fun ne => releasesObjects framed (by
    cases op <;> simp_all [hasFreshBytes])
  strings := by
    rintro rfl _ _ _ held
    exact ((held.reads (Bool.and_eq_true_iff.mp on).2).2 (used rfl)).1
  bytes := by
    rintro rfl _ _ _ held
    exact held.byteArrays (Bool.and_eq_true_iff.mp on).2

end CertiLean.CompCert.V318.Concrete.Runtime.RouteTie
