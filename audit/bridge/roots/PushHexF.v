(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacement (patch 0009) of
   _private.Lean.Compiler.NameMangling.0.String.pushHex._f, the functional of
   the structural recursion of String.pushHex (Lean/Compiler/NameMangling.lean),
   whose import times out at 30 s.  Its body passes [digitChar i h] a proof
   [h : i < 16] of [i = (val >>> (4 * k.toUInt32)) &&& 15] that rewrites the
   shift amount with [Nat.mod_mod_of_dvd] and decides [32 ∣ 4294967296] with
   [eagerReduce]; the import evaluates that over its unary Nat.  This
   definition is Lean's body with another proof of the bound:
   [(y &&& 15).toNat = y.toNat &&& 15 <= 15] (UInt32.toNat_and,
   Nat.and_le_right) for every [y].  The bound is an SProp, so the plugin finds
   type and body convertible.  The recursive call [x.1] is a destructuring [let] on
   [x : Nat.below _ (k + 1)], not the projection's name: the plugin names a field
   [fst], [fst0], ... in the order the structures with that field are declared, so
   the name of PProd's [fst] depends on the import (on top of
   ImportStep it is [fst0], and [fst] is PSigma's). *)
Module PushHexFM.
Import RootNat.
Abbreviation to_eq := RootEq.to_eq.
Abbreviation AND32 := (HAnd_hAnd_inst7 UInt32 UInt32 UInt32 (instHAndOfAndOp_inst1 UInt32 instAndOpUInt32)).
Abbreviation U15 := (OfNat_ofNat_inst1 UInt32 15 (UInt32_instOfNat 15)).
Abbreviation U16 := (OfNat_ofNat_inst1 UInt32 16 (UInt32_instOfNat 16)).
Lemma bnd (y : UInt32) : LT_lt_inst1 UInt32 instLTUInt32 (AND32 y U15) U16.
Proof.
  change (LT_lt_inst1 Nat instLTNat (UInt32_toNat (AND32 y U15)) (UInt32_toNat U16)).
  rewrite (to_eq _ _ _ (UInt32_toNat_and y U15)).
  rewrite (RootU32.lit 15) by RootU32.lit_bound.
  rewrite (RootU32.lit 16) by RootU32.lit_bound.
  pose proof (Nat_and_le_right (UInt32_toNat y) 15) as h.
  apply of_le in h. apply to_le.
  cbn [nat_of_Nat] in h |- *. lia.
Qed.
End PushHexFM.
Definition PushHexF_checked :
  UInt32 -> forall n : Nat, Nat_below (fun _ : Nat => String -> String) n -> String -> String :=
  fun (val : UInt32) (n : Nat) (f : Nat_below (fun _ : Nat => String -> String) n) (s : String) =>
  _private_Lean_Compiler_NameMangling0_String_pushHex_match_1
    (fun n0 : Nat => Nat_below (fun _ : Nat => String -> String) n0 -> String)
    n
    (fun (_ : Unit) (_ : Nat_below (fun _ : Nat => String -> String) (OfNat_ofNat_inst1 Nat 0 (instOfNatNat 0))) => s)
    (fun (k : Nat) (x : Nat_below (fun _ : Nat => String -> String) (Nat_succ k)) =>
     let i :=
       HAnd_hAnd_inst7 UInt32 UInt32 UInt32 (instHAndOfAndOp_inst1 UInt32 instAndOpUInt32)
         (HShiftRight_hShiftRight_inst7 UInt32 UInt32 UInt32
            (instHShiftRightOfShiftRight_inst1 UInt32 instShiftRightUInt32) val
            (HMul_hMul_inst7 UInt32 UInt32 UInt32 (instHMul_inst1 UInt32 instMulUInt32)
               (OfNat_ofNat_inst1 UInt32 4 (UInt32_instOfNat 4)) (Nat_toUInt32 k)))
         (OfNat_ofNat_inst1 UInt32 15 (UInt32_instOfNat 15)) in
     (let (recursive, _) := x in recursive)
       (String_push s
          (_private_Lean_Compiler_NameMangling0_String_digitChar i
             (PushHexFM.bnd
                (HShiftRight_hShiftRight_inst7 UInt32 UInt32 UInt32
                   (instHShiftRightOfShiftRight_inst1 UInt32 instShiftRightUInt32) val
                   (HMul_hMul_inst7 UInt32 UInt32 UInt32 (instHMul_inst1 UInt32 instMulUInt32)
                      (OfNat_ofNat_inst1 UInt32 4 (UInt32_instOfNat 4)) (Nat_toUInt32 k)))))))
    f.
Register PushHexF_checked as lean._private_Lean_Compiler_NameMangling0_String_pushHex__f.checked.
