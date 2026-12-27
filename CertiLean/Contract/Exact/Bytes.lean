/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Byte.ArrayGrow
public import CertiLean.Contract.Byte.Copy
public import CertiLean.Contract.Byte.WriteResult
public import CertiLean.Contract.Exact.Counts

/-!
# The contracts of the byte array writes have one outcome

An empty byte array (`lean_mk_empty_byte_array`) and the copy of a slice (`lean_byte_array_copy_slice`), whose calls
`ByteWrite.Call.functional` compares.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (taggedWord_injective)

instance : byteArrayEmptyEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨c, small, -, rfl, rfl, made⟩ := first
    obtain ⟨c', small', -, same, rfl, made'⟩ := second
    obtain rfl := taggedWord_injective small small' (Value.long.inj (List.cons.inj same).1)
    exact ⟨rfl, Option.some.inj (made.symm.trans made')⟩

instance : byteArrayCopySliceEntry.Exact := .of_one fun first second => ByteWrite.Call.functional first second

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
