/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import Lean

public import CertiLean.Contract.Array.Empty
public import CertiLean.Contract.Array.Get
public import CertiLean.Contract.Array.Pop
public import CertiLean.Contract.Array.Push
public import CertiLean.Contract.Array.Replicate
public import CertiLean.Contract.Array.Set
public import CertiLean.Contract.Array.Size
public import CertiLean.Contract.Array.Swap
public import CertiLean.Contract.Array.SwapIfInBounds
public import CertiLean.Contract.BuildText
public import CertiLean.Contract.Byte.Array
public import CertiLean.Contract.Byte.ArrayGrow
public import CertiLean.Contract.Byte.Copy
public import CertiLean.Contract.Byte.Slice
public import CertiLean.Contract.IP
public import CertiLean.Contract.IntArith
public import CertiLean.Contract.IntDivExact
public import CertiLean.Contract.MixHash
public import CertiLean.Contract.Nat.Abs
public import CertiLean.Contract.Nat.Arith
public import CertiLean.Contract.Nat.Call
public import CertiLean.Contract.Nat.DivExact
public import CertiLean.Contract.Number
public import CertiLean.Contract.Platform
public import CertiLean.Contract.Scalar.Empty
public import CertiLean.Contract.Scalar.Export
public import CertiLean.Contract.Scalar.FloatPush
public import CertiLean.Contract.Scalar.Reads
public import CertiLean.Contract.String.Append
public import CertiLean.Contract.String.Byte
public import CertiLean.Contract.String.ByteSize
public import CertiLean.Contract.String.DecEq
public import CertiLean.Contract.String.Eq
public import CertiLean.Contract.String.Extract
public import CertiLean.Contract.String.Get
public import CertiLean.Contract.String.Hash
public import CertiLean.Contract.String.Memcmp
public import CertiLean.Contract.String.Position
public import CertiLean.Contract.String.Set
public import CertiLean.Contract.ThunkGet
public import CertiLean.Simulation.Contract

/-!
# Runtime rows in the certifying environment

`certify` imports `CertiLean.Tactic.Certify.Certify` when checking an external
module. Import every row here so the registry is independent of which proofs
the module under test happens to import.
-/

@[expose] public meta section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

/-- All externs with a contract, including inline wrappers that call a registered
runtime function. A caller may still need a proof of the inline code. -/
def registeredFunctions (env : Lean.Environment) : Lean.NameSet :=
  (rowExtension.getState env).foldl (init := {}) fun names row =>
    (row.functions ++ row.callers).foldl (fun acc name => acc.insert name) names

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
