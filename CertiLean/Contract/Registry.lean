/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Simulation.Contract
import CertiLean.Contract.Array.Empty
import CertiLean.Contract.Array.Get
import CertiLean.Contract.Array.Pop
import CertiLean.Contract.Array.Push
import CertiLean.Contract.Array.Replicate
import CertiLean.Contract.Array.Set
import CertiLean.Contract.Array.Size
import CertiLean.Contract.Array.Swap
import CertiLean.Contract.Array.SwapIfInBounds
import CertiLean.Contract.Byte.Array
import CertiLean.Contract.Byte.ArrayGrow
import CertiLean.Contract.Byte.Copy
import CertiLean.Contract.Byte.Slice
import CertiLean.Contract.BuildText
import CertiLean.Contract.IntArith
import CertiLean.Contract.IntDivExact
import CertiLean.Contract.IP
import CertiLean.Contract.MixHash
import CertiLean.Contract.Nat.Abs
import CertiLean.Contract.Nat.Arith
import CertiLean.Contract.Nat.Call
import CertiLean.Contract.Nat.DivExact
import CertiLean.Contract.Number
import CertiLean.Contract.Platform
import CertiLean.Contract.Scalar.Empty
import CertiLean.Contract.Scalar.Export
import CertiLean.Contract.Scalar.Reads
import CertiLean.Contract.String.Append
import CertiLean.Contract.String.Byte
import CertiLean.Contract.String.ByteSize
import CertiLean.Contract.String.DecEq
import CertiLean.Contract.String.Eq
import CertiLean.Contract.String.Extract
import CertiLean.Contract.String.Get
import CertiLean.Contract.String.Hash
import CertiLean.Contract.String.Memcmp
import CertiLean.Contract.String.Position
import CertiLean.Contract.String.Set
import CertiLean.Contract.ThunkGet

/-!
# Runtime rows in the certifying environment

`certify` imports `CertiLean.Tactic.Certify.Certify` when checking an external
module. Import every row here so the registry is independent of which proofs
the module under test happens to import.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

/-- All externs with a contract, including inline wrappers that call a registered
runtime function. A caller may still need a proof of the inline code. -/
def registeredFunctions (env : Lean.Environment) : Lean.NameSet :=
  (rowExtension.getState env).foldl (init := {}) fun names row =>
    (row.functions ++ row.callers).foldl (fun acc name => acc.insert name) names

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
