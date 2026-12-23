/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract
import CertiLean.Runtime.Contract.ArrayEmpty
import CertiLean.Runtime.Contract.ArrayGet
import CertiLean.Runtime.Contract.ArrayPop
import CertiLean.Runtime.Contract.ArrayPush
import CertiLean.Runtime.Contract.ArrayReplicate
import CertiLean.Runtime.Contract.ArraySet
import CertiLean.Runtime.Contract.ArraySize
import CertiLean.Runtime.Contract.ArraySwap
import CertiLean.Runtime.Contract.ArraySwapIfInBounds
import CertiLean.Runtime.Contract.ByteArray
import CertiLean.Runtime.Contract.ByteArrayGrow
import CertiLean.Runtime.Contract.ByteArrayPush
import CertiLean.Runtime.Contract.IntArith
import CertiLean.Runtime.Contract.IntDivExact
import CertiLean.Runtime.Contract.IP
import CertiLean.Runtime.Contract.MixHash
import CertiLean.Runtime.Contract.NatAbs
import CertiLean.Runtime.Contract.NatArith
import CertiLean.Runtime.Contract.NatCall
import CertiLean.Runtime.Contract.NatDivExact
import CertiLean.Runtime.Contract.Number
import CertiLean.Runtime.Contract.ScalarReads
import CertiLean.Runtime.Contract.StringAppend
import CertiLean.Runtime.Contract.StringByte
import CertiLean.Runtime.Contract.StringByteSize
import CertiLean.Runtime.Contract.StringDecEq
import CertiLean.Runtime.Contract.StringEq
import CertiLean.Runtime.Contract.StringExtract
import CertiLean.Runtime.Contract.StringGet
import CertiLean.Runtime.Contract.StringHash
import CertiLean.Runtime.Contract.StringMemcmp
import CertiLean.Runtime.Contract.StringPosition
import CertiLean.Runtime.Contract.StringSet
import CertiLean.Runtime.Contract.ThunkGet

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
