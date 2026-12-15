/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.StringSet

/-!
# The contract row of `lean_string_utf8_set`

The contract row of `String.Pos.Raw.set` gives `Contract.stringUtf8SetEntry` alone.
-/

namespace CertiLeanTest.Runtime.StringSet

open CertiLean.CompCert.V318.Concrete.Runtime

example : contract_rows% [String.Pos.Raw.set] = [Contract.stringUtf8SetEntry] := rfl

end CertiLeanTest.Runtime.StringSet
