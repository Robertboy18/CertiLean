/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.HygieneMacros

/-!
# Certificate names with macro scopes

The macro `hyg_pair` (`CertiLeanTest.Certify.HygieneMacros`) defines a function `hyg` and
theorems of `True` named `hyg.certified.total` and `hyg.certified.refines`, all three with the same
macro scopes, which `Name.append` puts after `certified.total`.
`CertiLean.Tactic.Certify.certificateOwner?` matches the names without the scopes, so the
theorems are validated as certificates of `hyg`, and `hyg` is not certified, since
`hyg.certified.total` does not state the generated statement. The orphan
`orphan.certified.total : True` of `hyg_orphan`, with no function `orphan`, has an entry of its
own, not certified. The theorem `hyg.certified.returns : True` of `hyg_late` has the macro
scopes of its own expansion: it is named like a certificate of a hygienic `hyg` that is not the
function of `hyg_pair`, and has an entry of its own, not certified. `lake exe certify --strict`
exits with 1 on this module.
-/

namespace CertiLean.Tactic.HygieneTests

hyg_pair

hyg_orphan

hyg_late

end CertiLean.Tactic.HygieneTests
