/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Linked

/-! # Parsing and rendering IP addresses -/

namespace CertiLeanTest.Certify.CountedIP

open Std.Net CertiLean.EndToEnd

/-- Both parsers allocate an address and its wrapper on success. The renderer reads
the result before the last reference is dropped. -/
def normalize (s : String) (v6 : Bool) : String :=
  if v6 then
    match IPv6Addr.ofString s with
    | some a => a.toString
    | none => s
  else
    match IPv4Addr.ofString s with
    | some a => a.toString
    | none => s

certilean normalize

example := (normalize.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

certilean Std.Net.IPAddr.toString

#assert_axioms CertiLean.CompCert.V318.Concrete.Runtime.RouteTie.acceptsCopy CertiLean.CompCert.V318.Concrete.Runtime.AcceptsCopy.allocate
#assert_axioms prefix CertiLean.Tactic.Certify.CountedIP
#assert_axioms CertiLean.CompCert.V318.Concrete.Runtime.Contract.PrintBuffer.exists_copy

end CertiLeanTest.Certify.CountedIP
