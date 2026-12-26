/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify

/-! # String writes on the counted route

Self-append borrows the original string. Returning the input alongside a pushed or
updated string keeps it live through the write. The position proof in `replaceAt`
is erased before the C call.
-/

namespace CertiLeanTest.Certify.CountedStringWrites

open CertiLean.EndToEnd

def twice (s : String) := s ++ s

def appendInternal (s t : String) := String.Internal.append s t

def pushShared (s : String) (c : Char) := (s.push c, s)

def setShared (s : String) (p : String.Pos.Raw) (c : Char) := (String.Pos.Raw.set s p c, s)

def replaceAt (s : String) (p : s.Pos) (c : Char) (hp : p ≠ s.endPos) := p.set c hp

set_option linter.deprecated false in
def legacy (s : String) (p : String.Pos.Raw) (c : Char) := String.set s p c

private abbrev writes : CertiLean.CompCert.V318.Concrete.Runtime.RouteNeeds :=
  { drops := true, closures := false, tags := false, scalars := false, arrays := true,
    stringWrites := true }

certilean twice
certilean appendInternal
certilean pushShared
certilean setShared
certilean replaceAt
certilean legacy

example := (twice.certified.refines : ∀ gives, HeaderRouteModuleCallRefines writes _ _ _ _ _ (.tables gives))
example := (appendInternal.certified.refines : ∀ gives, HeaderRouteModuleCallRefines writes _ _ _ _ _ (.tables gives))
example := (pushShared.certified.refines : ∀ gives, HeaderRouteModuleCallRefines writes _ _ _ _ _ (.tables gives))
example := (setShared.certified.refines : ∀ gives, HeaderRouteModuleCallRefines writes _ _ _ _ _ (.tables gives))
example := (replaceAt.certified.refines : ∀ gives, HeaderRouteModuleCallRefines writes _ _ _ _ _ (.tables gives))
example := (legacy.certified.refines : ∀ gives, HeaderRouteModuleCallRefines writes _ _ _ _ _ (.tables gives))

end CertiLeanTest.Certify.CountedStringWrites
