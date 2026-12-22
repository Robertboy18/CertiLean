/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Calls to the four address helpers through the compiler

The functions borrow their arguments as required by the C prototypes.
-/

namespace CertiLeanTest.Certify.IP

open Std.Net

def parse4 (s : @& String) := IPv4Addr.ofString s
def parse6 (s : @& String) := IPv6Addr.ofString s
def print4 (a : @& IPv4Addr) := IPv4Addr.toString a
def print6 (a : @& IPv6Addr) := IPv6Addr.toString a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean parse4

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean parse6

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean print4

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean print6

/-- The published claim refers to the wrapper's actual lowered program. -/
example : CertiLean.EndToEnd.IPRefines parse4.certified.program parse4.certified.function
    parse4.certified.declaration parse4.certified.code := parse4.certified.refines

end CertiLeanTest.Certify.IP
