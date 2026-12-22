/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.IP

/-!
# The address rows on concrete buffers

Parse through a Lean string block, read back the option field, then load
each boxed segment. Printing starts from a separate vector allocation.
-/

namespace CertiLeanTest.Runtime.IP

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Model (IP IPOp)

/-- The table binds both directions for both address families. -/
example : contract_rows% [Std.Net.IPv4Addr.ofString, Std.Net.IPv6Addr.ofString,
    Std.Net.IPv4Addr.toString, Std.Net.IPv6Addr.toString] = IPOp.all.map Contract.IP.entry := rfl

/-- Failure returns tagged zero. An invalid memory image gives an outer `none`. -/
private def parse (p : IP) (text : String) : Option (Option (List Nat)) := do
  let (s, m) ← Contract.PrintBuffer.run Memory.empty text
  let (result, out) ← Contract.IP.model (.parse p) m [s]
  match result with
  | .long n => if n == taggedWord 0 then return none else none
  | .pointer b _ =>
    let vec ← out.load .int64 b 8
    let a ← Contract.IP.input (.render p) out vec
    return some (p.words a)
  | _ => none

/-- info: some (some [192, 0, 2, 37]) -/
#guard_msgs in
#eval parse .v4 "192.0.2.37"

/-- info: some none -/
#guard_msgs in
#eval parse .v4 "192.0.2.37\x00suffix"

/-- info: some (some [8193, 3512, 0, 0, 0, 0, 0, 43981]) -/
#guard_msgs in
#eval parse .v6 "2001:db8::abcd"

/-- info: some none -/
#guard_msgs in
#eval parse .v6 "fe80::1%eth0"

/-- A printer rejects the vector layout of the other family. -/
private def render (p q : IP) (a : q.Addr) : Option String := do
  let m ← Contract.IP.build q a Memory.empty
  let (text, out) ← Contract.IP.model (.render p) m [.pointer Memory.empty.nextBlock Offset.zero]
  Contract.stringTextModel out (← match text with | .pointer b _ => some b | _ => none)

/-- info: some "192.0.2.37" -/
#guard_msgs in
#eval render .v4 .v4 ⟨#v[192, 0, 2, 37]⟩

/-- info: none -/
#guard_msgs in
#eval render .v4 .v6 ⟨#v[0, 0, 0, 0, 0, 0, 0, 1]⟩

/-- info: some "2001:db8::abcd" -/
#guard_msgs in
#eval render .v6 .v6 ⟨#v[0x2001, 0xdb8, 0, 0, 0, 0, 0, 0xabcd]⟩

/-- info: none -/
#guard_msgs in
#eval render .v6 .v4 ⟨#v[192, 0, 2, 37]⟩

end CertiLeanTest.Runtime.IP
