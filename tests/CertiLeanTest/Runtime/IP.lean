/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Contract.IP
import CertiLean.Tactic.Axioms

/-!
# The address rows on concrete buffers

Parse the text of a Lean string block and give the fields of the answer. Printing
starts from a separate vector allocation and reads its text back from memory.
-/

namespace CertiLeanTest.Runtime.IP

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Model (IP IPOp)

/-- The table binds both directions for both address families. -/
example : contract_rows% [Std.Net.IPv4Addr.ofString, Std.Net.IPv6Addr.ofString,
    Std.Net.IPv4Addr.toString, Std.Net.IPv6Addr.toString] = IPOp.all.map Contract.IP.entry := rfl

/-- A rejected text gives an inner `none`. An invalid memory image gives an outer one. -/
private def parse (p : IP) (text : String) : Option (Option (List Nat)) := do
  let (v, m) ← Contract.PrintBuffer.run Memory.empty text
  match Contract.IP.answer (.parse p) (← Contract.IP.input (.parse p) m v) with
  | .tagged 0 => return none
  | .node 1 [.array _ fields] [] =>
    return some (← fields.mapM fun
      | .tagged n => some n
      | _ => none)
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
  let input ← Contract.IP.input (.render p) m (.pointer Memory.empty.nextBlock Offset.zero)
  let .text s := Contract.IP.answer (.render p) input | none
  let (.pointer b _, out) ← Contract.PrintBuffer.run m s | none
  Contract.stringTextModel out b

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

/-- **The contract admits what the C function does**: `lean_uv_ntop_v4` and `lean_uv_ntop_v6` print into a buffer of
the stack, and `lean_mk_string` copies it into a new string. No other object is allocated. -/
theorem render_copied (p : IP) {a : p.Addr} (ghost : MpzGhost) {m : Memory.State} {v source : Value}
    (held : Contract.IP.Holds (.render p) a m v) (fits : (IPOp.render p).Fits a)
    (text : LiteralStringArgumentMemory m source (p.render a)) :
    ∃ out, Contract.IP.Call (.render p) ghost [v] m (.pointer m.nextBlock Offset.zero) out ∧
      out.nextBlock = FrontendHelpers.positiveSucc m.nextBlock :=
  have ⟨_, out, _, made, copied, _⟩ := CertiLean.Source.Claim.stringAllocationMemory_fresh text fits
  ⟨out, ⟨v, a, rfl, held, fits, .copied made copied⟩,
    (stringAllocationMemory_objectAllocationMemory made).nextBlock⟩

#assert_axioms render_copied Contract.IP.exists_call Contract.IP.exists_build Contract.IP.Call.model_eq

end CertiLeanTest.Runtime.IP
