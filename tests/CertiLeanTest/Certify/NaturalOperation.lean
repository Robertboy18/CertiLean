/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Lean.Data.Markdown.Parser.Cursor
import Lean.Meta.Match.MatcherInfo
import Std.Sat.AIG.Basic

/-!
# Numerical operands prepared in the caller

A literal with an arbitrary argument, a literal with a projection, and a
pair of projections use the same final call rule. A subtraction checks
that the compiler can read the fields in the reverse of operand order.
-/

namespace CertiLean.Tactic.NaturalOperationTests

open EmitC Header.Inline
open CompCert.V318.Concrete.Runtime (MpzGhost)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.Pos.Raw.inc

example (p : String.Pos.Raw) :
    NaturalOperands.Computes String.Pos.Raw.inc.certified.input
      ((NaturalOperands.inspect String.Pos.Raw.inc.certified.function 0 [] false).get
        (by decide +kernel)) p.byteIdx 1
      (DirectCall.projected (Numbers.output Numbers.nat MpzGhost.ofExtent)
        String.Pos.Raw.byteIdx (fun _ _ h => String.Pos.Raw.ext h)) p.inc :=
  String.Pos.Raw.inc.certified.total p

-- The argument can be larger than a tagged word.
example := String.Pos.Raw.inc.certified.total ⟨2 ^ 130⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.Slice.utf8ByteSize

example (s : String.Slice) :
    NaturalOperands.Computes String.Slice.utf8ByteSize.certified.input
      ((NaturalOperands.inspect String.Slice.utf8ByteSize.certified.function 0 [1, 2] true).get
        (by decide +kernel)) s.startInclusive.offset.byteIdx s.endExclusive.offset.byteIdx
      (DirectCall.projected (Numbers.output Numbers.nat MpzGhost.ofExtent)
        (fun n => n) (fun _ _ h => h)) s.utf8ByteSize :=
  String.Slice.utf8ByteSize.certified.total s

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.Markdown.Cursor.isEmpty

example {s : String.Slice} (c : Lean.Markdown.Cursor s) :=
  Lean.Markdown.Cursor.isEmpty.certified.total c

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.Meta.Match.MatcherInfo.getFirstDiscrPos

example (m : Lean.Meta.Match.MatcherInfo) :=
  Lean.Meta.Match.MatcherInfo.getFirstDiscrPos.certified.total m

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Sat.AIG.Fanin.gate

-- The emitted right shift uses a checked literal exponent.
example := Std.Sat.AIG.Fanin.gate.certified.total ⟨2 ^ 130⟩

end CertiLean.Tactic.NaturalOperationTests
