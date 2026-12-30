/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! Push is a body proof. Only the allocating branch calls the runtime. -/

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Header.Inline StringPush

#assert_axioms prefix CertiLean.Tactic.Header.Inline.StringPush

example : Refines (CertiLean.Source.Model.StringWriteOp.table.Step .push) tied code := refines

example : code.contracts.map (·.spec.name) = ["lean_string_push_cold"] := rfl

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean String.push

example : GraphRefines (CertiLean.Source.Model.StringWriteOp.table.Step .push) code MpzTied :=
  String.push.certified.refines_graph
