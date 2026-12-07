/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import LeanCodegen.EndToEnd.Examples

/-!
# Two commands in one namespace

`CertiLean.freeze` records the terms of one command per namespace and file. One test: a second
`computes_witness` with the name of an earlier one in the same file is refused before it adds
anything, and the declarations of the first are unchanged.
-/

namespace CertiLean

open LeanCodegen.EmitC

computes_witness Twice
  (call := LeanCodegen.EndToEnd.Examples.identity (7 : UInt32))
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

/--
error: the namespace CertiLean.Twice already has the terms of an earlier command in this file: give each command its own name
-/
#guard_msgs in
computes_witness Twice
  (call := LeanCodegen.EndToEnd.Examples.identity (8 : UInt32))
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

example : Twice.arguments = [LeanCodegen.Runtime.Scalar.uint32 7] := rfl

end CertiLean
