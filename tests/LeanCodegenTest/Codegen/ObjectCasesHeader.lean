/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Object `cases` on a parameter whose arms call functions of `lean.h`

The module imports only `Init`. The Lean 4.35 compiler emits each function below as a `cases` on
an `Option UInt32` parameter, an object that the C code reads with `lean_obj_tag` of the
inline-closure header, with an arm that calls an extern of the header table: `UInt16.mul` in
`mulWhenSome` (the shape of `LeanCodegenTest.Corpus.RandomSeed10.sample10`), `UInt16.add` in
`addWhenSome` and `UInt32.add` on the field of `some` in `addSome`. The shaped route
(`Tactic.Codegen.Shaped`) takes the functions of `lean.h` with a header row as its call targets
when the module gives it none (`Candidate.headerCalls`), and certifies the three at claim level 1
(`ShapedCallRefines`, with the premises `ParametersShaped` and `HeapBelowNext` at the entry) by
`Closing.Input.shapedCallRefines_of_validateShaped_linked`: the calls of the closed model refine
over the header table (`ShapedBodyReady.linkedCallRefines`), since the name of the function has no
row of the table.
-/

namespace LeanCodegenTest.Codegen.ObjectCasesHeader

/-- `x * 65535` when `o` is `some`, else `x`: a `cases` on `o` with a call of `UInt16.mul`. -/
def mulWhenSome (o : Option UInt32) (x : UInt16) : UInt16 :=
  match o with
  | some _ => x * 65535
  | none => x

/-- `x + 3` when `o` is `some`, else `x`: a `cases` on `o` with a call of `UInt16.add`. -/
def addWhenSome (o : Option UInt32) (x : UInt16) : UInt16 :=
  match o with
  | some _ => x + 3
  | none => x

/-- `y + x` when `o` is `some y`, else `x`: a `cases` on `o` whose arm reads the field of `some`
and calls `UInt32.add`. -/
def addSome (o : Option UInt32) (x : UInt32) : UInt32 :=
  match o with
  | some y => y + x
  | none => x

end LeanCodegenTest.Codegen.ObjectCasesHeader
