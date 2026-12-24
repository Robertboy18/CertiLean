/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Once.ObjectReads
import CertiLeanTest.Certify.OnceColdRun
import CertiLeanTest.Certify.OnceInitInt
import CertiLeanTest.Certify.OnceInitObject

/-!
# The premise of an object initializer that reads once cells, at one certified initializer

`EndToEnd.InitRunsWith` is the premise on an object initializer at the runtime of a depth, from
the worlds in which a table of once cells is cold or warm. This file instantiates it at the
initializer of the once cell of `withBig._closed_0`
(tests/CertiLeanTest/Certify/OnceInitObject.lean), whose premise `ObjectInitRefines` certify
proves: by `InitRunsWith.of_objectInitRefines`, the initializer meets `InitRunsWith` at depth 0 for
every table. It also instantiates `CellsRun.keepsReach` and `KeepsReach.objectFacts` at the body
`let x := withBig._closed_0; return x` (`bigReadCode`,
tests/CertiLeanTest/Certify/OnceColdRun.lean), a read of that cell whose initializer is the
source runs of its closed term, and `KeepsReach.of_intLiteral` at the closed small `Int` literal
of `withInt` (tests/CertiLeanTest/Certify/OnceInitInt.lean). The theorems used cover every
program; the instances are these examples.
-/

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open CertiLeanTest.Certify.OnceColdRun
open CertiLeanTest.Certify.OnceInitObject

namespace CertiLeanTest.Certify.OnceObjectReads

/-- The initializer of the once cell of `withBig._closed_0` meets `InitRunsWith` at depth 0, on
every table, at the source runs `ClosedInitRun` of the body of its closed term. -/
example (inner : OnceStatics) :
    InitRunsWith withBig.certified.init._closed_0.certified.input.program 0 inner (fun _ _ _ => True)
      withBig.certified.init._closed_0.certified.input.function
      (ClosedInitRun withBig.certified.init._closed_0.certified.input.declaration
        withBig.certified.init._closed_0.certified.input.code) :=
  InitRunsWith.of_objectInitRefines withBig.certified.init._closed_0.certified.init_refines

/-- The runs of `bigReadCode`, in the model of the once cells whose cell `withBig._closed_0` has
the source runs of its closed term as initializer, keep constructor values, for every declaration
of another name and every stored value: `CellsRun.keepsReach` with the premise `closedKeeps`. -/
example {declaration : Lean.Compiler.LCNF.Decl .impure}
    (fresh : declaration.name ≠ `withBig._closed_0) (value : Lean.Name → SourceValue) :
    KeepsReach (CellsRun (onceInitsAt `withBig._closed_0
        (ClosedInitRun withBig.certified.init._closed_0.certified.input.declaration
          withBig.certified.init._closed_0.certified.input.code)) value declaration bigReadCode) :=
  CellsRun.keepsReach (fun name member => (onceInitsAt_cold closedKeeps name member).2)
    (fun member => fresh (List.mem_singleton.mp member)) rfl

/-- So every such run returns an object of the IR type `object` that reaches only constructors in
the final heap and keeps the local variables (`KeepsReach.objectFacts`). -/
example {declaration : Lean.Compiler.LCNF.Decl .impure}
    (fresh : declaration.name ≠ `withBig._closed_0) (value : Lean.Name → SourceValue)
    {state initialized : CertiLean.Runtime.State} {result : SourceValue}
    (run : CellsRun (onceInitsAt `withBig._closed_0
        (ClosedInitRun withBig.certified.init._closed_0.certified.input.declaration
          withBig.certified.init._closed_0.certified.input.code)) value declaration bigReadCode
      state initialized result) :
    initialized.locals = state.locals ∧
      GeneratedValueType result Lean.Compiler.LCNF.ImpureType.object ∧
      CertiLean.Runtime.Value.IsObject result ∧ ConstructorReach initialized.heap result :=
  KeepsReach.objectFacts
    (CellsRun.keepsReach (fun name member => (onceInitsAt_cold closedKeeps name member).2)
      (fun member => fresh (List.mem_singleton.mp member)) rfl) rfl run

/-- The source runs of the closed term of `withInt`, the small `Int` literal `7`, satisfy
`KeepsReach` (`KeepsReach.of_intLiteral`, with `intLiteral?` evaluated by the kernel). -/
example :
    KeepsReach (ClosedInitRun
      CertiLeanTest.Certify.OnceInitInt.withInt.certified.init._closed_0.certified.input.declaration
      CertiLeanTest.Certify.OnceInitInt.withInt.certified.init._closed_0.certified.input.code) :=
  KeepsReach.of_intLiteral (n := 7) rfl (by decide)

end CertiLeanTest.Certify.OnceObjectReads
