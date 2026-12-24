/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Scalar.Prefix

/-!
# A spine prefix of a join declaration and a byte read

* `byteRead`: `let _x.8 := sproj[1, 0] _x.1 : UInt8`, the first byte of scalar data after one
  object field of `_x.1`;
* `byteReadPrefix`: every join declaration followed by `byteRead` and a body `rest` is a
  `ScalarPrefix` from the empty join environment to the one that contains the declaration;
* `byteReadReadyPrefix`: the same prefix at the readiness of `JoinBodyReady.jp`, the form
  `ScalarPrefix.restFramedUnder` takes, for every declaration that keeps the invariant and whose
  body `JoinBodyReady` certifies at the empty join environment;
* `byteReadRecursive`: `ScalarPrefix.recursive` on `byteReadPrefix` at the entry premises
  `[ScalarHeapReady]`, from a framed simulation of `rest` with no entry premise
  (`LocatedRecursiveWith.append_entryPremises`);
* `joinByteReadChecked`: `ScalarPrefix.check` accepts the join declaration `unreachByteJoin`, then
  `byteRead`, then an unreachable body, which `JoinBodyReady.check` alone rejects, and
  `ScalarPrefix.check_sound` gives its prefix and certified rest;
* `JoinBodyReady.check` accepts `joinByteRead` with the `let` check `ScalarPrefix.readCheck`
  (`ScalarPrefix.joinBodyCheck_of_check`), and `byteRead` binds a field read
  (`ScalarPrefix.readCheck_value`).
-/

namespace CertiLeanTest.Body.ScalarPrefix

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- `let _x.8 := sproj[1, 0] _x.1 : UInt8`. -/
abbrev byteRead : LetDecl .impure :=
  { fvarId := uniqFVarId 8, binderName := .num `_x 8,
    type := ScalarFieldType.uint8.supported.expr, value := .sproj 1 0 (uniqFVarId 1) }

/-- A join declaration, then `byteRead`, then `rest`: a prefix from the empty join environment to
the one that contains the declaration. -/
theorem byteReadPrefix {primitives : CertiLean.Runtime.Primitives}
    (declaration : FunDecl .impure) (rest : Code .impure) :
    ScalarPrefix (fun _ => True) primitives (fun _ _ => True) JoinEnv.empty
      (.jp declaration (.let byteRead rest)) (JoinEnv.empty.insert declaration) rest :=
  .joinPoint trivial
    (.scalarProjection .uint8 rfl rfl (Nat.zero_mod _) (by decide) letPreserves_true .done)

/-- `byteReadPrefix` at the readiness of `JoinBodyReady.jp`: the declaration is fresh in the empty
join environment, keeps the invariant when its parameters are bound (`preserves`) and its body is
certified there (`body`). -/
theorem byteReadReadyPrefix {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {leaf : Code .impure → Prop}
    {letStep : LetDecl .impure → Prop} {declaration : FunDecl .impure} {rest : Code .impure}
    (preserves : JumpPreserves (fun _ => True) primitives declaration)
    (body :
      JoinBodyReady (fun _ => True) primitives directContext returnType leaf letStep JoinEnv.empty
        declaration.value) :
    ScalarPrefix (fun _ => True) primitives
      (fun env declaration => env declaration.fvarId = none ∧
        JumpPreserves (fun _ => True) primitives declaration ∧
        JoinBodyReady (fun _ => True) primitives directContext returnType leaf letStep env
          declaration.value)
      JoinEnv.empty (.jp declaration (.let byteRead rest)) (JoinEnv.empty.insert declaration)
      rest :=
  .joinPoint ⟨rfl, preserves, body⟩
    (.scalarProjection .uint8 rfl rfl (Nat.zero_mod _) (by decide) letPreserves_true .done)

/-- `ScalarPrefix.recursive` on `byteReadPrefix` at the entry premises `[ScalarHeapReady]`: a
framed simulation of `rest` under the join environment of the declaration, with no entry premise,
gives the simulation of the join declaration, the byte read and `rest`. -/
theorem byteReadRecursive
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {declaration : FunDecl .impure} {rest : Code .impure}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (littleEndian : primitives.byteOrder = .little)
    (framed :
      FramedLocatedRecursiveOn (fun _ => True) program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        returnType (JoinEnv.empty.insert declaration) sourceResult rest clightTail root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some fun _ => True) program
      runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      JoinEnv.empty sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelation program runtime primitives
          Program.GeneratedMainInlineHeader.identifiers.projection
          executionContinuation.callContinuation targetLocals rootAllocation))
      (.jp declaration (.let byteRead rest)) clightTail root
      (entryPremises := [ScalarHeapReady]) :=
  ScalarPrefix.recursive certificate composites_eq getters functionNames compatibility littleEndian
    (List.mem_singleton.mpr rfl)
    (fun premise member => by
      rcases List.mem_singleton.mp member with rfl
      exact ScalarHeapReady.keepsLetAssign)
    (byteReadPrefix declaration rest) (framed.append_entryPremises [ScalarHeapReady])

/-- The join declaration `_jp.9` with no parameter and an unreachable body. -/
abbrev unreachByteJoin : FunDecl .impure :=
  .mk (uniqFVarId 9) (.num `_jp 9) #[] ScalarFieldType.uint8.supported.expr
    (.unreach ScalarFieldType.uint8.supported.expr)

/-- The join declaration `unreachByteJoin`, then `byteRead`, then an unreachable body. -/
abbrev joinByteRead : Code .impure :=
  .jp unreachByteJoin (.let byteRead (.unreach ScalarFieldType.uint8.supported.expr))

/-- The leaves of the checks below: the unreachable bodies. -/
def unreachLeaf : Code .impure → Bool
  | .unreach _ => true
  | _ => false

/-- `JoinBodyReady.check` alone rejects `joinByteRead` at every context and result type: the byte
read is neither a literal nor a `let` that the step check accepts. -/
example (directContext : Direct.Context) (returnType : Expr) :
    JoinBodyReady.check directContext returnType unreachLeaf (fun _ => false) [] joinByteRead =
      false :=
  rfl

/-- `ScalarPrefix.check` accepts `joinByteRead` at every context and result type, by evaluation:
`_jp.9` is fresh with an accepted body, `ScalarPrefix.readCheck` accepts the byte read (offset 0
at the width 1, `8 * 1 + 0 < 2 ^ 32`) and the unreachable rest is a leaf. -/
theorem joinByteReadChecked (directContext : Direct.Context) (returnType : Expr) :
    ScalarPrefix.check directContext returnType unreachLeaf (fun _ => false) [] joinByteRead =
      true :=
  rfl

/-- The prefix of `joinByteRead` and its certified rest from `joinByteReadChecked` by
`ScalarPrefix.check_sound`, with the leaves that `unreachLeaf` accepts and no step. -/
example {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {returnType : Expr} :
    ∃ (restJoins : JoinEnv) (rest : Code .impure),
      ScalarPrefix (fun _ => True) primitives
          (fun env declaration => env declaration.fvarId = none ∧
            JumpPreserves (fun _ => True) primitives declaration ∧
            JoinBodyReady (fun _ => True) primitives directContext returnType
              (unreachLeaf · = true) (fun _ => False) env declaration.value)
          (JoinEnv.ofList []) joinByteRead restJoins rest ∧
        JoinBodyReady (fun _ => True) primitives directContext returnType (unreachLeaf · = true)
          (fun _ => False) restJoins rest :=
  ScalarPrefix.check_sound (fun _ accepted => accepted)
    (fun _ rejected => absurd rejected Bool.false_ne_true) [] joinByteRead
    (joinByteReadChecked directContext returnType)

/-- `JoinBodyReady.check` accepts `joinByteRead` at every context and result type with the `let`
check `ScalarPrefix.readCheck`: `ScalarPrefix.joinBodyCheck_of_check` on `joinByteReadChecked`. -/
example (directContext : Direct.Context) (returnType : Expr) :
    JoinBodyReady.check directContext returnType unreachLeaf ScalarPrefix.readCheck []
      joinByteRead = true :=
  ScalarPrefix.joinBodyCheck_of_check (fun _ rejected => absurd rejected Bool.false_ne_true)
    (fun _ accepted => accepted) [] joinByteRead (joinByteReadChecked directContext returnType)

/-- `byteRead` binds a field read: `ScalarPrefix.readCheck_value` at the evaluated check. -/
example :
    (∃ wordIndex offset objectId, byteRead.value = .sproj wordIndex offset objectId) ∨
      ∃ index objectId, byteRead.value = .uproj index objectId :=
  ScalarPrefix.readCheck_value rfl

end CertiLeanTest.Body.ScalarPrefix
