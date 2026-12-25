/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Call.Header
import CertiLean.Simulation.Concrete.Call.Let
import CertiLean.Simulation.Concrete.SelfTail.Entry
import CertiLean.Source.Claim.ClosedCall
import CertiLean.Tactic.Certify.Record
import CertiLean.Contract.Rows.Table
import CertiLean.Base.Kernel

/-!
# Calls of header-table externs in the source model and on Clight

`addOne x = x + 1` on `UInt32`. The impure body Lean's compiler stores for it calls the extern
`UInt32.add` (`code`; the kernel checks it against the recording of `certilean_record addOne`,
`localDeclarations_eq`).

* `execution`: for every `x`, the body runs from the entry state of `bindParams` (`bound`) to
  `x + 1` in the closed model of the module `[declaration]` over the top-half primitives; the
  call is the step `Source.Model.Prim.row` of the modeled externs. `execution_41` is the
  run at `x = 41`, which returns `42`.
* `callsRefine`: for every program, runtime and injective naming of the C names, the closed calls
  of the module refine (`CallsRefine`) over the Clight functions of the header table
  (`Header.headerFunctions`). `add_clightCallRun`: the call of `UInt32.add` on `x` and `1` made
  by the body is a `ClightCallRun` of the Clight1 transcription of `lean_uint32_add`.
* `linkedFunctions emittedCaller`: the map of the module with the header functions
  (`Header.linkFunctions`), at which `addOne` has the Clight function `emittedCaller`
  (`linkedFunctions_addOne`) and `UInt32.add` the transcription of `lean_uint32_add`
  (`linkedFunctions_add`). `linked_primitiveRuns`: the primitive calls of the module refine over
  it (`Header.callsRefine_linkFunctions`), the premise `primitiveRuns` of
  `lower_refines_of_callsRefine`; it holds with both names mapped although the primitives call
  `UInt32.add` (`linked_add_moduleCallRun`: the call of `execution` is a `ModuleCallRun` of the
  transcription), where the premise `primitiveCalls` of `lower_refines` fails
  (`not_primitiveCalls`).
* `add_totalCorrect`: Lean source → C correctness for that function, computing `a + b` on `UInt32`, from
  `callsRefine` through `Source.Claim.totalCorrect_of_closedCall_values`; its function is
  closed under calls (`add_externalCallsClosed`).
* `checkExtern_add`: `CallResultType.checkExtern` accepts the call with its type `UInt32`.
* `toFloatOf x = x.toFloat`: the call of `UInt32.toFloat` accepts result type `Float` and
  rejects `Float32`. The cast `Float.toUSize` remains outside the table.
* The final `run_meta` check requires a registered theorem at the C symbol of every row,
  or the corresponding theorem on bits for floating arithmetic and precision conversions.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace CertiLeanTest.Certify.HeaderCall

/-- The successor on `UInt32`, which Lean's compiler compiles to a call of `UInt32.add`. -/
def addOne (x : UInt32) : UInt32 := x + 1

certilean_record addOne

/-- The parameter `x` of `addOne`. -/
def parameter : Param .impure where
  fvarId := ⟨.num `_uniq 1⟩
  binderName := `x
  type := .const ``UInt32 []
  borrow := false

/-- The impure body of `addOne`: the literal `_x.1 := 1` and the call `_x.2 := UInt32.add x _x.1`,
which it returns. -/
abbrev code : Code .impure :=
  .let { fvarId := ⟨.num `_uniq 2⟩, binderName := .num `_x 1, type := .const ``UInt32 [],
         value := .lit (.uint32 1) }
    (.let { fvarId := ⟨.num `_uniq 3⟩, binderName := .num `_x 2, type := .const ``UInt32 [],
            value := .fap ``UInt32.add #[.fvar ⟨.num `_uniq 1⟩, .fvar ⟨.num `_uniq 2⟩] }
      (.return ⟨.num `_uniq 3⟩))

/-- The impure declaration of `addOne`. -/
def declaration : Decl .impure where
  name := ``addOne
  levelParams := []
  type := .const ``UInt32 []
  params := #[parameter]
  value := .code code
  inlineAttr? := none

/-- The recording holds the impure declaration Lean's compiler stores for `addOne`. -/
theorem localDeclarations_eq : addOne.certified.record.localDeclarations = #[declaration] := by
  kernel_rfl

/-- The closed model of the module `[declaration]` over the top-half primitives. -/
abbrev model : RuntimeModel := CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration])

/-- The entry state of `addOne` on `x`: the parameter bound to the `UInt32` scalar `x` in the
empty state. -/
def entryState (x : UInt32) : CertiLean.Runtime.State :=
  (Source.Model.enter CertiLean.Runtime.State.empty).write parameter.fvarId (.scalar (.uint32 x))

/-- `bindParams` binds the parameter of `addOne` to `x`. -/
theorem bound (x : UInt32) :
    bindParams model declaration.params.toList [.scalar (.uint32 x)]
      (Source.Model.enter CertiLean.Runtime.State.empty) = some (entryState x) :=
  rfl

/-- **The body of `addOne` calls `UInt32.add` and returns `x + 1`**, for every `x`, in the closed
model of `[declaration]`: the call is the header-table step of `Source.Model.Prim`
(`Source.Model.Prim.row`). -/
theorem execution (x : UInt32) :
    Exec model .empty (entryState x) code
      (.returned (.scalar (.uint32 (x + 1)))
        (((entryState x).write ⟨.num `_uniq 2⟩ (.scalar (.uint32 1))).write ⟨.num `_uniq 3⟩
          (.scalar (.uint32 (x + 1))))) :=
  .letStep (.literal CertiLean.Runtime.LiteralEvaluation.uint32)
    (.letStep
      (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
        (Source.closedCall_prim (.row rfl)))
      (.return rfl))

/-- The run of `execution` at `x = 41` returns `42`. -/
theorem execution_41 :
    Exec model .empty (entryState 41) code
      (.returned (.scalar (.uint32 42))
        (((entryState 41).write ⟨.num `_uniq 2⟩ (.scalar (.uint32 1))).write ⟨.num `_uniq 3⟩
          (.scalar (.uint32 42)))) :=
  execution 41

/-- The declaration of `addOne` has no header row. Both linked maps use this lookup. -/
private theorem undeclared (d : Decl .impure) (member : d ∈ [declaration]) :
    Source.rowOf? d.name = none := by
  rw [List.mem_singleton.1 member]
  kernel_rfl

/-- **The closed calls of `[declaration]` refine over the header functions**, for every program,
runtime, projection identifiers and injective naming `ident` of the C names:
`callsRefine_closeCalls` with `Header.callsRefine_prim` (the module declares no header-table
extern) and the bodies of the module, which `Header.headerFunctions` does not map. -/
theorem callsRefine (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) {ident : String → Clight.Ident}
    (injective : Function.Injective ident) :
    CallsRefine program runtime projectionIds [declaration]
      (Header.headerFunctions ident)
      (Source.Model.prims.closeCalls [declaration]).call :=
  callsRefine_closeCalls
    (Header.callsRefine_prim program runtime projectionIds injective undeclared)
    (fun _ _ _ d member _ _ function mapped => by
      obtain ⟨_, found, _⟩ := Option.map_eq_some_iff.1 mapped
      have named := Header.rowOf?_of_rowBodyOf? found
      rw [undeclared d member] at named
      cases named)

/-- **The call of `UInt32.add` in the body of `addOne` runs on Clight.** For every program,
runtime, injective naming and state, the call on `x` and `1` is a `ClightCallRun` of the
Clight1 transcription of `lean_uint32_add` (`UIntHeaderClight.add`), with the result `x + 1` and
the state unchanged. -/
theorem add_clightCallRun (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) {ident : String → Clight.Ident}
    (injective : Function.Injective ident) (x : UInt32)
    (state : CertiLean.Runtime.State) :
    ClightCallRun program runtime projectionIds
      (UIntHeaderClight.add .uint32 (ident "a1") (ident "a2"))
      (ModuleResultTyped [declaration] ``UInt32.add) [.scalar (.uint32 x), .scalar (.uint32 1)]
      state state (.scalar (.uint32 (x + 1))) :=
  (callsRefine program runtime projectionIds injective ``UInt32.add _ state state _
    ⟨fun d member named => by
        rw [List.mem_singleton.1 member] at named
        exact absurd named (by decide),
      Source.closedCall_prim (.row rfl)⟩ _ rfl).2

/-- The Clight functions of the module of `addOne` linked with the header functions
(`Header.linkFunctions`): the Clight function `emittedCaller` at `addOne`, and the function of its
table body (`Header.headerFunctions`) at every header-row extern. -/
def linkedFunctions (emittedCaller : Clight.Function) (ident : String → Clight.Ident) :
    Name → Option Clight.Function :=
  Header.linkFunctions (fun name => if name = ``addOne then some emittedCaller else none) ident

/-- The linked map has `emittedCaller` at `addOne`. -/
theorem linkedFunctions_addOne (emittedCaller : Clight.Function)
    (ident : String → Clight.Ident) :
    linkedFunctions emittedCaller ident ``addOne = some emittedCaller :=
  Header.linkFunctions_of_eq_some (ite_eq_left rfl)

/-- The linked map has the Clight1 transcription of `lean_uint32_add` at `UInt32.add`. -/
theorem linkedFunctions_add (emittedCaller : Clight.Function)
    (ident : String → Clight.Ident) :
    linkedFunctions emittedCaller ident ``UInt32.add =
      some (UIntHeaderClight.add .uint32 (ident "a1") (ident "a2")) := by
  rw [linkedFunctions, Header.linkFunctions_of_eq_none (ite_eq_right (by decide))]
  rfl

/-- **The primitive calls of the module of `addOne` refine over the linked map**, for every
program, runtime, projection identifiers, injective naming `ident` of the C names and Clight
function `emittedCaller`: `Header.callsRefine_linkFunctions`, since the
module declares no header-table extern and a primitive call answers a modeled name, which
`addOne` is not. -/
theorem linked_primitiveRuns (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) {ident : String → Clight.Ident}
    (injective : Function.Injective ident) (emittedCaller : Clight.Function) :
    CallsRefine program runtime projectionIds [declaration]
      (linkedFunctions emittedCaller ident) Source.Model.prims.call :=
  Header.callsRefine_linkFunctions program runtime projectionIds injective undeclared
    (fun _ _ _ _ _ call => call)
    (fun name _ _ _ _ call => ite_eq_right fun same => by
      subst same
      exact absurd (Source.Model.Prim.mem_primNames call) (by decide +kernel))

/-- **The call of `UInt32.add` in `execution` runs over the linked map.** For every program,
runtime, injective naming `ident`, `emittedCaller`, `x` and state, the primitive call of
`UInt32.add` on `x` and `1` is a `ModuleCallRun` of the module of `addOne` over
`linkedFunctions emittedCaller ident` (`linked_primitiveRuns`): it keeps the
state and runs the transcription of `lean_uint32_add` with the result `x + 1`. -/
theorem linked_add_moduleCallRun (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    {ident : String → Clight.Ident} (injective : Function.Injective ident)
    (emittedCaller : Clight.Function) (x : UInt32) (state : CertiLean.Runtime.State) :
    ModuleCallRun program runtime projectionIds [declaration]
      (linkedFunctions emittedCaller ident) ``UInt32.add
      [.scalar (.uint32 x), .scalar (.uint32 1)] state state (.scalar (.uint32 (x + 1))) :=
  linked_primitiveRuns program runtime projectionIds injective emittedCaller ``UInt32.add
    _ state state _
    ⟨fun d member named => by
        rw [List.mem_singleton.1 member] at named
        exact absurd named (by decide),
      .row rfl⟩

/-- The premise `primitiveCalls` of `lower_refines` fails for the linked map, which maps
`UInt32.add`, a name that the primitives call (`Source.Model.Prim.row`). -/
theorem not_primitiveCalls (emittedCaller : Clight.Function) (ident : String → Clight.Ident) :
    ¬∀ name arguments state finalState result,
      Source.Model.prims.call name arguments state finalState result →
        linkedFunctions emittedCaller ident name = none := fun unmapped => by
  have mapped := unmapped _ _ _ _ _
    (Source.Model.Prim.row (s := CertiLean.Runtime.State.empty) (name := ``UInt32.add)
      (arguments := [.scalar (.uint32 0), .scalar (.uint32 0)]) rfl)
  rw [linkedFunctions_add] at mapped
  cases mapped

/-- The Clight1 transcription of `lean_uint32_add` is closed under calls with no external
function: its body has no call. -/
theorem add_externalCallsClosed (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (first second : Clight.Ident) :
    ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Concrete.Laws.Clight1FunctionEntry program runtime)
      (· = UIntHeaderClight.add .uint32 first second) (fun _ => False) (fun _ => false) where
  body := by rintro _ rfl; rfl
  resolves := fun _ _ hcallee => absurd hcallee Bool.false_ne_true

/-- **Lean source → C correctness at the header function of `UInt32.add`.** For every program,
runtime, projection identifiers and injective naming `ident` of the C names, every
execution of `clightSystem` from a call of the Clight1 transcription of `lean_uint32_add` on the
`int` values of `a` and `b`, from every memory and call continuation, ends, and every value at
which it ends is the `int` value of `a + b`. This is
`Source.Claim.totalCorrect_of_closedCall_values` with the refinement `callsRefine` of the closed
calls of `[declaration]` and, for each input, the source call of `UInt32.add` on `a` and `b` from
the empty state (related to every memory in its entry world), which returns `a + b`.
`CertiLeanTest.Header.Claim.uint32_add_totalCorrect` states the same total correctness through the
header route (`totalCorrect_of_computes`); this theorem reaches it from the refinement. -/
theorem add_totalCorrect (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) {ident : String → Clight.Ident}
    (injective : Function.Injective ident) :
    Source.Claim.TotalCorrect
      (Source.Claim.clightSystem program runtime
        (UIntHeaderClight.add .uint32 (ident "a1") (ident "a2")))
      (Source.Claim.clightCallInputs program runtime fun a : UInt32 × UInt32 =>
        [.int a.1, .int a.2])
      (Source.Claim.clightOutputs program runtime Concrete.Value.int
        Source.Claim.uint32Value_injective)
      (fun a => a.1 + a.2) :=
  Source.Claim.totalCorrect_of_closedCall_values
    (callsRefine program runtime projectionIds injective) (name := ``UInt32.add) rfl
    (add_externalCallsClosed program runtime (ident "a1") (ident "a2")) (fun h => h.elim) rfl
    (I := Source.Claim.clightInputs program runtime fun a : UInt32 × UInt32 =>
      [.int a.1, .int a.2])
    (fun _ _ h => h)
    ⟨fun a x hx =>
      ⟨{ reserved := fun _ => False
         allocation := BlockAllocation.entry x.memory.nextBlock
         arguments := [.scalar (.uint32 a.1), .scalar (.uint32 a.2)]
         state := CertiLean.Runtime.State.empty
         finalState := CertiLean.Runtime.State.empty
         result := .scalar (.uint32 (a.1 + a.2)) },
        { relation := AllocationStateRelation.ofEmptyHeap rfl rfl
          valid := fun _ h => h.elim
          related := by
            change _ = _ at hx
            rw [hx]
            exact .cons ⟨.uint32 _, trivial⟩ (.cons ⟨.uint32 _, trivial⟩ .nil)
          casted := by
            change _ = _ at hx
            rw [hx]
            exact .cons (Scalar.cast_canonical (Memory.scalarContext program.composites)
                (target := UIntHeaderClight.uint32Type) (value := .int a.1) (memory := x.memory)
                rfl)
              (.cons (Scalar.cast_canonical (Memory.scalarContext program.composites)
                (target := UIntHeaderClight.uint32Type) (value := .int a.2) (memory := x.memory)
                rfl)
                .nil) },
        ⟨fun d member named => by
            rw [List.mem_singleton.1 member] at named
            exact absurd named (by decide),
          Source.closedCall_prim (.row rfl)⟩,
        fun _ _ _ _ _ _ ⟨representation, _⟩ => by cases representation; rfl⟩⟩

/-- `CallResultType.checkExtern` accepts the call of `UInt32.add` in `addOne` with its type
`UInt32`. -/
theorem checkExtern_add :
    CallResultType.checkExtern [declaration] ``UInt32.add (.const ``UInt32 []) = true := by
  decide +kernel

/-- The conversion of a `UInt32` to a `Float`, which Lean's compiler compiles to a call of the
extern `UInt32.toFloat`. -/
def toFloatOf (x : UInt32) : Float := x.toFloat

certilean_record toFloatOf

/-- The impure declaration of `toFloatOf`: the call `_x.1 := UInt32.toFloat x`, which it
returns. -/
def toFloatDeclaration : Decl .impure where
  name := ``toFloatOf
  levelParams := []
  type := .const ``Float []
  params := #[parameter]
  value := .code
    (.let { fvarId := ⟨.num `_uniq 2⟩, binderName := .num `_x 1, type := .const ``Float [],
            value := .fap ``UInt32.toFloat #[.fvar ⟨.num `_uniq 1⟩] }
      (.return ⟨.num `_uniq 2⟩))
  inlineAttr? := none

/-- The recording holds the impure declaration Lean's compiler stores for `toFloatOf`. -/
theorem toFloat_localDeclarations_eq :
    toFloatOf.certified.record.localDeclarations = #[toFloatDeclaration] := by
  kernel_rfl

/-- The header row for `UInt32.toFloat` gives the recorded result type. -/
theorem checkExtern_toFloat :
    CallResultType.checkExtern [toFloatDeclaration] ``UInt32.toFloat (.const ``Float []) =
      true := by
  decide +kernel

/-- A wrong result type and a conversion with no row are both rejected. -/
example :
    CallResultType.checkExtern [toFloatDeclaration] ``UInt32.toFloat (.const ``Float32 []) =
      false ∧
    CallResultType.checkExtern [toFloatDeclaration] ``Float.toUSize (.const ``USize []) =
      false := by
  decide +kernel

-- Arithmetic and precision conversions have theorems on bits. Check their exact names
-- and symbols, and require a registered header theorem for every other row.
run_meta do
  for name in Source.rowNames do
    let some row := Source.rowOf? name | throwError "{name} has no header row"
    if (← Tactic.Header.headerTheorem? name row.symbol).isSome then continue
    let some bits := Tactic.Header.Generate.floatRows.find? fun r =>
        r.function.1 == name && r.symbol == row.symbol
      | throwError "{name} has no header theorem at {row.symbol}"
    match bits with
    | .arithmetic .. | .neg .. | .convert .. =>
      unless (← getConstInfo bits.header).isTheorem do
        throwError "{bits.header} is not a theorem"
    | _ => throwError "{name} has no registered theorem at {row.symbol}"

end CertiLeanTest.Certify.HeaderCall
