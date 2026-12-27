/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Body.ByteArrayCheck
public import CertiLean.Simulation.Concrete.Body.ByteWriteCheck
public import CertiLean.Simulation.Concrete.Body.FloatCheck
public import CertiLean.Simulation.Concrete.Body.IPCheck
public import CertiLean.Simulation.Concrete.Body.NameCheck
public import CertiLean.Simulation.Concrete.Body.NumberCheck
public import CertiLean.Simulation.Concrete.Body.PanicCheck
public import CertiLean.Simulation.Concrete.Body.RefCheck
public import CertiLean.Simulation.Concrete.Body.Scalar.ExportCheck
public import CertiLean.Simulation.Concrete.Body.StringChecks

/-!
# Selecting the checked tables

A profile selects a list of runtime tables and the listing of the program (`Listing`) in which the
check looks up their C names, so profiles that agree on both make the same choice.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

open CertiLean.Source.Model (RuntimeTable CallFamily)

/-- The result kind checked by each table. -/
def _root_.CertiLean.Source.Model.RuntimeTable.resultScalar : (kind : RuntimeTable) →
    kind.Op → Option Name
  | .bytes => Source.Model.ByteArrayOp.resultScalar
  | .floats => Source.Model.FloatOp.resultScalar
  | .writes => Source.Model.ByteWriteOp.resultScalar
  | .numbers => Source.Model.NumberOp.resultScalar
  | .ip => fun _ => none
  | .scalars => Source.Model.ScalarOp.resultScalar
  | .names => Source.Model.NameOp.resultScalar
  | .panics | .refs | .stringWrites | .freshBytes | .arrayMarks | .allocations | .promises | .waits => fun _ => none
  | .stringTests => fun _ => some ``UInt8
  | .owners => fun op =>
      match (op : Source.Model.OwnedOp) with
      | .exclusive => some ``UInt8
      | .setBang => none

/-- The tables supply the result kind of every source step. -/
theorem _root_.CertiLean.Source.Model.RuntimeTable.generatedValueType (kind : RuntimeTable)
    {op : kind.Op} {arguments state finalState result} {type : Expr}
    (typed : ExternResultType (kind.resultScalar op) type)
    (step : kind.table.Step op arguments state finalState result) :
    GeneratedValueType result type := by
  cases kind with
  | bytes => exact Source.Model.ByteArrayOp.generatedValueType (op := op) typed step
  | floats => exact Source.Model.FloatOp.generatedValueType (op := op) typed step
  | writes => exact Source.Model.ByteWriteOp.generatedValueType (op := op) typed step
  | numbers => exact Source.Model.NumberOp.generatedValueType (op := op) typed step
  | ip => exact Source.Model.IPOp.generatedValueType (op := op) typed step
  | scalars => exact Source.Model.ScalarOp.generatedValueType (op := op) typed step
  | names => exact Source.Model.NameOp.generatedValueType (op := op) typed step
  | panics => exact Source.Model.PanicOp.generatedValueType (op := op) typed step
  | refs => exact Source.Model.RefOp.generatedValueType (op := op) typed step
  | allocations =>
      obtain ⟨_, -, -, -, rfl⟩ := step
      exact .heap _ _ typed
  | owners =>
      change Source.Model.OwnedOp at op
      cases op with
      | exclusive =>
        obtain ⟨-, _, rfl⟩ := Source.Model.OwnerOp.Step.result (op := .exclusive) step
        obtain rfl : type = .const ``UInt8 [] := typed
        exact .scalar _
      | setBang =>
        obtain ⟨_, _, _, _, -, store⟩ := step
        rcases Source.Model.ArrayOp.countedSet_iff.mp store with ⟨-, rfl⟩ | ⟨_, _, -, -, rfl⟩ <;>
          exact .heap _ _ typed
  | arrayMarks =>
      obtain ⟨_, rfl⟩ := Source.Model.ArrayHeaderOp.Step.heap (op := op) step
      exact .heap _ _ typed
  | promises => exact .of_isObject (Source.Model.PromiseOp.Step.isObject (op := op) step) typed
  | waits => exact .of_isObject (Source.Model.WaitOp.Step.isObject (op := op) step) typed
  | stringWrites =>
      rcases Source.Model.StringWriteOp.Step.effect (op := op) step with ⟨_, _, rfl⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, write⟩
      · exact .heap _ _ typed
      · cases write <;> exact .heap _ _ typed
  | freshBytes => exact Source.Model.FreshBytesOp.generatedValueType (op := op) typed step
  | stringTests => exact Source.Model.StringTestOp.generatedValueType (op := op) typed step

/-- The declared result of a foreign call is a scalar or an object. -/
def _root_.CertiLean.Source.Model.CallFamily.resultScalar : (kind : CallFamily) → kind.Op → Option Name
  | .fixed k => k.resultScalar
  | .foreign row => fun _ => match row.1.result with
    | .scalar kind _ => some kind.typeName
    | _ => none

/-- No foreign call returns a scalar at one constructor and an object at another. -/
private theorem foreign_boxed (row : Source.Model.ForeignOp) :
    ((row.1.result matches .scalar ..) || row.1.result.boxed) = true :=
  Source.Model.ForeignOp.check
    (p := fun c => (c.result matches .scalar ..) || c.result.boxed) (by decide +kernel) row

theorem _root_.CertiLean.Source.Model.CallFamily.generatedValueType (kind : CallFamily)
    {gives : Source.Model.ForeignAnswers} {op : kind.Op} {arguments state finalState result}
    {type : Expr} (typed : ExternResultType (kind.resultScalar op) type)
    (step : kind.Step gives op arguments state finalState result) :
    GeneratedValueType result type := by
  obtain ⟨_, -, ⟨-, own, -⟩, -, -, -, same⟩ := step.beside
  rw [same] at own
  cases kind with
  | fixed k => exact k.generatedValueType typed own
  | foreign row =>
    have boxed := foreign_boxed row
    rw [Source.Model.CallFamily.resultScalar] at typed
    split at typed
    next kind _ eq =>
      obtain ⟨n, rfl⟩ := Source.Model.ForeignCall.StepWith.isScalar own eq
      have typed : type = .const kind.typeName [] := typed
      subst typed
      cases kind <;> exact .scalar _
    next other =>
      have object := Source.Model.ForeignCall.StepWith.isObject own ((Bool.or_eq_true_iff.mp boxed).resolve_left
        fun scalar => by split at scalar <;> simp_all)
      cases result with
      | heap => exact .heap _ _ typed
      | tagged => exact .tagged _ _ typed
      | scalar => exact object.elim

/-- The `let` is a checked call of one of the selected runtime tables. With no selection this check
accepts no calls. -/
def checkFamilyCall {program : CheckedProgram}
    (selection : Option (List CallFamily × Listing program))
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    (P : List (Decl .impure)) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  selection.any fun selected => selected.1.any fun kind =>
    kind.checkCall kind.resultScalar selected.2 callee P declaration next

/-- The `let` is a checked call of one of the selected runtime tables. With no selection this check
accepts no calls. -/
def checkRuntimeCall {program : CheckedProgram}
    (selection : Option (List RuntimeTable × Listing program))
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    (P : List (Decl .impure)) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  checkFamilyCall (selection.map fun selected => (selected.1.map CallFamily.fixed, selected.2))
    callee P declaration next

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : JoinedCallee program runtime} {counted : Bool}
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {tails drops applies : Bool}

/-- A checked call of a selected runtime table before a certified body is certified. -/
theorem checkFamilyCall_sound {selection : Option (List CallFamily × Listing program)}
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : checkFamilyCall selection callee P declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  rcases selection with _ | ⟨kinds, listing⟩
  · cases checked
  · obtain ⟨kind, -, checked⟩ := List.any_eq_true.mp checked
    exact kind.checkCall_sound kind.resultScalar kind.generatedValueType listing externCalls
      checked nextReady

/-- A checked call of a selected runtime table before a certified body is certified. -/
theorem checkRuntimeCall_sound {selection : Option (List RuntimeTable × Listing program)}
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : checkRuntimeCall selection callee P declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) :=
  checkFamilyCall_sound externCalls checked nextReady

end

end CertiLean.CompCert.V318.Concrete.Runtime
