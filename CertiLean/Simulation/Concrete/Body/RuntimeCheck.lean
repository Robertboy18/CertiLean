/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Simulation.Concrete.Body.ByteArrayCheck
import CertiLean.Simulation.Concrete.Body.FloatCheck
import CertiLean.Simulation.Concrete.Body.IPCheck
import CertiLean.Simulation.Concrete.Body.ByteWriteCheck
import CertiLean.Simulation.Concrete.Body.NameCheck
import CertiLean.Simulation.Concrete.Body.NumberCheck
import CertiLean.Simulation.Concrete.Body.PanicCheck
import CertiLean.Simulation.Concrete.Body.RefCheck
import CertiLean.Simulation.Concrete.Body.StringChecks
import CertiLean.Simulation.Concrete.Body.Scalar.ExportCheck

/-!
# Selecting the checked tables

A profile selects a list of runtime tables and supplies evidence that definition names are distinct.
The check uses only the list, so agreeing profiles make the same choice.
-/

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
  | .panics | .refs | .stringWrites | .freshBytes | .arrayMarks => fun _ => none
  | .stringTests => fun _ => some ``UInt8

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
  | arrayMarks =>
      obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := step
      exact .heap _ _ typed
  | stringWrites =>
      rcases Source.Model.StringWriteOp.Step.effect (op := op) step with ⟨_, _, rfl⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, write⟩
      · exact .heap _ _ typed
      · cases write <;> exact .heap _ _ typed
  | freshBytes => exact Source.Model.FreshBytesOp.generatedValueType (op := op) typed step
  | stringTests => exact Source.Model.StringTestOp.generatedValueType (op := op) typed step

/-- Each system call returns an object, including a tagged immediate for an absent key. -/
def _root_.CertiLean.Source.Model.CallFamily.resultScalar : (kind : CallFamily) → kind.Op → Option Name
  | .fixed k => k.resultScalar
  | .answers => fun _ => none

theorem _root_.CertiLean.Source.Model.CallFamily.generatedValueType (kind : CallFamily)
    {op : kind.Op} {arguments state finalState result} {type : Expr}
    (typed : ExternResultType (kind.resultScalar op) type)
    (step : kind.table.Step op arguments state finalState result) :
    GeneratedValueType result type := by
  cases kind with
  | fixed k => exact k.generatedValueType typed step
  | answers =>
    change Source.Model.AnswerOp at op
    obtain ⟨arg, x, _, v, _, _, ok, _, _, _, eq⟩ := step
    obtain rfl : result = (x.run arg v).2 := (congrArg Prod.snd eq).symm
    cases op with
    | getenv =>
      rcases ok with rfl | ⟨_, _, rfl⟩
      · exact .tagged _ _ typed
      · exact .heap _ _ typed
    | now => obtain ⟨_, rfl⟩ := ok; exact .heap _ _ typed
    | metadata =>
      simp only [Source.Model.AnswerOp.Allowed] at ok
      split at ok
      · subst x; exact .heap _ _ typed
      · rcases ok with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact .heap _ _ typed
    | realpath =>
      simp only [Source.Model.AnswerOp.Allowed] at ok
      split at ok
      · subst x; exact .heap _ _ typed
      · rcases ok with ⟨_, rfl⟩ | rfl <;> exact .heap _ _ typed

/-- The `let` is a checked call of one of the selected runtime tables. With no selection this check
accepts no calls. -/
def checkFamilyCall (selection : Option (List CallFamily)) {program : CheckedProgram}
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    (P : List (Decl .impure)) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  selection.any fun kinds => kinds.any fun kind =>
    kind.checkCall kind.resultScalar program callee P declaration next

/-- The `let` is a checked call of one of the selected runtime tables. With no selection this check
accepts no calls. -/
def checkRuntimeCall (selection : Option (List RuntimeTable)) {program : CheckedProgram}
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    (P : List (Decl .impure)) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  checkFamilyCall (selection.map (List.map CallFamily.fixed)) callee P declaration next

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

/-- The selector carries the non-duplication proof required by the generic rule. -/
theorem checkFamilyCall_sound
    {selection : Option (List CallFamily ×
      PLift ((program.input.definitions.map Prod.fst).Nodup))}
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : checkFamilyCall (selection.map Prod.fst) callee P declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  rcases selection with _ | ⟨kinds, ⟨nodup⟩⟩
  · cases checked
  · obtain ⟨kind, -, checked⟩ := List.any_eq_true.mp checked
    exact kind.checkCall_sound kind.resultScalar kind.generatedValueType nodup externCalls
      checked nextReady
/-- The selector carries the non-duplication proof required by the generic rule. -/
theorem checkRuntimeCall_sound
    {selection : Option (List RuntimeTable ×
      PLift ((program.input.definitions.map Prod.fst).Nodup))}
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : checkRuntimeCall (selection.map Prod.fst) callee P declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  rcases selection with _ | ⟨kinds, nodup⟩
  · cases checked
  · exact checkFamilyCall_sound (selection := some (kinds.map CallFamily.fixed, nodup))
      externCalls checked nextReady

end

end CertiLean.CompCert.V318.Concrete.Runtime
