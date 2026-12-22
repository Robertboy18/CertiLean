/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Simulation.Concrete.Body.ByteArrayCheck
import CertiLean.Simulation.Concrete.Body.FloatCheck
import CertiLean.Simulation.Concrete.Body.IPCheck
import CertiLean.Simulation.Concrete.Body.ByteWriteCheck
import CertiLean.Simulation.Concrete.Body.NumberCheck

/-!
# Selecting a checked table

Each selected profile supplies evidence that definition names are distinct. The check
uses only the selector, so agreeing profiles make the same choice.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

open CertiLean.Source.Model (RuntimeTable)

/-- The result kind checked by each table. -/
def _root_.CertiLean.Source.Model.RuntimeTable.resultScalar : (kind : RuntimeTable) →
    kind.Op → Option Name
  | .bytes => Source.Model.ByteArrayOp.resultScalar
  | .floats => Source.Model.FloatOp.resultScalar
  | .writes => Source.Model.ByteWriteOp.resultScalar
  | .numbers => Source.Model.NumberOp.resultScalar
  | .ip => fun _ => none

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

/-- With no runtime table selected, this check accepts no calls. -/
def checkRuntimeCall (selection : Option RuntimeTable) {program : CheckedProgram}
    {runtime : Runtime.Interface} (callee : GeneratedCallee program runtime)
    (P : List (Decl .impure)) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  selection.any fun kind => kind.checkCall kind.resultScalar program callee P declaration next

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
  {callee : GeneratedCallee program runtime} {counted : Bool}
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {tails drops : Bool}

/-- The selector carries the non-duplication proof required by the generic rule. -/
theorem checkRuntimeCall_sound
    {selection : Option (RuntimeTable × PLift ((program.input.definitions.map Prod.fst).Nodup))}
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : checkRuntimeCall (selection.map Prod.fst) callee P declaration next = true)
    (nextReady :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops next) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops (.let declaration next) := by
  rcases selection with _ | ⟨kind, ⟨nodup⟩⟩
  · cases checked
  · exact kind.checkCall_sound kind.resultScalar kind.generatedValueType nodup externCalls
      checked nextReady

end

end CertiLean.CompCert.V318.Concrete.Runtime
