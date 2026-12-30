/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Header

/-!
# Actual prototypes and calls in a persistent reader

Each operation checks the original source declaration, its complete erased call
shape and the external prototype installed in this program. Missing declarations
have no bindings. The table is used only in frames whose calls come from these
primitives and the checked declarations of the file.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Source.Model.PersistentRef

namespace CertiLean.Tactic.Certify.PersistentRef

open Contract.RefCell

/-- Look up the operation in the actual program. Both operations return objects. -/
def bindings (program : CheckedProgram) : CheckedTable.Bindings Op where
  fundef op := functionAt program.input.definitions
    (LP64ClightContext.sourceIdentifier (table.symbol op))
  resultScalar _ := none

variable {program : CheckedProgram} {rt : Runtime.Interface}
  {need : RouteConfig} {excluded : List Name} {ghost : MpzGhost}
  {P : List (Decl .impure)} {ids : ProjectionHeaderClight.Identifiers}
  {context : Direct.Context} {caller : Clight.Function}
  {p : CertiLean.Runtime.Primitives} {R : Source.CallRel (CertiLean.Runtime.model p)}
  {codes : Name → Value} {base : BlockAllocation} {strings : Prop}

/-- Every selected symbol is bound to the original external, including the exact signature. -/
theorem prototype (defined : TablesDefined need program excluded)
    (op : Op) (id : Clight.Ident) (fn : Clight.Fundef)
    (symbol : LP64ClightContext.context.identifier (table.symbol op) = some id)
    (member : (id, .function fn) ∈ program.input.definitions) :
    fn = (entry op.base).fundef := by
  rcases defined.runtimeCalls (.fixed .refs) with none | checked
  · exact absurd member (not_mem_of_definesAny none
      (List.mem_map_of_mem (f := Source.Model.RefOp.symbol) op.base.mem_all) symbol)
  · exact CertiLean.EndToEnd.tableDefines .refs RefCall.callee defined.nodup checked
      op.base id fn symbol member

/-- Run any checked occurrence of these actions, with all ABI arguments in their recorded order. -/
theorem calls (framed : ghost.Framed) (survives : need.survives = true)
    (defined : TablesDefined need program excluded)
    (contracts : ContractLayer.IncludesOf entries rt ghost.headed)
    (closed : ∀ f args s t v, R f args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model p) P (p.withTable table).call
        Source.Model.enter Source.Model.leave f args s t v) :
    TableCallsRefineAt table
      (WithCounts 0 (Along (RouteTie need codes strings ghost.headed base)))
      program rt ids P p context caller R := by
  refine TableCallsRefineAt.of_runs (q := p) (fun op => (entry op.base).fundef)
    (fun op => (entry op.base).spec.arguments) (fun _ => ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => ?_) (fun _ _ _ _ _ => id) (prototype defined) closed ?_
  · obtain ⟨_, _, _, _, _, _, _, run⟩ := step
    exact reads run
  · intro op _ _ _ _ _ _ _ _ _ step typed
    exact ((entryRefines framed survives step).externalCallRunAt contracts (action_mem op) typed
      ).fundefCallRunAt _ _

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
    LP64ClightContext.context runtimeHeader main}
  {functions : Name → Option Clight.Function}
  {callee : JoinedCallee program rt}
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {tails joins : Bool} {checked : List (Decl .impure)}
  {gives : Source.Model.ForeignAnswers} {fieldReads : CertiLean.Runtime.DeleteReads}

/-- The call rule for any live counted frame of the reader, including its suffix. -/
theorem provides
    {frame : BodyFrame certified program rt ids P (p.withTable table) functions callee
      pointers cells tails joins need.drops need.tags need.scalars need.closures excluded checked
      gives codes (Along (RouteTie need codes strings ghost.headed base))}
    (framed : ghost.Framed) (survives : need.survives = true)
    (defined : TablesDefined need program excluded)
    (contracts : ContractLayer.IncludesOf entries rt ghost.headed)
    (absent : ∀ op args s t v, ¬ p.call (table.name op) args s t v)
    (closed : ∀ f args s t v, frame.R f args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model p) P (p.withTable table).call
        Source.Model.enter Source.Model.leave f args s t v) :
    CheckedTable.Witness.CallsIn (bindings program) table frame fieldReads := by
  intro op d next ambient _ _ accepted rest
  unfold CheckedTable.Bindings.check at accepted
  split at accepted
  · rename_i fn found
    have member := mem_of_functionAt found
    intro _ _ ready _ _ same _
    refine CheckedTable.step (primitives := p)
      (frame.run.keeps.withCounts 0) frame.safe (absent op) closed
      (calls framed survives defined contracts closed) ?_ defined.nodup member member accepted
      (rest ready.letDecl_next same)
    intro typed _ _ _ v step
    obtain ⟨_, _, _, _, _, _, _, run⟩ := step
    have object := Step.object run
    cases v with
    | heap => exact .heap _ _ typed
    | tagged => exact .tagged _ _ typed
    | scalar => exact object.elim
  · cases accepted

end CertiLean.Tactic.Certify.PersistentRef
