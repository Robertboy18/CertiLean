/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Route.Numbers.Word

/-! # Calling and storing the result of `lean_uint64_to_nat` -/

@[expose] public section

namespace CertiLean.EndToEnd.NumberInit.Literal

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Header.Inline CertiLean.Tactic.Header.Inline.ToNat
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.SemanticBridge CertiLean.EmitC.RuntimeRefinement
open CertiLean.Runtime.Header.Inline CertiLean.Tactic.Header

open CertiLean.CompCert.V318.Concrete.Laws
local notation "ctx" => LP64ClightContext.context
local notation "obj" => RuntimeHeaderClight.objectPointerType ctx
local notation "wordName" => LP64ClightContext.sourceIdentifier "lean_uint64_to_nat"

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {entry world : BlockAllocation}
  {need : RouteConfig} {codes : Name → Value} {strings : Prop}
  {s : CertiLean.Runtime.State} {memory : Memory.State}
  {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}

/-- A generated word literal with bit 63 set allocates an MPZ. The exact
helper call and local assignment extend the block correspondence and
preserve all counts from the preceding initializers. -/
theorem store (boundary : WordProgramBoundary program)
    (framed : ghost.Framed) [ghost.headed.Route entry]
    (data : DataRuntimeIncludes runtime program ids)
    (big : ContractLayer.IncludesOf Contract.BigWord.bigUInt64.entries runtime ghost.headed)
    {direct : Direct.Context} {state : ToClight.State} {decl : LetDecl .impure}
    (dest : LetLocal direct ctx state decl)
    {n : Nat} (large : 2 ^ 63 ≤ n) (fits : n < UInt64.size)
    (object : Direct.isObjectType decl.type = true)
    (caller : Clight.Function)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (absent : locals wordName = none) {block : Block}
    (lookup : locals dest.generatedLocal.binding.identifier =
      some (block, dest.generatedLocal.binding.type))
    (rel : GeneratedFunctionStateRelation ids program.composites locals world s memory)
    (ready : WithCounts 0 (RouteTie need codes strings ghost.headed entry) world s memory) :
    let new := s.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)
    ∃ e : LetCallOutcome program runtime ids locals world s new.1 memory dest new.2,
      memory.PreservesExistingBlocks e.callMemory ∧
      WithCounts 0 (RouteTie need codes strings ghost.headed entry)
        e.laterAllocation (new.1.write decl.fvarId new.2) e.finalMemory ∧
      ∀ k, ∃ traces, ClightSemantics.Steps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.executing caller (literalCallClightStatement dest WordNatural.functionExpression
          [WordNatural.argument n] (WordNatural.fresh state)) k locals temps memory) traces
        (.executing caller .skip k locals
          (temps.set (WordNatural.fresh state).identifier e.resultValue) e.finalMemory) := by
  let w := UInt64.ofNat n
  have wn : w.toNat = n := UInt64.toNat_ofNat_of_lt' fits
  have run := uint64_returned (ids := ids) (memory := memory)
    ⟨within boundary, framed.headed, data, big, RouteTie.satisfiable rel.runtime ready⟩ w
  rw [wn] at run
  obtain ⟨v, after, kept, result, call⟩ := run
  obtain ⟨b, rfl, _⟩ := result.2 large
  obtain ⟨later, ext, paired, related, counts⟩ := allocated framed rel ready large kept result
  have ty := letObjectDestinationType dest object
  have slot : locals dest.generatedLocal.binding.identifier = some (block, obj) := by
    simpa only [ty] using lookup
  have left : ToClight.localExpr dest.generatedLocal.binding =
      .variable dest.generatedLocal.binding.identifier obj := by
    rw [ToClight.localExpr, dest.generatedLocal.kind, ty]
  let pointer := Value.pointer b Offset.zero
  obtain ⟨stored, assign, _⟩ := WordProgramBoundary.storeObjectResult (runtime := runtime)
    rel.callerLocals slot kept pointer trivial
  have write : Memory.assign program.composites dest.generatedLocal.binding.type
      after block Offset.zero .full pointer stored := by simpa only [ty] using assign
  have final := paired.writeAssignLocal slot decl.fvarId
    (s.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).2 assign
  refine ⟨{
    evaluatedRead_eq := fun _ => rfl
    byValue := by rw [ty]; exact .pointer _ _
    casted := by rw [ty]; exact fun _ => rfl
    initialRelation := rel
    block := block
    callMemory := after
    finalMemory := stored
    laterAllocation := later
    resultValue := pointer
    frame := kept.preservesReservedBlocks
      (fun _ ⟨_, _, h⟩ => rel.callerLocals.blockValid h)
    destinationLookup := lookup
    assignment := write
    allocationExtension := ext
    finalRelation := final
    valueRelated := related
  }, kept, ?_, ?_⟩
  · exact RouteStep.withCounts_keepsLetAssign (RouteTie.step (projectionIds := ids) framed.headed)
      _ List.mem_cons_self paired.runtime final.runtime rfl (.refl _) (.refl _) lookup write counts
  · intro k
    let tmp := (WordNatural.fresh state).identifier
    let waiting := ClightSemantics.Continuation.sequence (model := clightModel program runtime)
      (.assign (ToClight.localExpr dest.generatedLocal.binding) (.tempVariable tmp obj)) k
    obtain ⟨steps, returned⟩ := call caller tmp locals temps waiting
    obtain ⟨resolved⟩ := boundary.wordCallResolution runtime locals temps memory absent n
    exact ⟨_, ClightSemantics.Steps.sequence_skip_resolved_call_result_assign
      (left := ToClight.localExpr dest.generatedLocal.binding) (continuation := k)
      (result := tmp) (converted := pointer) resolved returned
      (by rw [left]; exact .local slot) (by rw [left]; rfl) (by rw [left]; exact assign)⟩

end CertiLean.EndToEnd.NumberInit.Literal
