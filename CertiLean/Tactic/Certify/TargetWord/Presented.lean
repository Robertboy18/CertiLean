/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.TargetWord.Call
public import CertiLean.Tactic.Certify.Route.Claim
public import CertiLean.EndToEnd.Closing.Ground
import all CertiLean.Tactic.Certify.TargetWord.Header

/-! # Calling the actual word definitions during initialization

For an external call, check the symbol and all parameter positions. The
same internal function computes ordinary steps and target steps. This
lets the ordinary body proof handle both without a host-width premise.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay.SizeWord

open Lean Lean.Compiler.LCNF CertiLean.EmitC CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime (Primitives State Heap)

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers}
  {ctx : Direct.Context} {caller : Clight.Function} {decl : LetDecl .impure}

/-- A direct site uses a linked header definition. Its result has the
surface type of that row and all its arguments reach the C call. -/
structure Site (c : ErasedExternCallLet program ctx caller decl) : Prop where
  linked : ∃ fn, c.fundef = .internal fn ∧ Header.HeaderLink c.name fn
  present : ∀ p ∈ c.parameters, DroppedParameter p = false
  result : CallResultType.checkExtern [] c.name decl.type = true

/-- A checked site denotes a primitive name even if it is never called. -/
theorem Site.named {c : ErasedExternCallLet program ctx caller decl} (ok : Site c) :
    c.name ∈ Source.primNames := by
  obtain ⟨row, _, found, _, _⟩ := ok.linked.choose_spec.2
  exact List.mem_append_right _ <| List.mem_cons_of_mem _ <|
    Source.rowOf?_mem (Header.rowOf?_of_rowBodyOf? found)

/-- Target replay preserves the type checked at the call site. -/
private theorem Step.typed {f : Name} {vs : List SourceValue} {s t : State}
    {v : SourceValue} {ty : Expr} (h : Step f vs s t v)
    (checked : CallResultType.checkExtern [] f ty = true) :
    GeneratedValueType v ty := by
  rcases h with standard | ⟨word, _⟩
  · exact CallResultType.of_prim checked standard
  obtain ⟨row, found, typed, _⟩ := runs word
  rw [CallResultType.checkExtern,
    CallResultType.externType?_of_rowOf? (Header.rowOf?_of_rowBodyOf? found),
    Bool.and_eq_true] at checked
  apply typed
  unfold Direct.ofImpureType
  rw [of_decide_eq_true checked.2]

/-- Both derivations preserve the local state and return the same
representation at every extension of the input allocation. -/
private theorem Step.computes {f : Name} {vs : List SourceValue} {s t : State}
    {v : SourceValue} {fn : Clight.Function} (h : Step f vs s t v)
    (link : Header.HeaderLink f fn) (program : CheckedProgram) (runtime : Runtime.Interface) :
    t = s ∧ ∀ (a : BlockAllocation) (args : List Value), a.ArgumentsRelation vs args →
      ∃ out, CertiLean.Runtime.Header.Inline.Computes program runtime fn args out ∧
        ∀ b : BlockAllocation, b.ValueRelation v out := by
  obtain ⟨row, ids, found, inj, rfl⟩ := link
  rcases h with standard | ⟨word, same⟩
  · obtain ⟨same, eq⟩ := Header.Prim.rowCall? (Header.rowOf?_of_rowBodyOf? found) standard
    exact ⟨same, fun _ _ rel => Header.computes_of_rowCall? found inj eq rel⟩
  obtain ⟨other, ok, _, result⟩ := runs word
  obtain rfl := Option.some.inj (found.symm.trans ok)
  exact ⟨same, result program runtime ids inj⟩

/-- A linked word operation satisfies the general presented-call rule
for every enclosing program and every heap relation stable under extension. -/
theorem Site.ready {c : ErasedExternCallLet program ctx caller decl}
    (ok : Site c) {P : List (Decl .impure)} (outside : ∀ d ∈ P, d.name ≠ c.name)
    {p : Primitives} (steps : ∀ ⦃vs s t v⦄, p.call c.name vs s t v → Step c.name vs s t v) :
    PresentedPrimitiveCall (runtime := runtime) ids P p c := by
  obtain ⟨fn, linked, link⟩ := ok.linked
  have named := ok.named
  refine {
    notArray := fun op eq => op.name_not_mem (eq.symm ▸ named)
    notNat := fun op eq => op.name_not_mem (eq.symm ▸ named)
    notExact := fun op eq => op.name_outside.1 (eq.symm ▸ named)
    notRuntime := fun family op eq => (family.name_outside op).1 (eq.symm ▸ named)
    resultTyped := fun _ _ _ _ h => (steps h).typed ok.result
    runs := ?_ }
  intro good keep args s t v h
  have params : c.parameterTypes = fn.parameters.map Prod.snd := by
    have sig := c.fundefTyped
    rw [linked] at sig
    simp only [ClightSemantics.fundefType, ClightSemantics.functionType] at sig
    exact (Clight.CType.function.inj sig).1.symm
  obtain ⟨rfl, result⟩ := (steps h.2).computes link program runtime
  refine ⟨fun _ => rfl, ?_⟩
  rw [linked, params, presentEntries_of_present ok.present]
  have typed : ModuleResultTyped P c.name v := by
    rintro ⟨d, mem, eq⟩
    exact absurd eq (outside d mem)
  exact (ClightCallRunAt.of_computes (projectionIds := ids) (good := good)
    (fun _ _ _ _ _ _ rel held ext pres => keep rel held ext pres) result typed).fundefCallRunAt

/-- Check the header and presentation of every word call in one direct
context, including calls in alternate branches and local joins. -/
structure Supports (program : CheckedProgram) (ctx : Direct.Context) : Prop where
  external : ∀ f ∈ wordNames, ∀ info, Direct.requireFunction ctx f = .ok info →
    info.callMode ≠ .ordinary
  site : ∀ {caller decl} (c : ErasedExternCallLet program ctx caller decl),
    c.name ∈ wordNames → Site c

/-- Reuse the body certificate at the same program, code and entry.
Only word calls acquire the additional target rule. -/
theorem Supports.body
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails joins tags scalars closures : Bool}
    {excluded : List Name}
    {checked : List (Decl .impure)}
    {env : JoinEnv} {code : Code .impure}
    {small : Bool} {globals : GlobalInfo}
    (checkedWords : Supports program callee.directContext)
    (outside : ∀ d ∈ P, d.name ∉ Source.primNames)
    (ready : RouteBodyReady certified program runtime ids P
      ((Source.Model.primsAt small).withPartialApply globals)
      functions callee pointers cells tails joins true tags scalars closures excluded checked env code) :
    RouteBodyReady certified program runtime ids P
      ((prims.withSmallTags small).withPartialApply globals)
      functions callee pointers cells tails joins true tags scalars closures excluded checked env code := by
  refine ready.map (fun _ node => ?_) rfl
  refine node.withPresented (call := Step) (applyClosure := prims.applyClosure)
    (fun f => decide (f ∈ wordNames)) ?_ ?_ ?_
  · rintro f changed args src dst v (step | ⟨word, _⟩)
    · exact step
    · exact absurd (mem_wordNames word) (of_decide_eq_false changed)
  · intro decl site active
    have ok := checkedWords.site site (of_decide_eq_true active)
    have sep : ∀ d ∈ P, d.name ≠ site.name := by
      intro d mem eq
      exact outside d mem (eq.symm ▸ ok.named)
    exact ⟨rfl, rfl, sep, ok.ready sep fun _ _ _ _ h => h⟩
  · intro f info active lookup mode
    exact absurd mode (checkedWords.external f (of_decide_eq_true active) info lookup)

/-- The usual function map together with a header link for each mapped
word operator provides the entire primitive simulation. -/
def Valid (need : RouteConfig) (ext : Bool) (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (fn : Name → Option Clight.Function) : Prop :=
  RouteFunctions need ext program base ids P fn ∧ Linked fn

/-- The word relation shares the exclusions of the portable map. -/
theorem primitiveCalls : Closing.Input.PrimitiveCalls prims Valid where
  named := Step.named
  outside h := h.1.outside
  runs h sep := refines h.1 sep h.2

end CertiLean.EndToEnd.CellReplay.SizeWord
