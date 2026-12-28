/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.Endpoint

/-!
# Emitted thunks returning boxed unit

The closure follows a forwarding wrapper to a nullary scalar constructor.
We check both actual declarations and evaluate both source bodies at the
two arguments supplied by an erased capture and `lean_box(0)`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

namespace Thunk

open CertiLean.Runtime (State)

/-- The erased capture and the single supplied argument. -/
def arguments : List SourceValue := [.tagged 0, .tagged 0]

/-- Binding both arguments starts the callee with fresh locals. -/
private def bound (s : State) (p q : Param .impure) :=
  ((Source.Model.enter s).write p.fvarId (.tagged 0)).write q.fvarId (.tagged 0)

/-- A scalar or a forwarding call that returns unit without touching
the heap can be followed by a return of its destination. -/
private theorem returned (p : CertiLean.Runtime.Primitives) (s : State) (d : LetDecl .impure)
    (eval : EvalLet (CertiLean.Runtime.model p) s d.type d.value s (.tagged 0)) :
    Exec (CertiLean.Runtime.model p) .empty s (.let d (.return d.fvarId))
      (.returned (.tagged 0) (s.write d.fvarId (.tagged 0))) := by
  refine .letStep eval (.return ?_)
  change (s.write d.fvarId (.tagged 0)).read d.fvarId = some (.tagged 0)
  simp [State.read_write]

/-- Evaluate the inner body by the `closedCall` rule for its declaration.
Only zero-field constructors with index zero pass this check. -/
private theorem inner {P : List (Decl .impure)} (decl : Decl .impure)
    (member : decl ∈ P) (p q : Param .impure) (d : LetDecl .impure) (info : CtorInfo)
    (params : decl.params.toList = [p, q])
    (body : decl.value = .code (.let d (.return d.fvarId)))
    (ctor : d.value = .ctor info #[]) (scalar : info.isScalar = true)
    (zero : info.cidx = 0) (s : State) :
    ((Source.Model.routePrims .none false).closeCalls P).call
      decl.name arguments s s (.tagged 0) := by
  intro R _ run
  let a := bound s p q
  refine run decl member _ body arguments s a (.tagged 0) (a.write d.fvarId (.tagged 0)) ?_ ?_
  · rw [params]
    rfl
  · apply returned { (Source.Model.routePrims .none false).withPartialApply
        (GlobalInfo.ofDecls P) with call := R } a d
    rw [ctor]
    refine .constructor .nil ?_
    change CertiLean.Runtime.ConstructorAllocation info [] a a (.tagged 0)
    simp [CertiLean.Runtime.ConstructorAllocation, scalar, zero]

/-- The two original declarations form the complete module of a forwarding
thunk. The wrapper body is the outer declaration's actual recorded code. -/
def members (outer inner : Closing.Input) := [outer.declaration, inner.declaration]

/-- The concrete source runtime used to verify this callback independently. -/
noncomputable def source (outer inner : Closing.Input) :=
  CertiLean.Runtime.model ((Source.Model.routePrims .none false).closeCalls (members outer inner))

/-- A terminating, typed invocation of the recorded forwarding wrapper
in every incoming state. The call returns unit and leaves the state alone. -/
structure Executes (outer inner : Closing.Input) : Prop where
  typed : ParametersTyped outer.declaration.params.toList arguments
  runs : ∀ s : State, ∃ entry final,
    bindParams (source outer inner) outer.declaration.params.toList arguments
      (Source.Model.enter s) = some entry ∧
    Exec (source outer inner) .empty entry outer.code (.returned (.tagged 0) final) ∧
    Source.Model.leave s final = s

/-- Check the parameters, the two calls' argument lists and all return
variables against the actual recorded function bodies. -/
theorem executes (outer innerDecl : Closing.Input)
    (p q a b : Param .impure) (call ctor : LetDecl .impure) (info : CtorInfo)
    (params : outer.declaration.params.toList = [p, q])
    (left : Direct.ofImpureType p.type = .ok .leanObjectPointer)
    (right : Direct.ofImpureType q.type = .ok .leanObjectPointer)
    (forward : outer.code = .let call (.return call.fvarId))
    (invocation : call.value = .fap innerDecl.declaration.name #[.fvar p.fvarId, .fvar q.fvarId])
    (innerParams : innerDecl.declaration.params.toList = [a, b])
    (body : innerDecl.declaration.value = .code (.let ctor (.return ctor.fvarId)))
    (value : ctor.value = .ctor info #[]) (scalar : info.isScalar = true) (zero : info.cidx = 0) :
    Executes outer innerDecl := by
  constructor
  · rw [params]
    exact .cons (.tagged 0 _ left) (.cons (.tagged 0 _ right) .nil)
  · intro s
    let entry := bound s p q
    refine ⟨entry, entry.write call.fvarId (.tagged 0), ?_, ?_, rfl⟩
    · rw [params]
      rfl
    · rw [forward]
      apply returned
      rw [invocation]
      have result := inner (P := members outer innerDecl) innerDecl.declaration
        (by exact List.mem_cons_of_mem _ List.mem_cons_self)
        a b ctor info innerParams body value scalar zero entry
      refine .fullApply (.cons (.fvar ?_) (.cons (.fvar ?_) .nil)) result
      · change entry.read p.fvarId = some (.tagged 0)
        simp [entry, bound, State.read_write]
      · change entry.read q.fvarId = some (.tagged 0)
        simp [entry, bound, State.read_write]

end Thunk

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
