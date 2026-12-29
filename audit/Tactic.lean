/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import Lean.Elab.Tactic.Basic
import CertiLean.Source.Claim.Cut
import all Init.System.ST
import CertiLean.Tactic.Axioms

/-!
# A compilation specification for arbitrary Lean tactics

Expose the four state layers returned on success. On failure Lean exposes
the exception and world token. The caller supplies their representations.
-/

namespace CertiLean.Toolchain
open Lean Elab CertiLean.Source.Claim
open CertiLean.CompCert.V318 Concrete CertiLean.EmitC

/-- Run the actual tactic action through all four layers down to EIO. -/
def runTacticStack (t : Tactic.Tactic) (stx : Syntax)
    (tc : Tactic.Context) (ts : Tactic.State)
    (ec : Term.Context) (es : Term.State)
    (mc : Meta.Context) (ms : Meta.State)
    (cc : Core.Context) (cs : Core.State) :=
  Core.CoreM.run (Meta.MetaM.run (Term.TermElabM.run ((t stx tc).run ts) ec es) mc ms) cc cs

/-- A proof about the returned value or exception and a proof about the
final world suffice for the full result. Termination comes from the first
proof. Both observations can inspect the final heap, since a returned
pointer alone need not determine the elaborator state. -/
theorem checkTactic (t : Tactic.Tactic)
    (tc : Tactic.Context) (ts : Tactic.State)
    (ec : Term.Context) (es : Term.State)
    (mc : Meta.Context) (ms : Meta.State)
    (cc : Core.Context) (cs : Core.State)
    (p : CheckedProgram) (rt : Concrete.Runtime.Interface) (fn : Clight.Function)
    (I : Inputs Syntax (ClightCall p rt))
    (R : Outputs (ClightCall p rt)
      (Except Exception ((((Unit × Tactic.State) × Term.State) × Meta.State) × Core.State))
      (Value × Memory.State))
    (W : Outputs (ClightCall p rt) (ST.Internal.Void IO.RealWorld) (Value × Memory.State))
    (s : ST.Internal.Void IO.RealWorld)
    (r : TotalCorrect (clightMemorySystem p rt fn) I R
      (fun stx => match runTacticStack t stx tc ts ec es mc ms cc cs s with
        | .ok v _ => .ok v | .error e _ => .error e))
    (w : PartialCorrect (clightMemorySystem p rt fn).Run I W
      (fun stx => match runTacticStack t stx tc ts ec es mc ms cc cs s with
        | .ok _ u | .error _ u => u)) :
    TotalCorrect (clightMemorySystem p rt fn) I (R.est W)
      (fun stx => runTacticStack t stx tc ts ec es mc ms cc cs s) := by
  apply totalCorrect_joint_iff.mpr
  refine ⟨⟨?_, r.2⟩, ?_⟩
  · intro a x hx y hy
    have h := r.1 a x hx y hy
    cases he : runTacticStack t a tc ts ec es mc ms cc cs s <;> simp only [he] at h ⊢ <;> exact h
  · intro a x hx y hy
    have h := w a x hx y hy
    cases he : runTacticStack t a tc ts ec es mc ms cc cs s <;> simp only [he] at h ⊢ <;> exact h

#assert_axioms checkTactic

/-- For a macro whose result is represented by the return value alone,
reuse that proof and check the final state in the same execution. Exceptions
retain their state. No determinism assumption is needed. -/
theorem checkMacro (expand : Macro) (ctx : Macro.Context) (s : Macro.State)
    (p : CheckedProgram) (rt : Concrete.Runtime.Interface) (fn : Clight.Function)
    (I : Inputs Syntax (ClightCall p rt))
    (R : Outputs (ClightCall p rt) (Except Macro.Exception Syntax) Value)
    (W : Outputs (ClightCall p rt) Macro.State (Value × Memory.State))
    (r : TotalCorrect (clightSystem p rt fn) I R (fun stx =>
      match expand stx ctx s with
      | .ok a _ => .ok a
      | .error e _ => .error e))
    (w : PartialCorrect (clightMemorySystem p rt fn).Run I W (fun stx =>
      match expand stx ctx s with
      | .ok _ u | .error _ u => u)) :
    TotalCorrect (clightMemorySystem p rt fn) I ((R.comap Prod.fst).eState W)
      (fun stx => expand stx ctx s) := by
  apply totalCorrect_joint_iff.mpr
  constructor
  · apply (clightSystem_projection p rt fn).totalCorrect_iff.mpr
    refine ⟨?_, r.2⟩
    intro a x hx y hy
    have h := r.1 a x hx y hy
    cases he : expand a ctx s <;> simp only [he] at h ⊢ <;> exact h
  · intro a x hx y hy
    have h := w a x hx y hy
    cases he : expand a ctx s <;> simp only [he] at h ⊢ <;> exact h

#assert_axioms checkMacro

/-- A macro is determined by its behavior on all syntax, contexts and states,
including the state returned on error. -/
def observeMacro (expand : Macro) (u : Macro.Context × Macro.State) (stx : Syntax) :=
  expand stx u.1 u.2

theorem observeMacro_injective : Function.Injective observeMacro := by
  intro f g h
  funext stx ctx st
  exact congrFun (congrFun h (ctx, st)) stx

/-- A returned macro can now be used at any context, any state and any syntax.
The argument representation for the call must be available at the very memory
returned by the producer. The two premises for expansion are those of `checkMacro`. -/
theorem checkReturnedMacro {A V : Type} (f : A → Macro)
    (p : CheckedProgram) (rt : Concrete.Runtime.Interface) (make invoke : Clight.Function)
    (I : Inputs A (ClightCall p rt)) (O : Outputs (ClightCall p rt) V (Value × Memory.State))
    (g : A → V) (produce : TotalCorrect (clightMemorySystem p rt make) I O g)
    (bind : ClightCall p rt → Value × Memory.State → Macro.Context × Macro.State →
      Option (Inputs Syntax (ClightCall p rt)))
    (R : Outputs (ClightCall p rt) (Except Macro.Exception Syntax) Value)
    (W : Outputs (ClightCall p rt) Macro.State (Value × Memory.State))
    (calls : ∀ a x, I.Rep a x → ∀ y, (clightMemorySystem p rt make).Run x y →
      O.Rep x (g a) y → ∀ u, ∃ args, bind x y u = some args ∧
        TotalCorrect (clightSystem p rt invoke) args R (fun stx =>
          match observeMacro (f a) u stx with
          | .ok v _ => .ok v | .error e _ => .error e) ∧
        PartialCorrect (clightMemorySystem p rt invoke).Run args W (fun stx =>
          match observeMacro (f a) u stx with
          | .ok _ s | .error _ s => s)) :
    TotalCorrect (clightMemorySystem p rt make) I
      (Outputs.byApplication (fun _ _ _ => clightMemorySystem p rt invoke) bind
        (fun _ => (R.comap Prod.fst).eState W) observeMacro observeMacro_injective) f := by
  apply produce.byApplication
  intro a x hx y hy h u
  obtain ⟨args, found, value, state⟩ := calls a x hx y hy h u
  exact ⟨args, found, checkMacro (f a) u.1 u.2 p rt invoke args R W value state⟩

#assert_axioms checkReturnedMacro

/-- One invocation certificate covers all captured environments, contexts
and initial states of a family of macros. The remaining obligation concerns
the layout of the arguments passed to the invocation, including its memory. -/
theorem checkCapturedMacro {A V : Type} (f : A → Macro)
    (p : CheckedProgram) (rt : Concrete.Runtime.Interface) (make invoke : Clight.Function)
    (I : Inputs A (ClightCall p rt)) (O : Outputs (ClightCall p rt) V (Value × Memory.State))
    (g : A → V) (produce : TotalCorrect (clightMemorySystem p rt make) I O g)
    (bind : ClightCall p rt → Value × Memory.State → Macro.Context × Macro.State →
      Option (Inputs Syntax (ClightCall p rt)))
    (J : Inputs (A × (Macro.Context × Macro.State) × Syntax) (ClightCall p rt))
    (R : Outputs (ClightCall p rt) (EStateM.Result Macro.Exception Macro.State Syntax)
      (Value × Memory.State))
    (entry : TotalCorrect (clightMemorySystem p rt invoke) J R
      (fun input => observeMacro (f input.1) input.2.1 input.2.2))
    (pack : ∀ a x, I.Rep a x → ∀ y, (clightMemorySystem p rt make).Run x y →
      O.Rep x (g a) y → ∀ u, ∃ args, bind x y u = some args ∧
        ∀ stx z, args.Rep stx z → J.Rep (a, u, stx) z) :
    TotalCorrect (clightMemorySystem p rt make) I
      (Outputs.byApplication (fun _ _ _ => clightMemorySystem p rt invoke) bind
        (fun _ => R) observeMacro observeMacro_injective) f := by
  apply produce.byCallee entry
  intro a x hx y run h u
  obtain ⟨args, found, valid⟩ := pack a x hx y run h u
  exact ⟨args, found, fun stx z hz => ⟨(a, u, stx), valid stx z hz, rfl⟩⟩

#assert_axioms checkCapturedMacro

section

variable {A B C X Q Y ε σ : Type}
    {S : StepSystem X Q Y} {stop : X → Q → Prop} {I : Inputs A X}
    {R : Outputs X (Except ε B) Q} {W : Outputs X (ST.Internal.Void σ) Q}
    {O : Outputs X (EST.Out ε σ C) Y}
    {f : A → EST ε σ B} {g : A → B → EST ε σ C}
    {s : A → ST.Internal.Void σ}

/-- The success path runs the continuation from the returned token. The failure
path propagates the exception together with its own token. No equation on an
erased argument is inferred from the compiled layout. -/
theorem checkESTBind
    (first : TotalCorrect (S.cut stop) I (R.est W) (fun a => f a (s a)))
    (ok : ∀ a x, I.Rep a x → ∀ q b t, (S.cut stop).Run x q →
      R.Rep x (.ok b) q → W.Rep x t q → S.Meets x q (O.Rep x (g a b t)))
    (err : ∀ a x, I.Rep a x → ∀ q e t, (S.cut stop).Run x q →
      R.Rep x (.error e) q → W.Rep x t q → S.Meets x q (O.Rep x (.error e t))) :
    TotalCorrect S I O (fun a => EST.bind (f a) (g a) (s a)) := by
  let k : A → EST.Out ε σ B → EST.Out ε σ C := fun a r => match r with
    | .ok b t => g a b t
    | .error e t => .error e t
  have eq : (fun a => EST.bind (f a) (g a) (s a)) = (fun a => k a (f a (s a))) := by
    funext a
    unfold EST.bind
    cases f a (s a) <;> rfl
  rw [eq]
  apply (first.cut_iff k).mpr
  intro a x hx q r run h
  cases r with
  | ok b t => exact ok a x hx q b t run h.1 h.2
  | error e t => exact err a x hx q e t run h.1 h.2

#assert_axioms checkESTBind

end

section

open Concrete.Laws ClightSemantics
variable {p : CheckedProgram} {rt : Concrete.Runtime.Interface}
local notation "M" => clightModel p rt

/-- An invocation can forward a certified action's result directly. When
the caller has no locals and the cast preserves the represented value,
the suffix returns the callee's entire outcome, including its memory. -/
theorem callForward {A B : Type} {f : A → B}
    {callee caller : Clight.Function} {x : ClightCall p rt}
    {J : Inputs A (ClightCall p rt)} {V : Outputs (ClightCall p rt) B (Value × Memory.State)}
    {a : A} {args : List Value} {mem : Memory.State}
    (cert : TotalCorrect (clightMemorySystem p rt callee) J V f)
    (valid : J.Rep a ⟨args, mem, .stop⟩)
    (dst : Clight.Ident) (temps : TempEnvironment M)
    (cast : ∀ v m, V.Rep ⟨args, mem, .stop⟩ (f a) (v, m) →
      (M).cast v callee.returnType caller.returnType m = some v) :
    (clightMemorySystem p rt caller).Meets x
      (.calling (.internal callee) args
        (.call (some dst) caller (emptyLocalEnvironment M) temps
          (.sequence (.return (some (.tempVariable dst callee.returnType)))
            x.continuation.callContinuation)) mem)
      (V.Rep ⟨args, mem, .stop⟩ (f a)) := by
  apply StepSystem.Meets.of_call cert valid (some dst) (emptyLocalEnvironment M) temps
    (.sequence (.return (some (.tempVariable dst callee.returnType))) .stop)
  intro v m h
  refine StepSystem.Meets.of_return (.temp ?_) (cast v m h) ?_ h
  · simp [setOptionalTemp, TempEnvironment.set]
  · rfl

#assert_axioms callForward

end

end CertiLean.Toolchain
