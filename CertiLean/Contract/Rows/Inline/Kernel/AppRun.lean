/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.NewObjects
public meta import CertiLean.Contract.Rows.Inline.Kernel.AppBody
public import CertiLean.Contract.Rows.Inline.Kernel.AppBody
import all Lean.Expr

/-! The application constructor uses both inputs in order. Its only
callee is the checked 32-bit mixer. No heap layout or external function
contract is needed to compute the result. -/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.KernelData.App

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (t1 t2 t3 t4)

local notation "cName" => LP64ClightContext.sourceIdentifier

def inputs (f a : UInt64) : Reader :=
  declaredParameterValue? function.parameters [.long f, .long a]

variable {p : CheckedProgram} {rt : Runtime.Interface} {mem : Memory.State}
  {temps : TempEnvironment (clightModel p rt)} {f a : UInt64} {pending : List Statement}

private theorem left :
    HasValue p rt mem (inputs f a) temps first (.long f) := .first rfl

private theorem right :
    HasValue p rt mem (inputs f a) temps second (.long a) :=
  .second (by decide +kernel) rfl

abbrev Run (p : CheckedProgram) (rt : Runtime.Interface) (mem : Memory.State)
    (f a : UInt64) (s : Statement) (pending : List Statement)
    (temps : TempEnvironment (clightModel p rt)) :=
  BodyUpdates p rt function mem (.long (data f a)) s pending mem (inputs f a) temps

private theorem run_depth
    (rest : Run p rt mem f a .skip pending (temps.set t1 (.int (nextDepth f a).toUInt32))) :
    Run p rt mem f a setDepth pending temps := by
  have d := depth_read (temps := temps) rfl
    (left (p := p) (rt := rt) (mem := mem) (f := f) (a := a))
  have e := depth_read (temps := temps) rfl
    (right (p := p) (rt := rt) (mem := mem) (f := f) (a := a))
  refine select_run rfl (lt16 rfl rfl d e) (more rfl e) (more rfl d) ?_
  by_cases h : depth f < depth a <;> simpa [nextDepth, increased, h] using rest

private theorem run_clamp
    (rest : Run p rt mem f a .skip pending
      ((temps.set t1 (.int (nextDepth f a).toUInt32)).set t2
        (.int (finalDepth f a).toUInt32))) :
    Run p rt mem f a clamp pending (temps.set t1 (.int (nextDepth f a).toUInt32)) := by
  let s := temps.set t1 (.int (nextDepth f a).toUInt32)
  have d : HasValue p rt mem (inputs f a) s (.tempVariable t1 uint16Type)
      (.int (nextDepth f a).toUInt32) := .temporary (ite_eq_left rfl)
  have c : HasValue p rt mem (inputs f a) s (.cast (.constInt 255 signedIntType) uint16Type)
      (.int 255) := .cast (.int _ _) fun _ => rfl
  refine select_run rfl (large16 rfl d) c d ?_
  by_cases h : 255 < nextDepth f a <;> simpa [finalDepth, h, s] using rest

private theorem run_range
    (rest : Run p rt mem f a .skip pending (temps.set t3 (.int (finalRange f a)))) :
    Run p rt mem f a setRange pending temps := by
  have u := range_read (temps := temps) rfl
    (left (p := p) (rt := rt) (mem := mem) (f := f) (a := a))
  have v := range_read (temps := temps) rfl
    (right (p := p) (rt := rt) (mem := mem) (f := f) (a := a))
  refine select_run rfl (lt32 rfl rfl u v) v u ?_
  by_cases h : range f < range a <;> simpa [finalRange, h] using rest

/-- Values of a Clight1 call to the complete wrapper, for arbitrary
metadata words including saturated depths and maximal ranges. -/
theorem reads (within : code.In p) (f a : UInt64) :
    Reads p rt mem function [.long f, .long a] (.long (data f a)) := by
  refine .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩ ?_
  intro temps
  refine .sequence <| run_depth <| .next <| .sequence <| run_clamp <| .next <|
    .sequence <| run_range <| .next <| .sequence <| .call
      ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
      (.cons (low32 rfl left) (fun _ => rfl) (.cons (low32 rfl right) (fun _ => rfl) .nil))
      ((MixHash.computes_mixHash32 (first := cName "h") (second := cName "k")
        (by decide +kernel) f.toUInt32 a.toUInt32).reads mem) <| .next <|
    .return (assembled left right (ite_eq_left rfl) ?_ ?_) fun _ => rfl
  · rfl
  · rfl

/-- The step of the opaque application word constructor. -/
def step : Step := fun vs s t result =>
  ∃ f a, vs = [.scalar (.uint64 f), .scalar (.uint64 a)] ∧
    t = s ∧ result = .scalar (.uint64 (data f a))

@[inline_row Lean.Expr.mkAppData]
theorem refines : Refines (.given ``Lean.Expr.mkAppData step) Untied code := by
  refine refines_of_reads untied_keeps (fun ⟨_, _, _, same, _⟩ => same) ?_ (by simp [code])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.untied
      ⟨[.scalar (.uint64 0), .scalar (.uint64 0)], _, _, ⟨0, 0, rfl, rfl, rfl⟩, by passes⟩)
  rintro p rt ids ghost within _ _ args s t result ⟨f, a, rfl, rfl, rfl⟩ reserved
    allocation m vs _ _ related
  have decode : Source.RowKind.words? [.uint64, .uint64]
      [.scalar (.uint64 f), .scalar (.uint64 a)] = some (f, a, ()) := rfl
  obtain rfl := Header.argumentValues_of_words? decode related
  exact ⟨_, reads within f a, .uint64 _, trivial⟩

end CertiLean.Tactic.Header.Inline.KernelData.App
