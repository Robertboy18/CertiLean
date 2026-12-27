/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.WarmBinary.Execute
public import CertiLean.EndToEnd.Closing.Once
public import CertiLean.Tactic.Certify.Arithmetic.WarmResult

/-!
# Total correctness of the `Int` scaling wrappers at the dispatcher

`Scale.WarmTotal` is the total correctness form of `Scale.WarmReturns` at `EndToEnd.dispatcher`: in one
warm memory of the form that `Scale.FromInitialized` states, chosen before any input, every
execution of `fn` from an input in `op.inputs c` ends and returns the tagged word of `f x`
(`TotalCorrect`). `Scale.total` proves it from `Scale.WarmReturns` (for the
initialization witness), the membership of the once cell that stores the tagged `c`, the slice of
the `lean.h` function of the operation (`Scale.Op.header`: `lean_int_mul`, `lean_int_div` or
`lean_int_ediv`), the internal `lean_unbox`, the shape of the wrapper (`WarmBinary.Ready`) and
determinism of the Clight system at the dispatcher from the stop continuation. The run is
`WarmBinary.Ready.execute` on `Scale.Op.computes`, the `Computes` theorem of that function on small
operands with a small result.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.Scale
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Laws Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd CertiLean.Source CertiLean.Source.Model CertiLean.Source.Claim
open CertiLean.Tactic.Header WarmBinary IntArithRun

/-- The signed operation selected by the compiled call. -/
def Op.header : Op → IntArithClight.Kind
  | .mul => .binary .mul
  | .tdiv => .division .tdiv
  | .ediv => .division .ediv

/-- The small operands and bounded result keep all calls on the scalar path. -/
theorem Op.computes {p : CheckedProgram} (op : Op)
    (slice : SliceCore p op.header)
    (unbox : (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName,
      NatArithRun.unboxDefinition true) ∈ p.input.definitions)
    {x c : Int} (input : IntSmall x) (factor : IntSmall c) (output : IntSmall (op.apply x c)) :
    CertiLean.Runtime.Header.Inline.Computes p (dispatcher p) (lp64Function op.header)
      [.long (taggedWord (intPayload x)), .long (taggedWord (intPayload c))]
      (.long (taggedWord (intPayload (op.apply x c)))) := by
  have scalar := (dataRuntimeIncludes_dispatcher p).isScalar
  cases op <;> first
    | exact SliceCore.computesBinary slice unbox scalar input factor output
    | exact SliceCore.computesDivision slice unbox scalar input factor output

/-- The entire wrapper terminates and returns the Lean result on every input in
its domain, in a single warm memory satisfying the checked initialization claim. -/
def WarmTotal (p : CheckedProgram)
    (ds : List (Decl .impure)) (inits : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (values : Name → SourceValue) (fn : Clight.Function) (op : Op) (c : Int) (f : Int → Int) : Prop :=
  FromInitialized p ds inits cells values op c f fun memory _ _ bounds =>
      TotalCorrect (clightSystem p (dispatcher p) fn)
        (fixedCallInputs p (dispatcher p) memory (fun x : Subtype (op.inputs c) =>
          [.long (taggedWord (intPayload x.val))]))
        (clightOutputs p (dispatcher p) (fun y : Subtype IntSmall => .long (taggedWord (intPayload y.val)))
          LeanScalar.smallIntTag_injective)
        (fun x => ⟨f x.val, (bounds x).2⟩)

/-- Reuse the certified initialization witness, then prove the wrapper again in
the dispatcher. Determinism there rules out all other outcomes and divergence. -/
theorem total {base : MpzGhost → Runtime.Interface} {p : CheckedProgram}
    {ds inits cells values fn op c f}
    (init : WarmReturns base p ds inits cells values fn op c f)
    (s : Site) (name : Name)
    (member : (name, s.slot, s.cell) ∈ cells.map fun e => (e.1, e.2.2))
    (stored : values name = .tagged (intPayload c))
    (slice : SliceCore p op.header)
    (unbox : (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName,
      NatArithRun.unboxDefinition true) ∈ p.input.definitions)
    (ready : Ready p fn (lp64Function op.header) s (lp64OnceIds "lean_obj_once" "lean_obj_once_cold"))
    (det : ∀ x : ClightCall p (dispatcher p), x.continuation = .stop →
      (clightSystem p (dispatcher p) fn).Deterministic x) :
    WarmTotal p ds inits cells values fn op c f := by
  obtain ⟨pos, factor, same, cellsInit, initial, start, memory, alloc, objects, addr,
    world, frontier, agrees, warm, bounds, _⟩ := init
  refine ⟨pos, factor, same, cellsInit, initial, start, memory, alloc, objects, addr,
    world, frontier, agrees, warm, bounds, ReturnsCorrectly.totalCorrect ?_ ?_⟩
  · intro a x hx
    apply det
    change x = _ at hx
    rw [hx]
  apply returnsCorrectly_of_fixedCalls
  intro x
  obtain ⟨small, result⟩ := bounds x
  rw [same] at result
  have run := op.computes slice unbox small factor result
  obtain ⟨_, _, steps⟩ := ready.execute warm member stored slice.namesNodup start frontier run
  refine ⟨_, _, _, steps, ?_⟩
  change Value.long _ = Value.long (taggedWord (intPayload (f x.val)))
  rw [same]

end CertiLean.Tactic.Certify.Scale
