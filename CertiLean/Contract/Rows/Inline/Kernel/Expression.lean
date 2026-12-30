/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.Kernel.Check
public import CertiLean.Contract.Rows.Inline.Kernel.Check
import all Lean.Expr

/-!
# The expression cache constructor

`kernel/expr.cpp`, lines 96–105, saturates the approximate depth at 255
and rejects a bound variable range that does not fit in 20 bits. The
four flags are C bytes, in the same order as the Lean arguments.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.KernelData.Expression

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (object t1 t2 t3 object_same)

local notation "cName" => LP64ClightContext.sourceIdentifier

def cap (d : UInt32) : UInt32 := if 255 < d then 255 else d

def data (h : UInt32) (n : Nat) (d : UInt32) (fv em lm lp : UInt8) : UInt64 :=
  h.toUInt64 + ((cap d).toUInt64 <<< 32) + (fv.toUInt64 <<< 40) +
    (em.toUInt64 <<< 41) + (lm.toUInt64 <<< 42) + (lp.toUInt64 <<< 43) +
    ((UInt64.ofNat n).toUInt32.toUInt64 <<< 44)

def approximate : Expr := .variable (cName "approxDepth") uint32Type

def clamp : Statement :=
  select t3 (large approximate) (.cast (.constInt 255 signedIntType) uint32Type) approximate

def flag (name : String) (bit : UInt32) : Expr :=
  shl (.cast (.variable (cName name) uint8Type) uint64Type) bit

def assemble : Expr :=
  let h := Expr.cast (.variable (cName "hash") uint32Type) uint64Type
  let depth := shl (.cast (.tempVariable t3 uint32Type) uint64Type) 32
  let r := shl (.cast (.cast (.tempVariable t2 uint64Type) uint32Type) uint64Type) 44
  let first := sum (sum h depth) (flag "hasFVar" 40)
  let second := sum (sum first (flag "hasExprMVar" 41)) (flag "hasLevelMVar" 42)
  sum (sum second (flag "hasLevelParam" 43)) r

def function : Clight.Function where
  returnType := uint64Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "hash", uint32Type), (cName "bvarRange", object),
    (cName "approxDepth", uint32Type), (cName "hasFVar", uint8Type),
    (cName "hasExprMVar", uint8Type), (cName "hasLevelMVar", uint8Type),
    (cName "hasLevelParam", uint8Type)]
  variables := []
  temporaries := [(t3, uint32Type), (t2, uint64Type), (t1, uint8Type)]
  body := .sequence clamp (Cache.expression.validate (.return (some assemble)))

def inputs (h : UInt32) (n : Nat) (d : UInt32) (fv em lm lp : UInt8) : List Value :=
  [.int h, .long (taggedWord n), .int d, .int fv.toUInt32, .int em.toUInt32,
    .int lm.toUInt32, .int lp.toUInt32]

variable {p : CheckedProgram} {rt : Runtime.Interface} {mem : Memory.State}
  {var : Reader} {temps : TempEnvironment (clightModel p rt)}

private theorem clamp_depth {result : Value} {pending : List Statement} {d : UInt32}
    (read : HasValue p rt mem var temps approximate (.int d))
    (rest : BodyUpdates p rt function mem result .skip pending mem var
      (temps.set t3 (.int (cap d)))) :
    BodyUpdates p rt function mem result clamp pending mem var temps := by
  have yes : HasValue p rt mem var temps (.cast (.constInt 255 signedIntType) uint32Type)
      (.int 255) := .cast (.int _ _) fun _ => rfl
  refine select_run rfl (large32 rfl read) yes read ?_
  by_cases h : 255 < d <;> simpa [cap, h] using rest

theorem reads (within : (Cache.expression.code function).In p)
    (scalars : IsScalarRuntimeLayer.Includes rt) (h : UInt32) (n : Nat) (d : UInt32)
    (fv em lm lp : UInt8) (fits : n ≤ Cache.expression.bound) :
    Reads p rt mem function (inputs h n d fv em lm lp) (.long (data h n d fv em lm lp)) := by
  refine .of_body (by decide +kernel) rfl rfl
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, UIntWidth.uint8.castedValue fv,
      UIntWidth.uint8.castedValue em, UIntWidth.uint8.castedValue lm,
      UIntWidth.uint8.castedValue lp, trivial⟩ ?_
  intro temps
  refine .sequence <| clamp_depth (d := d) (.named rfl) <| .next <|
    Cache.checked within (by decide +kernel) (by decide +kernel) scalars
      (fun _ => .second (by decide +kernel) object_same) fits <|
    .return (u := .long (data h n d fv em lm lp)) ?_ (fun _ => rfl)
  refine added rfl rfl (added rfl rfl (added rfl rfl (added rfl rfl
    (added rfl rfl (added rfl rfl ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact lift32 rfl (.first rfl)
  · exact shiftedLeft rfl (lift32 rfl (.temporary rfl)) (n := 32) (by decide)
  · exact shiftedLeft rfl (lift8 rfl (.named rfl)) (n := 40) (by decide)
  · exact shiftedLeft rfl (lift8 rfl (.named rfl)) (n := 41) (by decide)
  · exact shiftedLeft rfl (lift8 rfl (.named rfl)) (n := 42) (by decide)
  · exact shiftedLeft rfl (lift8 rfl (.named rfl)) (n := 43) (by decide)
  · exact shiftedLeft rfl (lift32 rfl (low32 rfl (.temporary rfl))) (n := 44) (by decide)

/-- The success domain only bounds the loose variable range. Every
32-bit value of the depth is permissible. -/
def step : Step := fun vs s t result =>
  ∃ (h : UInt32) (n : Nat) (d : UInt32) (fv em lm lp : Bool),
    vs = [.scalar (.uint32 h), .tagged n, .scalar (.uint32 d), .scalar (.uint8 fv.toUInt8),
      .scalar (.uint8 em.toUInt8), .scalar (.uint8 lm.toUInt8), .scalar (.uint8 lp.toUInt8)] ∧
      n ≤ Cache.expression.bound ∧ t = s ∧
      result = .scalar (.uint64 (data h n d fv.toUInt8 em.toUInt8 lm.toUInt8 lp.toUInt8))

@[inline_row Lean.Expr.mkData]
theorem refines :
    Refines (.given ``Lean.Expr.mkData step) Untied (Cache.expression.code function) := by
  refine refines_of_reads untied_keeps (fun ⟨_, _, _, _, _, _, _, _, _, same, _⟩ => same) ?_
    (by simp [Cache.code]) (Sample.covers (by decide +kernel) (by decide +kernel)
      Sample.untied ⟨[.scalar (.uint32 0), .tagged 0, .scalar (.uint32 0),
        .scalar (.uint8 0), .scalar (.uint8 0), .scalar (.uint8 0), .scalar (.uint8 0)],
        _, _, ⟨0, 0, 0, false, false, false, false, rfl, by decide, rfl, rfl⟩, by passes⟩)
  rintro p rt ids ghost within runtime _ args s t result
    ⟨h, n, d, fv, em, lm, lp, rfl, fits, rfl, rfl⟩ reserved allocation m vs _ _ related
  change allocation.ArgumentsRelation [_, _, _, _, _, _, _] vs at related
  cases related with | cons hash rest =>
  cases rest with | cons range rest =>
  cases rest with | cons depth rest =>
  cases rest with | cons hasFv rest =>
  cases rest with | cons hasEm rest =>
  cases rest with | cons hasLm rest =>
  cases rest with | cons hasLp rest =>
  cases rest
  obtain rfl := Header.value_of_word? (kind := .uint32) (w := h) rfl hash
  obtain ⟨_, rfl⟩ := range.bound_of_tagged
  obtain rfl := Header.value_of_word? (kind := .uint32) (w := d) rfl depth
  obtain rfl := Header.value_of_word? (kind := .uint8) (w := fv.toUInt8) rfl hasFv
  obtain rfl := Header.value_of_word? (kind := .uint8) (w := em.toUInt8) rfl hasEm
  obtain rfl := Header.value_of_word? (kind := .uint8) (w := lm.toUInt8) rfl hasLm
  obtain rfl := Header.value_of_word? (kind := .uint8) (w := lp.toUInt8) rfl hasLp
  exact ⟨_, reads within runtime.isScalar h n d fv.toUInt8 em.toUInt8 lm.toUInt8 lp.toUInt8 fits,
    .uint64 _, trivial⟩

end CertiLean.Tactic.Header.Inline.KernelData.Expression
