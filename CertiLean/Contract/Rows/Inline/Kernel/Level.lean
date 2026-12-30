/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.Kernel.Check
public import CertiLean.Contract.Rows.Inline.Kernel.Check
import all Lean.Level

/-!
# The universe level cache constructor

`kernel/level.cpp`, lines 42–50, keeps the low 32 hash bits and two
flags. The depth starts at bit 40 and therefore occupies 24 bits. The
step of the opaque constructor excludes the two runtime panic paths.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.KernelData.Level

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (object t1 t2 object_same)

local notation "cName" => LP64ClightContext.sourceIdentifier

def data (h : UInt64) (d : Nat) (mv param : UInt8) : UInt64 :=
  h.toUInt32.toUInt64 + (mv.toUInt64 <<< 32) + (param.toUInt64 <<< 33) +
    (UInt64.ofNat d <<< 40)

def assemble : Expr :=
  let h := Expr.cast (.cast (.variable (cName "h") uint64Type) uint32Type) uint64Type
  let mv := shl (.cast (.variable (cName "hasMVar") uint8Type) uint64Type) 32
  let param := shl (.cast (.variable (cName "hasParam") uint8Type) uint64Type) 33
  let depth := shl (.cast (.tempVariable t2 uint64Type) uint64Type) 40
  sum (sum (sum h mv) param) depth

def function : Clight.Function where
  returnType := uint64Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "h", uint64Type), (cName "depth", object),
    (cName "hasMVar", uint8Type), (cName "hasParam", uint8Type)]
  variables := []
  temporaries := [(t2, uint64Type), (t1, uint8Type)]
  body := Cache.level.validate (.return (some assemble))

def inputs (h : UInt64) (d : Nat) (mv param : UInt8) : List Value :=
  [.long h, .long (taggedWord d), .int mv.toUInt32, .int param.toUInt32]

variable {p : CheckedProgram} {rt : Runtime.Interface} {mem : Memory.State}

theorem reads (within : (Cache.level.code function).In p)
    (scalars : IsScalarRuntimeLayer.Includes rt) (h : UInt64) (d : Nat) (mv param : UInt8)
    (fits : d ≤ Cache.level.bound) :
    Reads p rt mem function (inputs h d mv param) (.long (data h d mv param)) := by
  refine .of_body (by decide +kernel) rfl rfl
    ⟨fun _ => rfl, fun _ => rfl, UIntWidth.uint8.castedValue mv,
      UIntWidth.uint8.castedValue param, trivial⟩ ?_
  intro temps
  refine Cache.checked within (by decide +kernel) (by decide +kernel) scalars
    (fun _ => .second (by decide +kernel) object_same) fits <|
      .return (u := .long (data h d mv param)) ?_ (fun _ => rfl)
  refine added rfl rfl (added rfl rfl (added rfl rfl ?_ ?_) ?_) ?_
  · exact lift32 rfl (low32 rfl (.first rfl))
  · exact shiftedLeft rfl (lift8 rfl (.named rfl)) (n := 32) (by decide)
  · exact shiftedLeft rfl (lift8 rfl (.named rfl)) (n := 33) (by decide)
  · exact shiftedLeft rfl (.cast (.temporary (ite_eq_left rfl)) fun _ => rfl)
      (n := 40) (by decide)

/-- Exactly the two Boolean arguments of the opaque Lean primitive.
A heap depth or a tagged depth outside 24 bits is absent. -/
def step : Step := fun vs s t result =>
  ∃ (h : UInt64) (d : Nat) (mv param : Bool),
    vs = [.scalar (.uint64 h), .tagged d, .scalar (.uint8 mv.toUInt8),
      .scalar (.uint8 param.toUInt8)] ∧ d ≤ Cache.level.bound ∧ t = s ∧
      result = .scalar (.uint64 (data h d mv.toUInt8 param.toUInt8))

@[inline_row Lean.Level.mkData]
theorem refines :
    Refines (.given ``Lean.Level.mkData step) Untied (Cache.level.code function) := by
  refine refines_of_reads untied_keeps (fun ⟨_, _, _, _, _, _, same, _⟩ => same) ?_
    (by simp [Cache.code]) (Sample.covers (by decide +kernel) (by decide +kernel)
      Sample.untied ⟨[.scalar (.uint64 0), .tagged 0, .scalar (.uint8 0), .scalar (.uint8 0)],
        _, _, ⟨0, 0, false, false, rfl, by decide, rfl, rfl⟩, by passes⟩)
  rintro p rt ids ghost within runtime _ args s t result
    ⟨h, d, mv, param, rfl, fits, rfl, rfl⟩ reserved allocation m vs _ _ related
  change allocation.ArgumentsRelation [_, _, _, _] vs at related
  cases related with | cons hash rest =>
  cases rest with | cons depth rest =>
  cases rest with | cons hasMv rest =>
  cases rest with | cons hasParam rest =>
  cases rest
  obtain rfl := Header.value_of_word? (kind := .uint64) (w := h) rfl hash
  obtain ⟨_, rfl⟩ := depth.bound_of_tagged
  obtain rfl := Header.value_of_word? (kind := .uint8) (w := mv.toUInt8) rfl hasMv
  obtain rfl := Header.value_of_word? (kind := .uint8) (w := param.toUInt8) rfl hasParam
  exact ⟨_, reads within runtime.isScalar h d mv.toUInt8 param.toUInt8 fits, .uint64 _, trivial⟩

end CertiLean.Tactic.Header.Inline.KernelData.Level
