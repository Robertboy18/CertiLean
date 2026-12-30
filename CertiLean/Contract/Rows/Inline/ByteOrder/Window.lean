/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteOrder.Loop

/-!
# Comparing two windows in the caller's memory

A window specifies C expressions for a pointer and a length, together
with the exact bytes available there. Its pointer may point into a
larger object. The same argument applies to whole buffers and slices.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteOrder

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement Ident CType)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open Utf8Position (read_in_frame)
open ObjectBody (size t1 t2 t3 t4 t5)

variable {p : CheckedProgram} {rt : Runtime.Interface}
    {m saved : Memory.State} {t : TempEnvironment (clightModel p rt)}
    {data count : Ident} {block : Block} {base : Nat} {xs ys : List UInt8}

/-- A possibly empty run of readable bytes at a representable offset. -/
structure Window (m : Memory.State) (block : Block) (base : Nat) (xs : List UInt8) : Prop where
  live : m.validBlock block
  fits : base + xs.length < 2 ^ 64
  read : ∀ i x, xs[i]? = some x →
    m.load .int8Unsigned block (Int.ofNat (base + i)) = some (.int x.toUInt32)

theorem Window.start (w : Window saved block base xs)
    (kept : saved.PreservesExistingBlocks m)
    (addr : t data = some (ByteHash.cursor block base))
    (len : t count = some (.long (UInt64.ofNat xs.length))) :
    Cursor m t data count 0 xs := by
  have fit := w.fits
  have cast : (UInt64.ofNat base).toNat = base :=
    UInt64.toNat_ofNat_of_lt' (show base < 2 ^ 64 by omega)
  refine ⟨by simpa using len, block, _, addr, Nat.lt_of_lt_of_le w.live kept.frontierMonotone,
    by rw [cast]; exact fit, ?_⟩
  intro i x hx
  rw [cast, Nat.zero_add]
  exact ((kept.agrees block w.live).load _ _).symm.trans (w.read i x hx)

/-- Evaluation of both projections in any initial temporary environment. -/
def Input (p : CheckedProgram) (rt : Runtime.Interface) (m : Memory.State)
    (v : Reader) (data len : Expr) (xs : List UInt8) : Prop :=
  ∃ block base, Window m block base xs ∧
    (∀ t, HasValue p rt m v t data (ByteHash.cursor block base)) ∧
    (∀ t, HasValue p rt m v t len (.long (UInt64.ofNat xs.length)))

def Reply.function (q : Reply) (parameters : List (Ident × CType))
    (left right len₁ len₂ : Expr) : Clight.Function where
  returnType := uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := parameters
  variables := []
  temporaries := registers
  body := .sequence (.setTemp t1 len₁) <| .sequence (.setTemp t3 len₂) <|
    .sequence (.setTemp t4 left) <| .sequence (.setTemp t5 right) <|
    .sequence (.setTemp t2 (.constLong 0 size)) q.loop

theorem Reply.reads (q : Reply) {parameters : List (Ident × CType)}
    {args : List Value} {left right len₁ len₂ : Expr}
    (names : (parameters.map Prod.fst).Nodup)
    (typed : ∀ par ∈ parameters, ByValueType par.2)
    (length : parameters.length = args.length)
    (cast : ParametersCasted (clightModel p rt) parameters args)
    (x : Input p rt m (declaredParameterValue? parameters args) left len₁ xs)
    (y : Input p rt m (declaredParameterValue? parameters args) right len₂ ys) :
    Reads p rt m (q.function parameters left right len₁ len₂) args
      (.int (q.encode (compare xs ys))) := by
  obtain ⟨_, _, a, aPtr, aLen⟩ := x
  obtain ⟨_, _, b, bPtr, bLen⟩ := y
  refine reads_of_runs (by simpa [function] using names) typed length ?_
  intro initial locals t mem entry kept
  have frame := FrameMemory.ofFunctionEntry (var := declaredParameterValue? parameters args)
    entry typed cast member_of_declaredParameterValue?
  exact ⟨mem, .sequence (.setTemp (read_in_frame frame kept (aLen _))) <|
    .sequence (.setTemp (read_in_frame frame kept (bLen _))) <|
    .sequence (.setTemp (read_in_frame frame kept (aPtr _))) <|
    .sequence (.setTemp (read_in_frame frame kept (bPtr _))) <|
    .sequence (.setTemp .constLong) <| q.loop_runs (i := 0) rfl
      (a.start kept rfl rfl) (b.start kept rfl rfl)⟩

end CertiLean.Tactic.Header.Inline.ByteOrder
