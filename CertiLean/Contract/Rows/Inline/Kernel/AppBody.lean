/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Kernel.Choice

/-!
# Application metadata in Lean 4.37.0

The two operand words provide their 32-bit hashes, 8-bit depths, four
presence flags and 20-bit loose bound variable ranges. The Clight body
inlines the two field readers and lowers each `std::max` into comparison
and selection. Temporaries hold the intermediate fields. The hash call
uses the existing executable `lean_uint32_mix_hash` body.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.KernelData.App

open CertiLean.CompCert.V318 ClightSemantics Concrete
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (t1 t2 t3 t4)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- `get_approx_depth` and `get_bvar_range`, in the words the C++
helpers return. -/
def depth (v : UInt64) : UInt16 := ((v >>> 32) &&& 255).toUInt16
def range (v : UInt64) : UInt32 := (v >>> 44).toUInt32

def increased (d : UInt16) : UInt16 := (d.toUInt32 + 1).toUInt16

def nextDepth (f a : UInt64) : UInt16 :=
  if depth f < depth a then increased (depth a) else increased (depth f)

def finalDepth (f a : UInt64) : UInt16 :=
  let d := nextDepth f a
  if 255 < d then 255 else d

def finalRange (f a : UInt64) : UInt32 :=
  if range f < range a then range a else range f

/-- The result at two argument words. Hash order matters. -/
def data (f a : UInt64) : UInt64 :=
  ((f ||| a) &&& ((15 : UInt64) <<< 40)) ||| (ToClight.mixHash32 f.toUInt32 a.toUInt32).toUInt64 |||
    ((finalDepth f a).toUInt64 <<< 32) ||| ((finalRange f a).toUInt64 <<< 44)

def depthExpr (e : Expr) : Expr :=
  .cast (.binary .and (shr e 32) (.constInt 255 signedIntType) uint64Type) uint16Type

def rangeExpr (e : Expr) : Expr := .cast (shr e 44) uint32Type

def first : Expr := .variable (cName "fData") uint64Type
def second : Expr := .variable (cName "aData") uint64Type

def setDepth : Statement :=
  select t1 (lt (depthExpr first) (depthExpr second))
    (increment (depthExpr second)) (increment (depthExpr first))

def clamp : Statement :=
  let d := Expr.tempVariable t1 uint16Type
  select t2 (large d) (.cast (.constInt 255 signedIntType) uint16Type) d

def setRange : Statement :=
  select t3 (lt (rangeExpr first) (rangeExpr second)) (rangeExpr second) (rangeExpr first)

def hash : Clight.Function := (mixHashCode .w32).function

def computeHash : Statement :=
  ObjectBody.Called.statement ⟨t4, cName "lean_uint32_mix_hash", hash,
    [.cast first uint32Type, .cast second uint32Type]⟩

def assemble : Expr :=
  let flags := mask (join first second) (shl (.cast (.constInt 15 signedIntType) uint64Type) 40)
  let h := Expr.cast (.tempVariable t4 uint32Type) uint64Type
  let d := shl (.cast (.tempVariable t2 uint16Type) uint64Type) 32
  let r := shl (.cast (.tempVariable t3 uint32Type) uint64Type) 44
  join (join (join flags h) d) r

/-- `kernel/expr.cpp`, lines 107–116. -/
def function : Clight.Function where
  returnType := uint64Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "fData", uint64Type), (cName "aData", uint64Type)]
  variables := []
  temporaries := [(t4, uint32Type), (t3, uint32Type), (t2, uint16Type), (t1, uint16Type)]
  body := .sequence setDepth (.sequence clamp (.sequence setRange
    (.sequence computeHash (.return (some assemble)))))

def code : Code where
  symbol := "lean_expr_mk_app_data"
  function := function
  callees := [(cName "lean_uint32_mix_hash", .function (.internal hash))]

variable {p : CheckedProgram} {rt : Runtime.Interface} {mem : Memory.State}
  {var : Reader} {temps : TempEnvironment (clightModel p rt)}
  {e : Expr} {u f a : UInt64}

theorem depth_read (ty : e.typeOf = uint64Type)
    (read : HasValue p rt mem var temps e (.long u)) :
    HasValue p rt mem var temps (depthExpr e) (.int (depth u).toUInt32) :=
  low16 rfl (.binary (shiftedRight ty read (n := 32) (by decide)) (.int _ _) fun _ => rfl)

theorem range_read (ty : e.typeOf = uint64Type)
    (read : HasValue p rt mem var temps e (.long u)) :
    HasValue p rt mem var temps (rangeExpr e) (.int (range u)) :=
  low32 rfl (shiftedRight ty read (n := 44) (by decide))

theorem assembled
    (left : HasValue p rt mem var temps first (.long f))
    (right : HasValue p rt mem var temps second (.long a))
    (h : temps t4 = some (.int (ToClight.mixHash32 f.toUInt32 a.toUInt32)))
    (d : temps t2 = some (.int (finalDepth f a).toUInt32))
    (r : temps t3 = some (.int (finalRange f a))) :
    HasValue p rt mem var temps assemble (.long (data f a)) := by
  have c : HasValue p rt mem var temps
      (Expr.cast (.constInt 15 signedIntType) uint64Type) (.long 15) :=
    .cast (.int _ _) fun _ => rfl
  have combined := joined rfl rfl left right
  have flags := masked rfl rfl combined (shiftedLeft rfl c (n := 40) (by decide))
  have word := joined rfl rfl flags (lift32 rfl (.temporary (type := uint32Type) h))
  have more := joined rfl rfl word (shiftedLeft rfl
    (lift16 rfl (.temporary (type := uint16Type) d)) (n := 32) (by decide))
  exact joined rfl rfl more (shiftedLeft rfl
    (lift32 rfl (.temporary (type := uint32Type) r)) (n := 44) (by decide))

end CertiLean.Tactic.Header.Inline.KernelData.App
