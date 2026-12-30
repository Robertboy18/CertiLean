/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Step
public import CertiLean.Contract.Rows.Inline.NewObjects
public import CertiLean.Contract.Rows.MixHash

/-!
# Word fields in Lean's kernel caches

The implementations in `kernel/expr.cpp` and `kernel/level.cpp` assemble
a 64-bit word by shifting widened unsigned values to fixed bit positions.
These lemmas evaluate the conversions in the concrete Clight model.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.KernelData

open CertiLean.CompCert.V318 ClightSemantics Concrete
open CertiLean.CompCert.V318.Clight (Expr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline

variable {p : CheckedProgram} {rt : Runtime.Interface} {mem : Memory.State}
  {var : Reader} {temps : TempEnvironment (clightModel p rt)} {x y : Expr}
  {u v : UInt64} {n : UInt32}

def shl (x : Expr) (n : UInt32) : Expr :=
  .binary .shiftLeft x (.constInt n signedIntType) uint64Type

def shr (x : Expr) (n : UInt32) : Expr :=
  .binary .shiftRight x (.constInt n signedIntType) uint64Type

def sum (x y : Expr) : Expr := .binary .add x y uint64Type
def join (x y : Expr) : Expr := .binary .or x y uint64Type
def mask (x y : Expr) : Expr := .binary .and x y uint64Type

theorem shiftedLeft (ty : x.typeOf = uint64Type)
    (value : HasValue p rt mem var temps x (.long u)) (small : n.toNat < 64) :
    HasValue p rt mem var temps (shl x n) (.long (u <<< n.toUInt64)) := by
  refine .binary value (.int _ _) (fun _ => ?_)
  rw [ty]
  simp [header_simp, signedIntType, small]

theorem shiftedRight (ty : x.typeOf = uint64Type)
    (value : HasValue p rt mem var temps x (.long u)) (small : n.toNat < 64) :
    HasValue p rt mem var temps (shr x n) (.long (u >>> n.toUInt64)) := by
  refine .binary value (.int _ _) (fun _ => ?_)
  rw [ty]
  simp [header_simp, signedIntType, small]

theorem added (tx : x.typeOf = uint64Type) (ty : y.typeOf = uint64Type)
    (a : HasValue p rt mem var temps x (.long u)) (b : HasValue p rt mem var temps y (.long v)) :
    HasValue p rt mem var temps (sum x y) (.long (u + v)) :=
  .binary a b fun _ => by rw [tx, ty]; rfl

theorem joined (tx : x.typeOf = uint64Type) (ty : y.typeOf = uint64Type)
    (a : HasValue p rt mem var temps x (.long u)) (b : HasValue p rt mem var temps y (.long v)) :
    HasValue p rt mem var temps (join x y) (.long (u ||| v)) :=
  .binary a b fun _ => by rw [tx, ty]; rfl

theorem masked (tx : x.typeOf = uint64Type) (ty : y.typeOf = uint64Type)
    (a : HasValue p rt mem var temps x (.long u)) (b : HasValue p rt mem var temps y (.long v)) :
    HasValue p rt mem var temps (mask x y) (.long (u &&& v)) :=
  .binary a b fun _ => by rw [tx, ty]; rfl

theorem lift32 {a : UInt32} (ty : x.typeOf = uint32Type)
    (v : HasValue p rt mem var temps x (.int a)) :
    HasValue p rt mem var temps (.cast x uint64Type) (.long a.toUInt64) :=
  .cast v fun _ => by rw [ty]; rfl

theorem lift16 {a : UInt16} (ty : x.typeOf = uint16Type)
    (v : HasValue p rt mem var temps x (.int a.toUInt32)) :
    HasValue p rt mem var temps (.cast x uint64Type) (.long a.toUInt64) :=
  .cast v fun _ => by rw [ty]; rfl

theorem lift8 {a : UInt8} (ty : x.typeOf = uint8Type)
    (v : HasValue p rt mem var temps x (.int a.toUInt32)) :
    HasValue p rt mem var temps (.cast x uint64Type) (.long a.toUInt64) :=
  .cast v fun _ => by rw [ty]; rfl

theorem low32 (ty : x.typeOf = uint64Type)
    (value : HasValue p rt mem var temps x (.long u)) :
    HasValue p rt mem var temps (.cast x uint32Type) (.int u.toUInt32) :=
  .cast value fun _ => by rw [ty]; rfl

theorem low16 (ty : x.typeOf = uint64Type)
    (value : HasValue p rt mem var temps x (.long u)) :
    HasValue p rt mem var temps (.cast x uint16Type) (.int u.toUInt16.toUInt32) :=
  .cast value fun _ => by rw [ty]; simp [header_simp]

end CertiLean.Tactic.Header.Inline.KernelData
