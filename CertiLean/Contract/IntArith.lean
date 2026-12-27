/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Contract.Extent

/-!
# The `Int` arithmetic of `lean.h` under the contracts of its runtime calls

One family, `Contract.IntArith`, for the binary `Int` arithmetic externs `Int.add`, `Int.sub`,
`Int.mul`, `Int.tdiv`, `Int.tmod`, `Int.ediv` and `Int.emod`, whose C functions
(`lean_int_add`, `lean_int_sub`, `lean_int_mul`, `lean_int_div`, `lean_int_mod`, `lean_int_ediv`,
`lean_int_emod`, lean.h:2004-2173 of Lean 4.37.0) return a `lean_object *`: a tagged word or a big
integer. Every statement is made once over the family:

* `IntArith.fastPath`: the scalar path of the inline function on two words on LP64: the
  `int64_t` value of each word (`scalar`, `lean_scalar_to_int64`), the early return of the
  divisions by zero (`early`), otherwise the `int64_t` result (`value`) boxed by
  `lean_int64_to_int` when it is between `INT_MIN` and `INT_MAX` (`box`), `none` when
  `lean_int64_to_int` calls `lean_big_int64_to_int`. The `int64_t` operations are read as the
  `Int` operations (`+`, `-`, `*`, C's truncating `/` and `%` as `Int.tdiv` and `Int.tmod`):
  they do not overflow on two `int` values. The Clight executions of the small paths of
  `lean_int_add`, `lean_int_sub` and `lean_int_mul` are `computes_intBinary_small` of
  `Tactic.Header.IntArith`.
* `IntArith.fastPath_tagged`: **the fast paths against the Lean definitions.** On the tagged
  words of every `a` and `b` between `-2 ^ 31` and `2 ^ 31` (`Source.Model.IntSmall`), the fast
  path returns the tagged word of `op.apply a b` (the Lean `a + b`, …, `a.tdiv b`, `a / b`,
  `a % b`) exactly when that result is small; otherwise it calls the runtime. The Euclidean
  division and remainder of `lean.h` (the correction of the truncating ones) are `Int.ediv` and
  `Int.emod` (`ediv_value`, `emod_value`).
* `IntArith.Slow`, `IntArith.family`: the runtime functions the family calls
  (`lean_int_big_add`, …, `lean_int_big_emod`, `lean_big_int64_to_int` and the slow path
  `lean_int_big_neg` of `lean_int_neg`, lean.h:1989-1995) as a `Contract.Family`,
  contracts of the contract layer (`family.entries`) with one rule for all of them: on the domain
  on which `lean.h` calls the function (`Slow.Domain`) it returns the integer of the Lean
  definition (`Returns`): its tagged word when it is small, with the memory unchanged, otherwise
  one fresh MPZ object (`Allocates`), except the remainders `lean_int_big_mod` and
  `lean_int_big_emod` of a big integer by the tagged zero, which return that integer's object
  with one more reference (`Effect.remainder`, `Retains`). The contracts are premises
  (`ContractLayer.IncludesOf family.entries`), never axioms.
* `IntArith.domain_exists`: **non-vacuity.** Every domain is inhabited at the model ghost
  `MpzGhost.ofExtent`, which admits every call of every domain whose effect is ready
  (`Effect.Ready`: a retained argument has a writable count; `Family.ofExtent_admits`).
* `IntArith.Inline`, `IntArith.inline_returns`: **the meaning of the inline functions.** At every
  runtime that includes the contracts at a ghost that admits them, on two values that the ghost
  reads as `a` and `b` (`MpzGhost.intOf`) whose effect is ready, the inline function has an
  outcome that returns `op.apply a b` with the effect of its call (`Returns`, `effect`), which
  the ghost reads back (`intOf_of_returns`).
  Its premises hold at the extension of every runtime by the contracts at `ofExtent`
  (`Family.includes_ofExtent`, `Family.ofExtent_admits`).

The source steps of the `Int` arithmetic are `Source.Model.Prim.intArith`, over the operations of
`Source.Model.IntOp` (`intOp`, `intOp_agrees`). A source step returns its first argument with one
more reference exactly when the runtime call retains it (`retained?_iff_effect`). The certify claims
of the bodies that call `Int.neg`, `Int.add`, `Int.sub` or `Int.mul` assume the contracts of
`lean_int_big_neg`, `lean_int_big_add`, `lean_int_big_sub`, `lean_int_big_mul` and
`lean_big_int64_to_int` (`EndToEnd.IntArithCallRefines`). Division and remainder
use their respective contracts in `Contract.Rows.Int`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Model (IntSmall intPayload intOfPayload)

namespace Contract

/-- The binary `Int` arithmetic externs of `lean.h` with a fast path on two scalars. -/
inductive IntArith
  | add
  | sub
  | mul
  | tdiv
  | tmod
  | ediv
  | emod
  deriving Repr, DecidableEq

namespace IntArith

/-- Every operation of the family. -/
def all : List IntArith := [.add, .sub, .mul, .tdiv, .tmod, .ediv, .emod]

/-- Each of the seven operations is in `all`. -/
theorem mem_all (op : IntArith) : op ∈ all := by
  cases op <;> simp [all]

/-- The Lean extern of the operation. -/
def source : IntArith → Lean.Name
  | .add => ``Int.add
  | .sub => ``Int.sub
  | .mul => ``Int.mul
  | .tdiv => ``Int.tdiv
  | .tmod => ``Int.tmod
  | .ediv => ``Int.ediv
  | .emod => ``Int.emod

/-- The Lean definition of the operation. -/
def apply : IntArith → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .tdiv, a, b => a.tdiv b
  | .tmod, a, b => a.tmod b
  | .ediv, a, b => a / b
  | .emod, a, b => a % b

/-- The source operation of the operation (`Source.Model.IntOp`, the table of `Prim.intArith`). -/
def intOp : IntArith → Source.Model.IntOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .tdiv => .tdiv
  | .tmod => .tmod
  | .ediv => .ediv
  | .emod => .emod

/-- The source operation of an operation has its extern and, on two arguments, its definition: a
source step of `op.source` is `Prim.intArith` at `op.intOp` with the value `op.apply a b`. -/
theorem intOp_agrees (op : IntArith) (a b : Int) :
    op.intOp.name = op.source ∧ op.intOp.eval [a, b] = some (op.apply a b) := by
  cases op <;> exact ⟨rfl, rfl⟩

/-- The C symbol of the slow path of the operation (lean.h:1926-1933). -/
def symbol : IntArith → String
  | .add => "lean_int_big_add"
  | .sub => "lean_int_big_sub"
  | .mul => "lean_int_big_mul"
  | .tdiv => "lean_int_big_div"
  | .tmod => "lean_int_big_mod"
  | .ediv => "lean_int_big_ediv"
  | .emod => "lean_int_big_emod"

/-- The effect of the runtime call of the operation on `x` and `y`: `lean_int_big_mod` and
`lean_int_big_emod` retain a big `x` on the tagged zero (`Effect.remainder`); every other call
builds its result. -/
def effect (op : IntArith) (x y : Value) : Effect :=
  match op with
  | .tmod | .emod => Effect.remainder x y
  | _ => .built

/-- Every operation builds its result on two words. -/
theorem effect_long (op : IntArith) (wx wy : UInt64) : op.effect (.long wx) (.long wy) = .built :=
  by cases op <;> rfl

/-- **The source step and the runtime call retain together.** On source values `vx` and `vy`
related to the runtime values `x` and `y` (`BlockAllocation.ValueRelation`), where `vy` represents
an `Int` (`Source.Model.IntRep`), the source step of the operation returns its first argument, the
address `a` (`Source.Model.IntOp.retained?`, the retaining branch of `Source.Model.IntOp.Result`),
exactly when `vx` is that address and the runtime call retains `x` (`effect`, the retaining
branch of `Returns`). -/
theorem retained?_iff_effect (op : IntArith) {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {j : Int} {vx vy : SourceValue} {x y : Value}
    (rx : allocation.ValueRelation vx x) (ry : allocation.ValueRelation vy y)
    (int : Source.Model.IntRep state j vy) {a : CertiLean.Runtime.Address} :
    op.intOp.retained? [vx, vy] = some a ↔ vx = .heap a ∧ op.effect x y = .retained x := by
  constructor
  · intro retained
    obtain ⟨ops, same⟩ := Source.Model.IntOp.retained?_some retained
    obtain ⟨rfl, rfl⟩ : vx = .heap a ∧ vy = .tagged 0 := by simpa using same
    refine ⟨rfl, ?_⟩
    cases rx.representation
    cases ry.representation
    cases op <;> simp_all [intOp, effect, Effect.remainder]
  · rintro ⟨rfl, retained⟩
    cases rx.representation
    have long : y = .long (taggedWord 0) := by
      cases op <;> first
        | exact (Effect.remainder_retained retained).2
        | cases retained
    rcases int with ⟨-, rfl⟩ | ⟨-, b, o, rfl, -, -⟩
    · cases ry.representation with
      | tagged _ fits =>
          have words := congrArg (fun w : UInt64 => (w >>> 1).toNat) (Value.long.inj long)
          simp only [MpzGhost.taggedWord_shiftRight_toNat fits,
            MpzGhost.taggedWord_shiftRight_toNat (show 0 < Source.Model.bound by decide)] at words
          rw [words]
          cases op <;> first | rfl | cases retained
    · cases ry.representation
      cases long

/-- The `int64_t` value of a scalar on LP64, `(int)((unsigned)lean_unbox(a))`
(`lean_scalar_to_int64` and `lean_scalar_to_int`, lean.h:1961-1975). -/
def scalar (w : UInt64) : Int :=
  intOfPayload ((w >>> 1).toNat % 2 ^ 32)

/-- The scalar return of `lean_int64_to_int` (lean.h:1954-1959): the tagged word of the payload of
`r` when `INT_MIN ≤ r ≤ INT_MAX`, `none` when it calls `lean_big_int64_to_int`. -/
def box (r : Int) : Option UInt64 :=
  if IntSmall r then some (taggedWord (intPayload r)) else none

/-- The return of the fast path before `lean_int64_to_int`: `lean_box(0)` for the divisions by
zero and the first argument for the remainders by zero. -/
def early (op : IntArith) (x y : UInt64) : Option UInt64 :=
  match op with
  | .tdiv | .ediv => if scalar y = 0 then some (taggedWord 0) else none
  | .tmod | .emod => if scalar y = 0 then some x else none
  | _ => none

/-- The `int64_t` value that the fast path passes to `lean_int64_to_int`: C's truncating `/` and
`%` are `Int.tdiv` and `Int.tmod`, and `lean_int_ediv` and `lean_int_emod` correct a negative
remainder (lean.h:2109-2173). -/
def value (op : IntArith) (x y : UInt64) : Int :=
  let n := scalar x
  let d := scalar y
  match op with
  | .add => n + d
  | .sub => n - d
  | .mul => n * d
  | .tdiv => n.tdiv d
  | .tmod => n.tmod d
  | .ediv =>
      if n.tmod d < 0 then (if 0 < d then n.tdiv d - 1 else n.tdiv d + 1) else n.tdiv d
  | .emod =>
      if n.tmod d < 0 then (if 0 < d then n.tmod d + d else n.tmod d - d) else n.tmod d

/-- The fast path of the inline function of `op` on two scalars: the early return, otherwise the
boxed `int64_t` result; `none` when it calls `lean_big_int64_to_int`. -/
def fastPath (op : IntArith) (x y : UInt64) : Option UInt64 :=
  match op.early x y with
  | some w => some w
  | none => box (op.value x y)

/-- The scalar of the tagged word of a small `Int` is that `Int`. -/
theorem scalar_tagged {a : Int} (small : IntSmall a) :
    scalar (taggedWord (intPayload a)) = a := by
  have below := Source.Model.intPayload_lt a
  have bound_eq : Source.Model.bound = 2 ^ 63 := rfl
  unfold scalar
  rw [MpzGhost.taggedWord_shiftRight_toNat (by omega), Nat.mod_eq_of_lt below,
    Source.Model.intOfPayload_intPayload small]

/-- A truncated remainder is negative exactly when the dividend is negative and not a multiple. -/
theorem tmod_neg_iff {n d : Int} (nonzero : d ≠ 0) :
    n.tmod d < 0 ↔ ¬ (0 ≤ n ∨ d ∣ n) := by
  constructor
  · intro negative cond
    rcases cond with nonneg | divides
    · exact absurd (Int.tmod_nonneg d nonneg) (by omega)
    · rw [Int.tmod_eq_zero_of_dvd divides] at negative
      omega
  · intro cond
    have emod := @Int.emod_eq_tmod n d
    rw [ite_eq_right cond] at emod
    have lt := Int.emod_lt n nonzero
    omega

/-- The Euclidean division of `lean_int_ediv` is `Int.ediv`. -/
theorem ediv_value (n : Int) {d : Int} (nonzero : d ≠ 0) :
    (if n.tmod d < 0 then (if 0 < d then n.tdiv d - 1 else n.tdiv d + 1) else n.tdiv d) =
      n / d := by
  rw [Int.ediv_eq_tdiv]
  by_cases cond : 0 ≤ n ∨ d ∣ n
  · rw [ite_eq_right (fun negative => (tmod_neg_iff nonzero).mp negative cond), ite_eq_left cond,
      Int.sub_zero]
  · rw [ite_eq_left ((tmod_neg_iff nonzero).mpr cond), ite_eq_right cond]
    rcases Int.lt_or_gt_of_ne nonzero with negative | positive
    · rw [ite_eq_right (by omega), Int.sign_eq_neg_one_of_neg negative]
      omega
    · rw [ite_eq_left positive, Int.sign_eq_one_of_pos positive]

/-- The Euclidean remainder of `lean_int_emod` is `Int.emod`. -/
theorem emod_value (n : Int) {d : Int} (nonzero : d ≠ 0) :
    (if n.tmod d < 0 then (if 0 < d then n.tmod d + d else n.tmod d - d) else n.tmod d) =
      n % d := by
  rw [Int.emod_eq_tmod]
  by_cases cond : 0 ≤ n ∨ d ∣ n
  · rw [ite_eq_right (fun negative => (tmod_neg_iff nonzero).mp negative cond), ite_eq_left cond]
    omega
  · rw [ite_eq_left ((tmod_neg_iff nonzero).mpr cond), ite_eq_right cond]
    rcases Int.lt_or_gt_of_ne nonzero with negative | positive
    · rw [ite_eq_right (by omega), Int.ofNat_natAbs_of_nonpos (by omega)]
      omega
    · rw [ite_eq_left positive, Int.natAbs_of_nonneg (by omega)]

/-- On the tagged words of two small `Int`s with no early return, the `int64_t` result is the Lean
result. -/
theorem value_tagged (op : IntArith) {a b : Int} (fa : IntSmall a) (fb : IntSmall b)
    (late : op.early (taggedWord (intPayload a)) (taggedWord (intPayload b)) = none) :
    op.value (taggedWord (intPayload a)) (taggedWord (intPayload b)) = op.apply a b := by
  have nonzero : op = .tdiv ∨ op = .tmod ∨ op = .ediv ∨ op = .emod → b ≠ 0 := by
    intro divides zero
    subst zero
    rcases divides with rfl | rfl | rfl | rfl <;>
      simp [early, scalar_tagged fb] at late
  simp only [value, scalar_tagged fa, scalar_tagged fb]
  cases op
  case ediv => exact ediv_value a (nonzero (by simp))
  case emod => exact emod_value a (nonzero (by simp))
  all_goals rfl

/--
**The fast paths against the Lean definitions.** On the tagged words of every `a` and `b`
between `-2 ^ 31` and `2 ^ 31`, the fast path of every operation `op` returns the tagged word of
the Lean `op.apply a b` exactly when that result is small; otherwise it calls the runtime.
-/
theorem fastPath_tagged (op : IntArith) {a b : Int} (fa : IntSmall a) (fb : IntSmall b) :
    op.fastPath (taggedWord (intPayload a)) (taggedWord (intPayload b)) =
      if IntSmall (op.apply a b) then some (taggedWord (intPayload (op.apply a b))) else none := by
  unfold fastPath
  split
  · rename_i w returned
    have zero : b = 0 := by
      cases op <;> simp only [early] at returned <;> first
        | cases returned
        | (rw [scalar_tagged fb] at returned
           split at returned <;> first | assumption | cases returned)
    subst zero
    cases op <;> simp only [early, scalar_tagged fb, ite_true] at returned <;> cases returned <;>
      simp only [apply, Int.tdiv_zero, Int.tmod_zero, Int.ediv_zero, Int.emod_zero,
        ite_eq_left fa] <;> rfl
  · rename_i late
    rw [value_tagged op fa fb late]
    rfl

/-! ## The runtime functions as contracts -/

/--
An outcome `result`, `finalMemory` built from `memory` as Lean's runtime builds the `Int` `i`:
the tagged word of the payload of `i` with the memory unchanged when `i` is small (`IntSmall`),
otherwise one fresh MPZ object (`Allocates`).
-/
def Builds (ghost : MpzGhost) (memory : Memory.State) (i : Int) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  (IntSmall i ∧ result = .long (taggedWord (intPayload i)) ∧ finalMemory = memory) ∨
    (¬ IntSmall i ∧ Allocates ghost memory i result finalMemory)

/-- The ghost reads the tagged word of the payload of a small `Int` as that `Int`. -/
theorem intOf_tagged (ghost : MpzGhost) (memory : Memory.State) {i : Int} (small : IntSmall i) :
    ghost.intOf memory (.long (taggedWord (intPayload i))) = some i := by
  have fits := Source.Model.intPayload_lt i
  have bound_eq : Source.Model.bound = 2 ^ 63 := rfl
  have below : intPayload i < Source.Model.bound := by omega
  have half : (taggedWord (intPayload i)).toNat / 2 = intPayload i := by
    rw [MpzGhost.taggedWord_toNat below]
    omega
  simp only [MpzGhost.intOf]
  rw [half, ite_eq_left ⟨MpzGhost.taggedWord_odd below, fits⟩,
    Source.Model.intOfPayload_intPayload small]

/-- The ghost reads a built result back as its integer. -/
theorem Builds.intOf {ghost : MpzGhost} {memory finalMemory : Memory.State} {i : Int}
    {result : Value} (builds : Builds ghost memory i result finalMemory) :
    ghost.intOf finalMemory result = some i := by
  rcases builds with ⟨small, rfl, -⟩ | ⟨large, rfl, -, fresh, -⟩
  · exact intOf_tagged ghost finalMemory small
  · simp only [MpzGhost.intOf, ite_true, fresh, large, ite_false]

/-- A built result is determined by the integer and the frontier of the memory it is built
from. -/
theorem Builds.result_eq {ghost ghost' : MpzGhost}
    {memory memory' finalMemory finalMemory' : Memory.State} {i : Int} {result result' : Value}
    (frontier : memory.nextBlock = memory'.nextBlock)
    (builds : Builds ghost memory i result finalMemory)
    (builds' : Builds ghost' memory' i result' finalMemory') : result = result' := by
  rcases builds with ⟨small, rfl, -⟩ | ⟨large, rfl, -⟩ <;>
    rcases builds' with ⟨small', rfl, -⟩ | ⟨large', rfl, -⟩
  · rfl
  · exact absurd small large'
  · exact absurd small' large
  · rw [frontier]

/-- Every integer has a built outcome from a memory in which every integer has a fresh MPZ
object (`Satisfiable.allocates`, `Satisfiable.releases`). -/
theorem builds_exists {ghost : MpzGhost} {memory : Memory.State}
    (allocates : ∀ i : Int, ∃ result finalMemory, Allocates ghost memory i result finalMemory)
    (i : Int) : ∃ result finalMemory, Builds ghost memory i result finalMemory := by
  by_cases small : IntSmall i
  · exact ⟨_, _, .inl ⟨small, rfl, rfl⟩⟩
  · obtain ⟨result, finalMemory, allocates⟩ := allocates i
    exact ⟨result, finalMemory, .inr ⟨small, allocates⟩⟩

/--
The outcome `result`, `finalMemory` of a runtime function that returns the integer `i` from
`memory` with the effect `effect`: a built result (`Builds`); a retained argument `v`, read as
`i` and returned with one more reference (`Retains`); or, for a consumed argument `v`, the
release of `v` (`Releases`) followed by a result built from the memory it leaves.
-/
def Returns (ghost : MpzGhost) (memory : Memory.State) :
    Effect → Int → Value → Memory.State → Prop
  | .built, i, result, finalMemory => Builds ghost memory i result finalMemory
  | .retained v, i, result, finalMemory =>
      ghost.intOf memory v = some i ∧ Retains ghost memory v result finalMemory
  | .consumed v, i, result, finalMemory =>
      ∃ middle, Releases ghost memory v middle ∧ Builds ghost middle i result finalMemory

/-- The ghost reads the result of `Returns` back as its integer. -/
theorem intOf_of_returns {ghost : MpzGhost} {memory finalMemory : Memory.State} {effect : Effect}
    {i : Int} {result : Value} (returns : Returns ghost memory effect i result finalMemory) :
    ghost.intOf finalMemory result = some i := by
  cases effect with
  | built => exact Builds.intOf returns
  | retained v => rw [returns.2.intOf_eq, returns.1]
  | consumed v =>
      obtain ⟨_, _, builds⟩ := returns
      exact Builds.intOf builds

/-- The result value of `Returns` is determined by the memory, the effect and the integer. -/
theorem Returns.result_eq {ghost ghost' : MpzGhost} {memory finalMemory finalMemory' : Memory.State}
    {effect : Effect} {i : Int} {result result' : Value}
    (returns : Returns ghost memory effect i result finalMemory)
    (returns' : Returns ghost' memory effect i result' finalMemory') : result = result' := by
  cases effect with
  | built => exact Builds.result_eq rfl returns returns'
  | retained v => exact returns.2.1.trans returns'.2.1.symm
  | consumed v =>
      obtain ⟨_, releases, builds⟩ := returns
      obtain ⟨_, releases', builds'⟩ := returns'
      exact Builds.result_eq (releases.nextBlock_eq.trans releases'.nextBlock_eq.symm) builds
        builds'

/-- The `int64_t` word of an `Int`: its residue modulo `2 ^ 64`. -/
def int64Word (i : Int) : UInt64 :=
  UInt64.ofNat (i % 2 ^ 64).toNat

/-- Two `Int`s of the `int64_t` range with the same word are equal. -/
theorem int64Word_inj {i j : Int} (fi : -2 ^ 63 ≤ i ∧ i < 2 ^ 63) (fj : -2 ^ 63 ≤ j ∧ j < 2 ^ 63)
    (same : int64Word i = int64Word j) : i = j := by
  have words := congrArg UInt64.toNat same
  simp [int64Word] at words
  omega

/--
The runtime functions that the inline functions of the family call: the slow path `op.symbol`
of an operation (`big op`), on two `lean_object *`, `lean_big_int64_to_int` (lean.h:1943),
which `lean_int64_to_int` calls on an `int64_t` result outside `[INT_MIN, INT_MAX]`, and
`lean_int_big_neg` (`neg`, lean.h:1925), which `lean_int_neg` calls on a big integer.
-/
inductive Slow
  | big (op : IntArith)
  | int64ToInt
  | neg

namespace Slow

/-- The C symbol and signature of the runtime function. -/
def spec : Slow → RuntimeHeaderClight.ExternalSpec
  | .big op =>
      ⟨op.symbol,
        [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
          RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  | .int64ToInt =>
      ⟨"lean_big_int64_to_int", [ScalarClight.signedLongType],
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  | .neg =>
      ⟨"lean_int_big_neg", [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩

/--
The domain on which `lean.h` calls the runtime function, with the integer `i` it must return:

* `big op`: two values that the ghost reads as `a` and `b` (`MpzGhost.intOf`) and that are not
  both tagged words, `i = op.apply a b`;
* `int64ToInt`: the `int64_t` word of a `v` of the `int64_t` range that is not small, `i = v`;
* `neg`: a value that is not a tagged word and that the ghost reads as `a`, `i = -a`.
-/
def Domain : Slow → MpzGhost → Memory.State → List Value → Int → Prop
  | .big op, ghost, memory, arguments, i =>
      ∃ x y a b, arguments = [x, y] ∧ ¬ (IsTaggedWord x ∧ IsTaggedWord y) ∧
        ghost.intOf memory x = some a ∧ ghost.intOf memory y = some b ∧ i = op.apply a b
  | .int64ToInt, _, _, arguments, i =>
      ∃ v : Int, arguments = [.long (int64Word v)] ∧ (-2 ^ 63 ≤ v ∧ v < 2 ^ 63) ∧
        ¬ IntSmall v ∧ i = v
  | .neg, ghost, memory, arguments, i =>
      ∃ x a, arguments = [x] ∧ ¬ IsTaggedWord x ∧ ghost.intOf memory x = some a ∧ i = -a

/-- The arguments of a call of the domain fix its integer. -/
theorem Domain.unique {s : Slow} {ghost : MpzGhost} {memory : Memory.State}
    {arguments : List Value} {i i' : Int} (domain : s.Domain ghost memory arguments i)
    (domain' : s.Domain ghost memory arguments i') : i = i' := by
  cases s with
  | big op =>
      obtain ⟨x, y, a, b, rfl, -, hx, hy, rfl⟩ := domain
      obtain ⟨x', y', a', b', same, -, hx', hy', rfl⟩ := domain'
      obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using same
      rw [Option.some.inj (hx.symm.trans hx'), Option.some.inj (hy.symm.trans hy')]
  | int64ToInt =>
      obtain ⟨v, rfl, fv, -, rfl⟩ := domain
      obtain ⟨v', same, fv', -, rfl⟩ := domain'
      exact int64Word_inj fv fv' (by simpa using same)
  | neg =>
      obtain ⟨x, a, rfl, -, hx, rfl⟩ := domain
      obtain ⟨x', a', same, -, hx', rfl⟩ := domain'
      obtain rfl : x = x' := by simpa using same
      rw [Option.some.inj (hx.symm.trans hx')]

/-- The effect of a call of the runtime function: that of the operation for `big op`
(`IntArith.effect`), otherwise a built result. -/
def effect : Slow → List Value → Effect
  | .big op, [x, y] => op.effect x y
  | .big _, _ | .int64ToInt, _ | .neg, _ => .built

/-- A call of the domain that retains its argument `v` reads `v` as its integer: the remainders
of an integer by the tagged zero are that integer. -/
theorem Domain.retained {s : Slow} {ghost : MpzGhost} {memory : Memory.State}
    {arguments : List Value} {i : Int} {v : Value} (domain : s.Domain ghost memory arguments i)
    (retained : s.effect arguments = .retained v) : ghost.intOf memory v = some i := by
  cases s with
  | big op =>
      obtain ⟨x, y, a, b, rfl, -, hx, hy, rfl⟩ := domain
      have zero : intPayload 0 = 0 := by decide
      have readZero := intOf_tagged ghost memory (i := 0) (by decide)
      rw [zero] at readZero
      cases op
      case tmod | emod =>
        obtain ⟨rfl, rfl⟩ := Effect.remainder_retained retained
        rw [readZero] at hy
        cases hy
        simpa [apply] using hx
      all_goals cases retained
  | int64ToInt | neg => cases retained

end Slow

/-- At a satisfiable ghost every call of a domain whose effect is ready has an outcome of
`Returns`: the tagged word, the fresh block of `Satisfiable.allocates`, the retained argument
with its count incremented (`Satisfiable.retains`), or the release of a consumed argument
followed by a built result (`Satisfiable.releases`), by `Satisfiable.outcome_exists`. -/
theorem returns_exists {ghost : MpzGhost} {s : Slow} {memory : Memory.State}
    {arguments : List Value} {i : Int} (satisfiable : Satisfiable ghost memory)
    (domain : s.Domain ghost memory arguments i) (ready : (s.effect arguments).Ready memory) :
    ∃ result finalMemory, Returns ghost memory (s.effect arguments) i result finalMemory :=
  satisfiable.outcome_exists ready (builds_exists · i) (Outcome := (Returns ghost memory · i)) id
    (fun retained retains => ⟨domain.retained retained, retains⟩) fun releases builds =>
      ⟨_, releases, builds⟩

/-- The runtime functions of the family as a `Contract.Family`: the slow path of every
operation, `lean_big_int64_to_int` and `lean_int_big_neg`, with the domains `Slow.Domain`,
the effects `Slow.effect` and the outcomes `Returns`. Its contracts are `family.entries`. -/
def family : Family Slow Int where
  all := all.map .big ++ [.int64ToInt, .neg]
  mem_all s := by
    cases s with
    | big op => exact List.mem_append_left _ (List.mem_map_of_mem (mem_all op))
    | int64ToInt | neg => simp
  spec := Slow.spec
  Domain := Slow.Domain
  effect := Slow.effect
  Returns := Returns
  domain_unique := Slow.Domain.unique
  result_eq := Returns.result_eq
  returns_exists := returns_exists

/-- **The domains are inhabited.** Every runtime function of the family has a call of its domain
at `MpzGhost.ofExtent`: for `big op`, the big integer `-2 ^ 40` of the block of
`MpzGhost.ofExtent_allocate` and the tagged `0`; for `int64ToInt`, the word of `2 ^ 31`; for
`neg`, the big integer `-2 ^ 40`. -/
theorem domain_exists (s : Slow) :
    ∃ memory arguments i, s.Domain MpzGhost.ofExtent memory arguments i := by
  let memory := (Memory.empty.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1
  have big : MpzGhost.ofExtent.intOf memory (.pointer Memory.empty.nextBlock Offset.zero) =
      some (-2 ^ 40) := by
    simp only [MpzGhost.intOf, ite_true, memory, MpzGhost.ofExtent_allocate]
    exact ite_eq_right (by decide)
  cases s with
  | big op =>
      exact ⟨memory, [.pointer Memory.empty.nextBlock Offset.zero, .long (taggedWord 0)], _,
        _, _, _, _, rfl, fun tagged => tagged.1, big, intOf_tagged _ _ (i := 0) (by decide), rfl⟩
  | int64ToInt =>
      exact ⟨Memory.empty, [.long (int64Word (2 ^ 31))], _, _, rfl, by decide, by decide, rfl⟩
  | neg => exact ⟨memory, [.pointer Memory.empty.nextBlock Offset.zero], _, _, _, rfl, id, big, rfl⟩

-- The row of the family: the `Int` arithmetic externs of the source table
-- (`Source.Model.IntOp.names`) call its runtime functions from their inline `lean.h` functions
-- (`slowCall`, and `lean_int_big_neg` from `lean_int_neg`).
attribute [contract_family_of domain_exists called_by
  Source.Model.IntOp.all Source.Model.IntOp.name] family

/-! ## The inline functions -/

/-- The runtime function and arguments of the call that the inline function of `op` makes on
`x` and `y` when its fast path does not return: `lean_big_int64_to_int` on the `int64_t` result
when both are tagged words, otherwise the slow path `op.symbol` on `x` and `y`. -/
def slowCall (op : IntArith) (x y : Value) : Slow × List Value :=
  match x, y with
  | .long wx, .long wy =>
      if wx % 2 = 1 ∧ wy % 2 = 1 then (.int64ToInt, [.long (int64Word (op.value wx wy))])
      else (.big op, [x, y])
  | _, _ => (.big op, [x, y])

/--
The meaning of the inline function of `op` (lean.h:2004-2173) on the arguments `x`, `y` at
`runtime` from `memory`: on two tagged words whose fast path returns (`fastPath`) that word with
the memory unchanged, otherwise a call of the runtime function of `slowCall` with the empty trace.
-/
def Inline (runtime : Runtime.Interface) (op : IntArith) (x y : Value) (memory : Memory.State)
    (result : Value) (finalMemory : Memory.State) : Prop :=
  (∃ wx wy w, x = .long wx ∧ y = .long wy ∧ wx % 2 = 1 ∧ wy % 2 = 1 ∧
      op.fastPath wx wy = some w ∧ result = .long w ∧ finalMemory = memory) ∨
    ((∀ wx wy, x = .long wx → y = .long wy → wx % 2 = 1 → wy % 2 = 1 →
        op.fastPath wx wy = none) ∧
      runtime.externalCall (family.entry (op.slowCall x y).1).external (op.slowCall x y).2 memory
        runtime.emptyTrace result finalMemory)

/-- A word that the ghost reads as `a` with its low bit set is the tagged word of the payload of
`a`, and `a` is small. -/
theorem tagged_of_intOf {ghost : MpzGhost} {memory : Memory.State} {w : UInt64} {a : Int}
    (odd : w % 2 = 1) (read : ghost.intOf memory (.long w) = some a) :
    IntSmall a ∧ w = taggedWord (intPayload a) := by
  have bound_eq : Source.Model.bound = 2 ^ 63 := rfl
  simp only [MpzGhost.intOf] at read
  split at read
  · rename_i cond
    cases read
    obtain ⟨small, payload⟩ := Source.Model.intPayload_intOfPayload cond.2
    refine ⟨small, UInt64.toNat_inj.mp ?_⟩
    have oddNat : w.toNat % 2 = 1 := by
      simpa [UInt64.toNat_mod] using congrArg UInt64.toNat odd
    rw [payload, MpzGhost.taggedWord_toNat (by omega)]
    omega
  · cases read

/-- The Lean results of the family on two small `Int`s are in the `int64_t` range. -/
theorem apply_bounds (op : IntArith) {a b : Int} (fa : IntSmall a) (fb : IntSmall b) :
    -2 ^ 63 ≤ op.apply a b ∧ op.apply a b < 2 ^ 63 := by
  obtain ⟨la, ha⟩ := fa
  obtain ⟨lb, hb⟩ := fb
  by_cases zero : b = 0
  · subst zero
    cases op <;> simp only [apply, Int.tdiv_zero, Int.tmod_zero, Int.ediv_zero, Int.emod_zero,
      Int.add_zero, Int.sub_zero, Int.mul_zero] <;> omega
  cases op
  case add | sub => simp only [apply]; omega
  case mul =>
    have product : (a * b).natAbs ≤ 2 ^ 31 * 2 ^ 31 := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (by omega) (by omega)
    simp only [apply]
    omega
  case tdiv =>
    have := Int.natAbs_tdiv_le_natAbs a b
    simp only [apply]
    omega
  case tmod =>
    have := Int.natAbs_tmod a b
    have := Nat.mod_le a.natAbs b.natAbs
    simp only [apply]
    omega
  case ediv =>
    have := Int.natAbs_tdiv_le_natAbs a b
    have quotient := @Int.ediv_eq_tdiv a b
    simp only [apply]
    split at quotient
    · omega
    · rcases Int.lt_or_gt_of_ne zero with negative | positive
      · rw [Int.sign_eq_neg_one_of_neg negative] at quotient
        omega
      · rw [Int.sign_eq_one_of_pos positive] at quotient
        omega
  case emod =>
    have := Int.emod_nonneg a zero
    have := Int.emod_lt a zero
    simp only [apply]
    omega

/--
**The meaning of the inline functions under the contracts.** At every runtime that includes the
contracts of the family at `ghost` (`ContractLayer.IncludesOf family.entries`), where `ghost`
admits every call of their domains from `memory` (`family.Admits`; `MpzGhost.ofExtent` does,
`Family.ofExtent_admits`), the inline function of every operation `op` on two values that the
ghost reads as `a` and `b`, whose effect is ready (`Effect.Ready`: always for a built result), has
an outcome that returns the Lean `op.apply a b` with the effect of its call (`Returns`, `effect`):
its fast path on two tagged words, or the call of its runtime function.
-/
theorem inline_returns {runtime : Runtime.Interface} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf family.entries runtime ghost) {memory : Memory.State}
    (admits : family.Admits ghost memory)
    (op : IntArith) {x y : Value} {a b : Int} (readX : ghost.intOf memory x = some a)
    (readY : ghost.intOf memory y = some b) (ready : (op.effect x y).Ready memory) :
    ∃ result finalMemory, op.Inline runtime x y memory result finalMemory ∧
      Returns ghost memory (op.effect x y) (op.apply a b) result finalMemory := by
  have call : ∀ {s : Slow} {arguments : List Value},
      s.Domain ghost memory arguments (op.apply a b) → (s.effect arguments).Ready memory →
        ∃ result finalMemory,
          runtime.externalCall (family.entry s).external arguments memory runtime.emptyTrace result
            finalMemory ∧ Returns ghost memory (s.effect arguments) (op.apply a b) result
              finalMemory :=
    fun domain ready => family.call_returns includes admits domain ready
  by_cases tagged : IsTaggedWord x ∧ IsTaggedWord y
  · obtain ⟨wx, rfl, oddX⟩ := tagged.1.exists_long
    obtain ⟨wy, rfl, oddY⟩ := tagged.2.exists_long
    obtain ⟨fa, rfl⟩ := tagged_of_intOf oddX readX
    obtain ⟨fb, rfl⟩ := tagged_of_intOf oddY readY
    have fast := op.fastPath_tagged fa fb
    by_cases small : IntSmall (op.apply a b)
    · rw [ite_eq_left small] at fast
      rw [effect_long]
      exact ⟨_, _, .inl ⟨_, _, _, rfl, rfl, oddX, oddY, fast, rfl, rfl⟩, .inl ⟨small, rfl, rfl⟩⟩
    · rw [ite_eq_right small] at fast
      have notFast : ∀ wx wy, Value.long (taggedWord (intPayload a)) = .long wx →
          Value.long (taggedWord (intPayload b)) = .long wy → wx % 2 = 1 → wy % 2 = 1 →
            op.fastPath wx wy = none := by
        intro wx wy sameX sameY _ _
        cases sameX
        cases sameY
        exact fast
      have late : op.early (taggedWord (intPayload a)) (taggedWord (intPayload b)) = none := by
        unfold fastPath at fast
        split at fast
        · cases fast
        · assumption
      have slow :
          op.slowCall (.long (taggedWord (intPayload a))) (.long (taggedWord (intPayload b))) =
            (.int64ToInt, [.long (int64Word (op.apply a b))]) := by
        simp only [slowCall, oddX, oddY, and_self, ite_true, value_tagged op fa fb late]
      obtain ⟨result, finalMemory, external, returns⟩ :=
        call (s := .int64ToInt) ⟨_, rfl, apply_bounds op fa fb, small, rfl⟩ trivial
      rw [effect_long]
      exact ⟨result, finalMemory, .inr ⟨notFast, by rw [slow]; exact external⟩, returns⟩
  · have slow : op.slowCall x y = (.big op, [x, y]) := by
      unfold slowCall
      split
      · rw [ite_eq_right (fun odd => tagged ⟨odd.1, odd.2⟩)]
      · rfl
    have notFast : ∀ wx wy, x = .long wx → y = .long wy → wx % 2 = 1 → wy % 2 = 1 →
        op.fastPath wx wy = none := by
      intro wx wy sameX sameY oddX oddY
      subst sameX sameY
      exact absurd ⟨oddX, oddY⟩ tagged
    obtain ⟨result, finalMemory, external, returns⟩ :=
      call (s := .big op) (arguments := [x, y]) ⟨x, y, a, b, rfl, tagged, readX, readY, rfl⟩
        ready
    exact ⟨result, finalMemory, .inr ⟨notFast, by rw [slow]; exact external⟩, returns⟩


end IntArith

end Contract

end CertiLean.CompCert.V318.Concrete.Runtime
