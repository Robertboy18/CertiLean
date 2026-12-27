/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.StoreStore
public import CertiLean.CompCert.V318.Concrete.Model
public import CertiLean.Runtime.Concrete.Indexed

/-!
# Indexed contents for global byte initializers

A byte initializer normally adds one function update per byte. Reading the first byte of
a long literal then descends through all later writes. The compiled replay uses a single
indexed range with the same permissions, contents and failure behavior.
-/

public section

namespace CertiLean.CompCert.V318.Concrete.Global
open CertiLean.CompCert.V318 Memory

/-- A run of `int8` stores writes the low byte of each word in a single checked range. -/
private def storeRun (m : State) (b : Block) (start : Int) (words : List UInt32) : Option State :=
  m.storeBytes b start (words.map fun w => MemValue.byte (UInt8.ofNat (w.toNat % 256)))

/-- A byte access checks a single permission and has no alignment constraint. -/
private theorem byte_access (m : State) (b : Block) (q : Int) :
    m.validAccess .int8Unsigned b q .writable = m.hasPermission .current b q .writable := by
  simp [State.validAccess, State.rangePermission, chunkSize, aligned, chunkAlignment,
    show q + 1 - q = 1 by omega, allOffsets]

/-- A zero-length run leaves the whole state unchanged. -/
private theorem storeRun_nil (m : State) (b : Block) (start : Int) :
    storeRun m b start [] = some m := by
  simp [storeRun, State.storeBytes, State.rangePermission, allOffsets, setCells, updateBlock_self]

/-- Splitting off the first write preserves the remaining checks because stores leave
permissions unchanged. Updating the same block twice keeps the last row. -/
private theorem storeRun_cons (m : State) (b : Block) (start : Int) (w : UInt32) (ws : List UInt32) :
    storeRun m b start (w :: ws) =
      (m.store .int8Unsigned b start (.int w)).bind (fun next => storeRun next b (start + 1) ws) := by
  have len (q : Int) (n : Nat) : (q + Int.ofNat n - q).toNat = n := by
    rw [Int.ofNat_eq_natCast]
    omega
  simp only [storeRun, State.storeBytes, State.store, State.rangePermission, List.length_map,
    List.length_cons, len, allOffsets, List.map_cons,
    byte_access]
  cases h : m.hasPermission .current b start .writable <;> simp only [Bool.false_and,
    Bool.true_and, Bool.false_eq_true, ↓reduceIte, Option.bind_some, Option.bind_none]
  congr 1
  rw [updateBlock_same, updateBlock_updateBlock]
  rfl

/-- A zero fill is a run of repeated zero bytes. -/
private theorem zeros_eq (m : State) (b : Block) (start : Int) (n : Nat) :
    storeZeroBytes m b start n = storeRun m b start (List.replicate n 0) := by
  induction n generalizing m start with
  | zero => exact (storeRun_nil ..).symm
  | succ n ih =>
    rw [storeZeroBytes, List.replicate_succ, storeRun_cons]
    cases m.store .int8Unsigned b start (.int 0) with
    | none => rfl
    | some next => exact ih next (start + 1)

/-- An `int8` initializer stores one byte before advancing by one. -/
private theorem bytes_eq (env : Environment) (m : State) (b : Block) (start : Int)
    (ws : List UInt32) :
    storeInitDataList env b m start (ws.map .int8) = storeRun m b start ws := by
  induction ws generalizing m start with
  | nil => exact (storeRun_nil ..).symm
  | cons w ws ih =>
    rw [List.map_cons, storeInitDataList, storeInitData, storeRun_cons]
    cases m.store .int8Unsigned b start (.int w) with
    | none => rfl
    | some next => exact ih next (start + 1)

/-- Recognize byte runs without accepting a different kind of initializer. -/
private def byteWord : Clight.InitData → Option UInt32
  | .int8 w => some w
  | _ => none

/-- Recognition recovers the original typed initializers exactly. -/
private theorem words_eq {xs : List Clight.InitData} {ws : List UInt32}
    (h : xs.mapM byteWord = some ws) : xs = ws.map .int8 := by
  induction xs generalizing ws with
  | nil => simp at h; simp [← h]
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases x <;> simp [byteWord] at h
    cases hr : xs.mapM byteWord with
    | none => simp [hr] at h
    | some rest =>
      simp [hr] at h
      rw [← h, ih hr, List.map_cons]

/-- Writing a run twice over the same interval checks exactly the same permissions.
The later write replaces all earlier cells, so no intermediate zero buffer is needed. -/
private theorem replaceRun (m : State) (b : Block) (start : Int) (xs ys : List UInt32)
    (same : xs.length = ys.length) :
    (storeRun m b start xs).bind (fun z => storeRun z b start ys) = storeRun m b start ys := by
  simp only [storeRun, State.storeBytes, List.length_map, same]
  split
  · rename_i ok
    simp only [Option.bind_some, updateBlock_same, updateBlock_updateBlock]
    split
    · rw [setCells_setCells]
      simp [same]
    · next failed => exact False.elim (failed ok)
  · rfl

/-- The full length in bytes of an `int8` initializer list. -/
private theorem size_words (ws : List UInt32) :
    initDataListSize (ws.map .int8) = ↑ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [initDataListSize, initDataSize, ih, Int.add_comm]

/-- Keep the ordinary allocator for functions and mixed data. A run of bytes uses the
same allocation and final permission change, with a single contents update. -/
private def indexedGlobal (env : Environment) (m : State) (e : Clight.Ident × Clight.GlobDef) :
    Option State :=
  match e.2 with
  | .function _ => allocateGlobal env m e
  | .variable g =>
    match g.initializers.mapM byteWord with
    | none => allocateGlobal env m e
    | some ws => do
      let size : Int := ws.length
      let (a, b) := m.allocate 0 size
      let filled ← storeRun a b 0 ws
      filled.dropPermission b 0 size (globalPermission g)

/-- The recognized bytes overwrite exactly the zero-filled region. Allocation failures
and permission checks therefore coincide for every global and every input memory. -/
private theorem indexedGlobal_eq (env : Environment) (m : State) (e : Clight.Ident × Clight.GlobDef) :
    indexedGlobal env m e = allocateGlobal env m e := by
  unfold indexedGlobal
  split
  · rfl
  · rename_i g hg
    split
    · rfl
    · rename_i ws hw
      unfold allocateGlobal
      rw [hg]
      simp only [words_eq hw, size_words, storeZeros, Int.toNat_natCast, zeros_eq, bytes_eq]
      have filled := replaceRun (m.allocate 0 ws.length).1 (m.allocate 0 ws.length).2 0
        (List.replicate ws.length 0) ws (List.length_replicate ..)
      rw [← filled]
      cases storeRun (m.allocate 0 ws.length).1 (m.allocate 0 ws.length).2 0
          (List.replicate ws.length 0) with
      | none => rfl
      | some z =>
        simp only [Option.bind_some]
        cases storeRun z (m.allocate 0 ws.length).2 0 ws <;> rfl

/-- Load globals in their original order with indexed byte blocks. -/
def indexedInitialMemory (p : Clight.ProgramInput) : Option State :=
  p.definitions.foldlM (indexedGlobal (ofProgram p)) Memory.empty

/-- A read within a byte global no longer walks the writes to every later byte.
The kernel still reduces the original definition of CompCert initialization. -/
@[csimp] theorem initialMemory_eq_indexed : initialMemory = indexedInitialMemory := by
  funext p
  unfold initialMemory indexedInitialMemory
  generalize ofProgram p = env
  generalize Memory.empty = m
  induction p.definitions generalizing m with
  | nil => rfl
  | cons e es ih =>
    rw [allocateGlobals, List.foldlM_cons, indexedGlobal_eq]
    cases allocateGlobal env m e with
    | none => rfl
    | some next => exact ih next

end CertiLean.CompCert.V318.Concrete.Global
