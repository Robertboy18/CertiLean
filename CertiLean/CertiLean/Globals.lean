/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Expr
import CertiLean.Memory.Store
import LeanCodegen.CompCert.V318.Semantics.Steps

/-!
# Globals: the global environment, the initial memory and the initial state

For every program and every successful translation `Translate.program p = .OK q`:

* `Agrees env ge` relates our global environment to CompCert4Lean's (public names, symbols,
  definitions, next block, all through `Translate.ident`); `globalenv` proves it for
  `Global.ofProgram p` and the global environment of `q`, by induction over the definition list
  (`Agrees.foldl`).
* `find_symbol`, `find_funct_ptr` and `find_funct` are ours with blocks and functions translated;
  `type_of_fundef` is the translated type; `symbols` and `composites` are the `symbols` and
  `composites` fields of `Expr.Agrees` at the global environment of `q`.
* `init_mem`: whenever our initial memory exists, so does CompCert4Lean's, and the two agree
  (`CertiLean.Memory.Agrees`), through `store_zeros`, `store_init_data`, `store_init_data_list`,
  `alloc_global` and `alloc_globals`.
* `initial_state`: every initial state of ours, for every checked program and every runtime, is
  the call of a function with no arguments, and the translated call is an initial state of
  CompCert4Lean's Clight in an agreeing memory.
-/

namespace CertiLean.Globals

open LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open CompCert4Lean.Cfrontend CompCert4Lean.Lib CompCert4Lean.Lib.Maps
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Memory
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (Z zOfInt intOfZ intOfZ_zOfInt)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt (Z.of_nat Z.add Z.sub)
open Translate (ident)
open Values (val)

/-- CompCert4Lean's global environment `ge` is our environment `env`: the same public names, every
identifier bound to the translated block or unbound in both, every block bound to the translated
definition or unbound in both, and the same next block, all through `Translate.ident`. -/
structure Agrees (env : Global.Environment) (ge : Genv.t Clight.fundef Ctypes.type) : Prop where
  names : ge.genv_public = env.publicNames.map ident
  symbols : ∀ i, PTree.get (ident i) ge.genv_symb = (env.findSymbol i).map ident
  defs : ∀ b, PTree.get (ident b) ge.genv_defs = (env.findDefinition b).map Translate.globdef
  next : ge.genv_next = ident env.nextBlock

/-- The empty environments agree, at every list of public names. -/
theorem Agrees.empty (pub : List Clight.Ident) :
    Agrees (Global.empty pub) (Genv.empty_genv _ _ (pub.map ident)) where
  names := rfl
  symbols _ := PTree.gempty _ _
  defs _ := PTree.gempty _ _
  next := rfl

/-- Adding a definition to agreeing environments keeps them agreeing, at every definition. -/
theorem Agrees.add {env : Global.Environment} {ge : Genv.t Clight.fundef Ctypes.type}
    (h : Agrees env ge) (d : Clight.Ident × Clight.GlobDef) :
    Agrees (env.add d) (Genv.add_global ge (ident d.1, Translate.globdef d.2)) where
  names := h.names
  symbols i := by
    by_cases e : i = d.1
    · subst e
      exact (PTree.gss _ _ ge.genv_symb).trans
        (by rw [Global.add_findSymbol_self, h.next]; rfl)
    · exact (PTree.gso _ ge.genv_symb (fun e' => e (Values.ident_injective e'))).trans
        ((h.symbols i).trans (by rw [Global.add_findSymbol_of_ne _ _ _ e]))
  defs b := by
    by_cases e : b = env.nextBlock
    · subst e
      exact (congrArg (PTree.get _) (congrArg (PTree.set · _ ge.genv_defs) h.next)).trans
        ((PTree.gss _ _ ge.genv_defs).trans (by rw [Global.add_findDefinition_self]; rfl))
    · exact (congrArg (PTree.get _) (congrArg (PTree.set · _ ge.genv_defs) h.next)).trans
        ((PTree.gso _ ge.genv_defs (fun e' => e (Values.ident_injective e'))).trans
          ((h.defs b).trans (by rw [Global.add_findDefinition_of_ne _ _ _ e])))
  next := by
    show CompCert4Lean.Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.succ ge.genv_next = _
    rw [h.next, Global.add_nextBlock, Memory.ident_succ]

/-- Adding the translations of a list of definitions to agreeing environments keeps them
agreeing, at every list. -/
theorem Agrees.foldl : ∀ {env : Global.Environment} {ge : Genv.t Clight.fundef Ctypes.type}
    (ds : List (Clight.Ident × Clight.GlobDef)), Agrees env ge →
      Agrees (ds.foldl Global.Environment.add env)
        (Genv.add_globals ge (ds.map fun d => (ident d.1, Translate.globdef d.2)))
  | _, _, [], h => h
  | _, _, d :: ds, h => Agrees.foldl ds (h.add d)

/-- The translation of a program and its components: `Translate.program p = .OK q` fixes the
definitions, the public names and `main` of `q`. -/
theorem program_eq {p : Clight.ProgramInput} {q : Clight.program}
    (e : Translate.program p = .OK q) :
    q.prog_defs = p.definitions.map (fun d => (ident d.1, Translate.globdef d.2)) ∧
      q.prog_public = p.publicNames.map ident ∧ q.prog_main = ident p.main := by
  unfold Translate.program at e
  split at e
  · cases e
    exact ⟨rfl, rfl, rfl⟩
  · cases e

/-- **The global environments agree.** For every program `p` and every translation `q` of it,
the global environment of `q` is our environment of `p`. -/
theorem globalenv {p : Clight.ProgramInput} {q : Clight.program}
    (e : Translate.program p = .OK q) :
    Agrees (Global.ofProgram p) (Clight.globalenv q).genv_genv := by
  obtain ⟨hd, hp, -⟩ := program_eq e
  show Agrees _ (Genv.add_globals (Genv.empty_genv _ _ q.prog_public) q.prog_defs)
  rw [hd, hp]
  exact Agrees.foldl _ (Agrees.empty _)

variable {env : Global.Environment} {ge : Genv.t Clight.fundef Ctypes.type}

/-- `find_symbol` is our `findSymbol`, at every identifier. -/
theorem find_symbol (h : Agrees env ge) (i : Clight.Ident) :
    Genv.find_symbol ge (ident i) = (env.findSymbol i).map ident :=
  h.symbols i

/-- `find_funct_ptr` is our `findFunctionPointer` with the function translated, at every
block. -/
theorem find_funct_ptr (h : Agrees env ge) (b : Clight.Positive) :
    Genv.find_funct_ptr ge (ident b) = (env.findFunctionPointer b).map Translate.fundef := by
  unfold Genv.find_funct_ptr Genv.find_def Global.Environment.findFunctionPointer
  rw [h.defs b]
  cases env.findDefinition b with
  | none => rfl
  | some d => cases d <;> rfl

/-- `Ptrofs.eq` of the word of an offset with zero is the test for the zero offset, at every
offset. -/
theorem eq_zero (o : Offset) :
    Integers.Ptrofs.eq (Integers.Ptrofs.repr (Z.of_nat o.toNat))
      Integers.Ptrofs.zero = decide (o = Offset.zero) := by
  refine (Values.eq_int64 o Offset.zero).trans (Bool.eq_iff_iff.mpr ?_)
  rw [decide_eq_true_iff]
  show (o.toBitVec == (0 : UInt64).toBitVec) = true ↔ o = 0
  rw [beq_iff_eq, UInt64.toBitVec_inj]

/-- `find_funct` is our `findFunction` with the function translated, at every value. -/
theorem find_funct (h : Agrees env ge) (v : Value) :
    Genv.find_funct ge (val v) = (env.findFunction v).map Translate.fundef := by
  cases v
  case pointer b o =>
    show (if Integers.Ptrofs.eq (Integers.Ptrofs.repr (Z.of_nat o.toNat))
      Integers.Ptrofs.zero then Genv.find_funct_ptr ge (ident b) else none) =
        (if o = Offset.zero then env.findFunctionPointer b else none).map Translate.fundef
    rw [eq_zero]
    by_cases z : o = Offset.zero
    · simp only [z, decide_true, ↓reduceIte]
      exact find_funct_ptr h b
    · simp only [z, decide_false, ↓reduceIte]
      rfl
  all_goals rfl

/-- `Translate.types` is `List.map Translate.type`, at every list of types. -/
theorem types : ∀ ts : List Clight.CType, Translate.types ts = ts.map Translate.type
  | [] => rfl
  | t :: ts => congrArg (Translate.type t :: ·) (types ts)

/-- The type of a translated function is the translation of its type, for every function. -/
theorem type_of_fundef (f : Clight.Fundef) :
    Clight.type_of_fundef (Translate.fundef f) = Translate.type (ClightSemantics.fundefType f) := by
  cases f with
  | internal f =>
    show Ctypes.type.Tfunction ((f.parameters.map Translate.typed).map Prod.snd) _ _ =
      Ctypes.type.Tfunction (Translate.types (f.parameters.map Prod.snd)) _ _
    rw [types, List.map_map, List.map_map]
    rfl
  | external => rfl

/-- **Function pointers agree.** For every program `p`, every translation `q` of it, every block
`b` and every function `f` that we find at `b`, `find_funct_ptr` in the global environment of `q`
finds the translated `f` at the translated `b`. -/
theorem funct_ptr {p : Clight.ProgramInput} {q : Clight.program} (e : Translate.program p = .OK q)
    {b : Clight.Positive} {f : Clight.Fundef}
    (hf : (Global.ofProgram p).findFunctionPointer b = some f) :
    Genv.find_funct_ptr (Clight.globalenv q).genv_genv (ident b) = some (Translate.fundef f) :=
  (find_funct_ptr (globalenv e) b).trans (congrArg (Option.map Translate.fundef) hf)

/-- **Function values agree.** For every program `p`, every translation `q` of it, every value
`v` and every function `f` that we find at `v`, `find_funct` in the global environment of `q`
finds the translated `f` at the translated `v`. -/
theorem funct {p : Clight.ProgramInput} {q : Clight.program} (e : Translate.program p = .OK q)
    {v : Value} {f : Clight.Fundef} (hf : (Global.ofProgram p).findFunction v = some f) :
    Genv.find_funct (Clight.globalenv q).genv_genv (val v) = some (Translate.fundef f) :=
  (find_funct (globalenv e) v).trans (congrArg (Option.map Translate.fundef) hf)

/-- **Symbols agree.** For every checked program `p` and every translation `q` of its input, every
global symbol that we find is found in the global environment of `q` at the translated block: the
`symbols` field of `Expr.Agrees` at `ge := Clight.globalenv q`. -/
theorem symbols (p : CheckedProgram) {q : Clight.program} (e : Translate.program p.input = .OK q) :
    Expr.Symbols p (Clight.globalenv q) :=
  fun i _ hb => (find_symbol (globalenv e) i).trans (congrArg (Option.map ident) hb)

/-- **Composites agree.** For every checked program `p` and every translation `q` of its input,
the composite environment of the global environment of `q` agrees with ours: the `composites`
field of `Expr.Agrees` at `ge := Clight.globalenv q`. -/
theorem composites (p : CheckedProgram) {q : Clight.program}
    (e : Translate.program p.input = .OK q) :
    Composites.Agree p.composites (Clight.globalenv q).genv_cenv :=
  Composites.agree p e

/-! ## The initial memory -/

/-- The size of a translated init datum is ours, for every init datum. -/
theorem init_data_size (d : Clight.InitData) :
    CompCert4Lean.Common.AST.init_data_size (Translate.init d) =
      zOfInt (Global.initDataSize d) := by
  cases d
  case space n => exact Words.zOfInt_max n 0
  all_goals rfl

/-- The size of a list of translated init data is ours, for every list. -/
theorem init_data_list_size : ∀ ds : List Clight.InitData,
    CompCert4Lean.Common.AST.init_data_list_size (ds.map Translate.init) =
      zOfInt (Global.initDataListSize ds)
  | [] => rfl
  | d :: ds => by
      show Z.add (CompCert4Lean.Common.AST.init_data_size (Translate.init d))
        (CompCert4Lean.Common.AST.init_data_list_size (ds.map Translate.init)) = _
      rw [init_data_size, init_data_list_size ds, Words.zOfInt_add]
      rfl

variable {memory memory' : Memory.State} {m : Mem.mem}

/-- `k` zero bytes of ours stored from offset `o` are `store_zeros` of the count `n` with
`n.toNat = k`, at every block. -/
private theorem zero_bytes {b : Block} : ∀ (k : Nat) {memory : Memory.State} {m : Mem.mem}
    {o n : Int} {memory' : Memory.State}, n.toNat = k → CertiLean.Memory.Agrees memory m →
      Global.storeZeroBytes memory b o k = some memory' →
        ∃ m', CompCert4Lean.Common.Globalenvs.store_zeros m (ident b) (zOfInt o) (zOfInt n) = some m' ∧
          CertiLean.Memory.Agrees memory' m'
  | 0, memory, m, o, n, memory', hk, hm, hs => by
      cases hs
      refine ⟨m, ?_, hm⟩
      refine (CompCert4Lean.Common.Globalenvs.store_zeros.eq_1 _ _ _ _).trans ?_
      split
      · rfl
      · next hgt _ => exact absurd ((Words.lt_iff (a := 0) (b := n)).mp hgt) (by omega)
  | k + 1, memory, m, o, n, memory', hk, hm, hs => by
      unfold Global.storeZeroBytes at hs
      cases e : memory.store .int8Unsigned b o (.int 0) with
      | none => rw [e] at hs; cases hs
      | some stored =>
        rw [e] at hs
        obtain ⟨m1, h1, a1⟩ := CertiLean.Memory.store hm e
        obtain ⟨m2, h2, a2⟩ := zero_bytes k (n := n - 1) (by omega) a1 hs
        refine ⟨m2, ?_, a2⟩
        refine (CompCert4Lean.Common.Globalenvs.store_zeros.eq_1 _ _ _ _).trans ?_
        split
        · next hle _ => exact absurd ((Words.le_iff (a := n) (b := 0)).mp hle) (by omega)
        · have h1' : Mem.store .Mint8unsigned m (ident b) (zOfInt o)
              CompCert4Lean.Common.Values.Vzero = some m1 := h1
          rw [h1']
          show CompCert4Lean.Common.Globalenvs.store_zeros m1 (ident b) (Z.add (zOfInt o) (zOfInt 1))
            (Z.sub (zOfInt n) (zOfInt 1)) = some m2
          rw [Words.zOfInt_add, Words.zOfInt_sub]
          exact h2

/-- A zero fill of ours that succeeds succeeds in CompCert4Lean (`store_zeros`), and the memories
after it agree, at every block, offset and count. -/
theorem store_zeros (hm : CertiLean.Memory.Agrees memory m) {b : Block} {o n : Int}
    (hs : Global.storeZeros memory b o n = some memory') :
    ∃ m', CompCert4Lean.Common.Globalenvs.store_zeros m (ident b) (zOfInt o) (zOfInt n) = some m' ∧
      CertiLean.Memory.Agrees memory' m' :=
  zero_bytes _ rfl hm hs

/-- An init datum stored by us is stored by CompCert4Lean (`store_init_data`), and the memories
after it agree, at every init datum, block and offset, in agreeing global environments. -/
theorem store_init_data (h : Agrees env ge) (hm : CertiLean.Memory.Agrees memory m) {b : Block}
    {o : Int} {d : Clight.InitData} (hs : Global.storeInitData env memory b o d = some memory') :
    ∃ m', Genv.store_init_data ge m (ident b) (zOfInt o) (Translate.init d) = some m' ∧
      CertiLean.Memory.Agrees memory' m' := by
  cases d
  case space => cases hs; exact ⟨m, rfl, hm⟩
  case addressOf i z =>
    unfold Global.storeInitData at hs
    dsimp only at hs
    cases hf : env.findSymbol i with
    | none => rw [hf] at hs; cases hs
    | some t =>
      rw [hf] at hs
      obtain ⟨m', hst, a⟩ := CertiLean.Memory.store hm hs
      refine ⟨m', ?_, a⟩
      simp only [Genv.store_init_data, Translate.init, find_symbol h, hf, Option.map_some]
      rw [Expr.repr_ofInt]
      exact hst
  all_goals
    unfold Global.storeInitData at hs
    dsimp only at hs
    have k := CertiLean.Memory.store hm hs
    exact k

/-- A list of init data stored by us is stored by CompCert4Lean (`store_init_data_list`), and the
memories after it agree, at every list, block and offset, in agreeing global environments. -/
theorem store_init_data_list (h : Agrees env ge) {b : Block} : ∀ (ds : List Clight.InitData)
    {memory : Memory.State} {m : Mem.mem} {o : Int} {memory' : Memory.State},
    CertiLean.Memory.Agrees memory m → Global.storeInitDataList env b memory o ds = some memory' →
      ∃ m', Genv.store_init_data_list ge m (ident b) (zOfInt o) (ds.map Translate.init) =
        some m' ∧ CertiLean.Memory.Agrees memory' m'
  | [], _, m, _, _, hm, hs => by
      cases hs
      exact ⟨m, rfl, hm⟩
  | d :: ds, memory, m, o, memory', hm, hs => by
      unfold Global.storeInitDataList at hs
      cases e : Global.storeInitData env memory b o d with
      | none => rw [e] at hs; cases hs
      | some stored =>
        rw [e] at hs
        obtain ⟨m1, h1, a1⟩ := store_init_data h hm e
        obtain ⟨m2, h2, a2⟩ := store_init_data_list h ds a1 hs
        refine ⟨m2, ?_, a2⟩
        simp only [List.map_cons, Genv.store_init_data_list, h1, init_data_size]
        exact (congrArg (fun z => Genv.store_init_data_list ge m1 (ident b) z _)
          (Words.zOfInt_add _ _)).trans h2

/-- The permission CompCert4Lean gives a translated global variable (`perm_globvar`) is the
translation of ours, at every global variable. -/
theorem perm_globvar (v : Clight.GlobVar Clight.CType) :
    Genv.perm_globvar (Translate.globvar v) =
      CertiLean.Memory.permission (Global.globalPermission v) := by
  obtain ⟨_, _, ro, vol⟩ := v
  cases ro <;> cases vol <;> rfl

/-- A global definition allocated and initialized by us is allocated by CompCert4Lean
(`alloc_global`), and the memories after it agree, at every definition, in agreeing global
environments. -/
theorem alloc_global (h : Agrees env ge) (hm : CertiLean.Memory.Agrees memory m)
    {d : Clight.Ident × Clight.GlobDef} (hs : Global.allocateGlobal env memory d = some memory') :
    ∃ m', Genv.alloc_global ge m (ident d.1, Translate.globdef d.2) = some m' ∧
      CertiLean.Memory.Agrees memory' m' := by
  obtain ⟨i, g⟩ := d
  cases g with
  | function f =>
    have hs' : (memory.allocate 0 1).1.dropPermission (memory.allocate 0 1).2 0 1 .nonempty =
      some memory' := hs
    obtain ⟨a1, hb⟩ := CertiLean.Memory.alloc hm 0 1
    obtain ⟨m', hd, a⟩ := CertiLean.Memory.drop_perm a1 hs'
    refine ⟨m', ?_, a⟩
    show Mem.drop_perm (Mem.alloc m (zOfInt 0) (zOfInt 1)).1 (Mem.alloc m (zOfInt 0) (zOfInt 1)).2
      (zOfInt 0) (zOfInt 1) (CertiLean.Memory.permission .nonempty) = some m'
    rw [hb]
    exact hd
  | «variable» v =>
    unfold Global.allocateGlobal at hs
    dsimp only at hs
    split at hs
    · cases hs
    next zeroed hz =>
    split at hs
    · cases hs
    next stored hi =>
    obtain ⟨a1, hb⟩ := CertiLean.Memory.alloc hm 0 (Global.initDataListSize v.initializers)
    obtain ⟨m2, hz', a2⟩ := store_zeros a1 hz
    obtain ⟨m3, hi', a3⟩ := store_init_data_list h _ a2 hi
    obtain ⟨m', hd, a⟩ := CertiLean.Memory.drop_perm a3 hs
    refine ⟨m', ?_, a⟩
    rw [← hb] at hz' hi' hd
    simp only [Genv.alloc_global, Translate.globdef, Translate.globvar, init_data_list_size]
    split
    · next hn => exact absurd (hz'.symm.trans hn) nofun
    next m2' hz2 =>
    cases hz'.symm.trans hz2
    split
    · next hn => exact absurd (hi'.symm.trans hn) nofun
    next m3' hi3 =>
    cases hi'.symm.trans hi3
    exact (congrArg (Mem.drop_perm m3 _ _ _) (perm_globvar v)).trans hd

/-- A list of global definitions allocated by us is allocated by CompCert4Lean
(`alloc_globals`), and the memories after it agree, at every definition list, in agreeing global
environments. -/
theorem alloc_globals (h : Agrees env ge) : ∀ (ds : List (Clight.Ident × Clight.GlobDef))
    {memory : Memory.State} {m : Mem.mem} {memory' : Memory.State},
    CertiLean.Memory.Agrees memory m → Global.allocateGlobals env memory ds = some memory' →
      ∃ m', Genv.alloc_globals ge m (ds.map fun d => (ident d.1, Translate.globdef d.2)) =
        some m' ∧ CertiLean.Memory.Agrees memory' m'
  | [], _, m, _, hm, hs => by
      cases hs
      exact ⟨m, rfl, hm⟩
  | d :: ds, memory, m, memory', hm, hs => by
      unfold Global.allocateGlobals at hs
      cases e : Global.allocateGlobal env memory d with
      | none => rw [e] at hs; cases hs
      | some allocated =>
        rw [e] at hs
        obtain ⟨m1, h1, a1⟩ := alloc_global h hm e
        obtain ⟨m2, h2, a2⟩ := alloc_globals h ds a1 hs
        refine ⟨m2, ?_, a2⟩
        simp only [List.map_cons, Genv.alloc_globals, h1]
        exact h2

/-- The initial memory: whenever ours (`initialMemory`) exists, CompCert4Lean's `init_mem` of the
translated program exists and agrees with it, for every program and every successful
translation. -/
theorem init_mem {p : Clight.ProgramInput} {q : Clight.program}
    (e : Translate.program p = .OK q) (hm : Global.initialMemory p = some memory) :
    ∃ m, Genv.init_mem (Ctypes.program_of_program q) = some m ∧
      CertiLean.Memory.Agrees memory m := by
  obtain ⟨hd, -, -⟩ := program_eq e
  show ∃ m, Genv.alloc_globals (Clight.globalenv q).genv_genv Mem.empty q.prog_defs = some m ∧ _
  rw [hd]
  exact alloc_globals (globalenv e) _ CertiLean.Memory.empty hm

/-- The initial state: every initial state of ours, under every runtime, is a call of a function
`f` with no arguments and the empty continuation in a memory `memory`, and the call of the
translated `f` with the empty continuation, in a memory `m` that agrees with `memory`, is an
initial state of CompCert4Lean's Clight (`initial_state`), for every checked program and every
successful translation. -/
theorem initial_state (p : CheckedProgram) (runtime : Runtime.Interface) {q : Clight.program}
    (e : Translate.program p.input = .OK q) {s : ClightSemantics.State (clightModel p runtime)}
    (hs : ClightSemantics.InitialState (clightModel p runtime) p.input s) :
    ∃ (f : Clight.Fundef) (memory : Memory.State) (m : Mem.mem), s = .calling f [] .stop memory ∧
      Clight.initial_state q (.Callstate (Translate.fundef f) [] .Kstop m) ∧
      CertiLean.Memory.Agrees memory m := by
  cases hs with
  | main hmemory hsymbol hfunction htype =>
  obtain ⟨m, hm, a⟩ := init_mem e hmemory
  obtain ⟨-, -, hmain⟩ := program_eq e
  have hsy := (congrArg (Genv.find_symbol (Clight.globalenv q).genv_genv) hmain).trans
    ((find_symbol (globalenv e) p.input.main).trans (congrArg (Option.map ident) hsymbol))
  have hf := (find_funct_ptr (globalenv e) _).trans (congrArg (Option.map Translate.fundef) hfunction)
  refine ⟨_, _, m, rfl, .intro _ _ m hm hsy hf ?_, a⟩
  rw [type_of_fundef, htype]
  rfl

/-! ## Checks -/

/-- `int g = 7;` and nothing else: one public global variable `g` (identifier 1) of type `int`,
initialized to 7; `main` (identifier 2) is not defined. -/
private def sample : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(.one, .variable
      { info := .int .i32 .signed {}
        initializers := [.int32 7]
        readonly := false
        volatile := false })]
  publicNames := [.one]
  main := .bit0 .one

/-- `init_mem` at the program `sample`: its translation and our initial memory exist (both by
evaluation), so CompCert4Lean's initial memory exists and agrees with ours. -/
example : ∃ q memory m, Translate.program sample = .OK q ∧
    Global.initialMemory sample = some memory ∧
    Genv.init_mem (Ctypes.program_of_program q) = some m ∧ CertiLean.Memory.Agrees memory m := by
  obtain ⟨q, e⟩ : ∃ q, Translate.program sample = .OK q := ⟨_, rfl⟩
  obtain ⟨memory, hm⟩ : ∃ memory, Global.initialMemory sample = some memory := ⟨_, rfl⟩
  obtain ⟨m, h, a⟩ := init_mem e hm
  exact ⟨q, memory, m, e, hm, h, a⟩

end CertiLean.Globals
