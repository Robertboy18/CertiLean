/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.PartialRun

/-!
# Returning an allocated closure

The Clight function must name the declared callee and use the allocation
and setter primitives with their actual signatures. Execution establishes
the code pointer, the arity and every stored argument in the final heap.
-/

@[expose] public section

namespace CertiLean.EmitC.Partial
open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)
open CertiLean.Runtime.Header.Inline EndToEnd Source.Claim
open GeneratedMain RuntimeRefinement DirectCall Callback ClosureRuntimeLayer
local notation "ctx" => LP64ClightContext.context

/-- Read the inputs of consecutive setter calls. This is only a candidate.
The complete syntax including indices and types is checked by `Checked.body`. -/
def operands? : Clight.Statement → Option (List Operand)
  | .sequence (.sequence _ (.call none _ [_, _, .variable x _])) rest =>
    (operands? rest).map (.param x :: ·)
  | .sequence (.sequence _ (.call none _ [_, _, .tempVariable x _])) rest =>
    (operands? rest).map (.temp x :: ·)
  | .sequence .skip (.return _) => some []
  | _ => none

/-- Read a candidate layout and the actual entry addressed by the closure. -/
noncomputable def inspect (i : Closing.Input) : Option (Layout × Clight.Fundef × List Operand) := do
  let .label start (.sequence (.sequence (.sequence .skip
    (.call (some tmp) _ [.cast (.variable callee _) _, _, _]))
    (.assign (.variable dst _) _)) rest) := i.function.body | none
  let some (.function df) := lookupKey callee.toNat i.program.input.definitions | none
  let ops ← operands? rest
  return (⟨i.function.parameters, live ops, callee, start, dst, tmp⟩, df, ops)

/-- The entire body matters, including the temporary declarations and the
order of stores. -/
def function (l : Layout) (df : Clight.Fundef) (arity : Nat) (ops : List Operand) :
    Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := l.parameters
  variables := [(l.dst, object)]
  temporaries := (boxes ops).reverse.map (fun t => (t, object)) ++ [(l.tmp, object)]
  body := .label l.start (.sequence (allocation l df arity ops.length) (tail l.dst 0 ops))

/-- Check the actual declaration and both external calls. In particular
the destination cannot alias a captured local variable. -/
structure Checked (i : Closing.Input) (l : Layout) (df : Clight.Fundef) (arity : Nat)
    (ops : List Operand) : Prop where
  body : i.function = function l df arity ops
  unique : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  values : (i.function.parameters.map Prod.snd).all byValue = true
  order : l.operands = live ops
  fresh : l.dst ∉ live ops
  code : lookupKey l.callee.toNat i.program.input.definitions = some (.function df)
  global : l.callee ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  partialCall : ops.length < arity
  fits : arity < 2 ^ 16
  allocator : lookupKey allocId.toNat i.program.input.definitions = some (.function
    (.external (allocationExternal ctx) PartialApplicationHeaderClight.allocationParameters
      object Clight.defaultCallingConvention))
  setter : lookupKey setId.toNat i.program.input.definitions = some (.function
    (.external (setterExternal ctx) (RuntimeHeaderClight.objectSetParameters ctx)
      .void Clight.defaultCallingConvention))
  allocFree : allocId ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  setFree : setId ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  boxFree : boxId ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program [i.identifier, boxId] = true
  targets : calledExternalsCheckKey i.program [i.identifier, boxId]
    [allocationExternal ctx, setterExternal ctx] = true

/-- Only canonical object words may cross the allocation boundary. -/
def Word (v : Value) : Prop := Scalar.CanonicalFor object v

variable {i : Closing.Input} {l : Layout} {df : Clight.Fundef}
  {arity : Nat} {ops : List Operand} {xs vs : List Value}

/-- Object words survive both the ABI cast and the 64-bit argument slot. -/
theorem Word.cast {v : Value} (h : Word v) (rt : Interface) :
    CastedValue (clightModel i.program rt) object v := by
  cases v <;> first | exact fun _ => rfl | exact False.elim h

theorem Word.load {v : Value} (h : Word v) :
    Memory.decode .int64 (Memory.encode .int64 v) = v :=
  Memory.decode_encode_of_canonical (type := object) rfl h

/-- Put erased and live words in the emitted order. -/
theorem arrange {var : Clight.Ident → Clight.CType → Option Value}
    (reads : List.Forall₂ (fun n v => var n object = some v) (live ops) vs)
    (valid : ∀ v ∈ vs, Word v) :
    List.Forall₂ (Supplies var) ops (expand (mask ops) vs) ∧
    ∀ v ∈ expand (mask ops) vs, Word v := by
  induction ops generalizing vs with
  | nil => exact ⟨.nil, by simp [mask, expand]⟩
  | cons op ops ih =>
    cases op with
    | param x =>
      change List.Forall₂ _ (x :: live ops) vs at reads
      cases reads with
      | cons read rest =>
        obtain ⟨matchTail, good⟩ := ih rest (fun v h => valid _ (List.mem_cons_of_mem _ h))
        refine ⟨.cons read matchTail, ?_⟩
        intro v h
        rcases List.mem_cons.mp h with rfl | tail
        · exact valid _ List.mem_cons_self
        · exact good _ tail
    | temp x =>
      obtain ⟨matchTail, good⟩ := ih reads valid
      refine ⟨.cons rfl matchTail, ?_⟩
      intro v h
      rcases List.mem_cons.mp h with rfl | tail
      · exact True.intro
      · exact good _ tail

/-- The returned pointer identifies all fixed fields as well as the exact
function named by the checked declaration. -/
def Captured (p : CheckedProgram) (name : Clight.Ident) (df : Clight.Fundef) (arity : Nat)
    (values : List Value) (m : Memory.State) (v : Value) : Prop :=
  ∃ b code, v = .pointer b Offset.zero ∧
    (Global.ofProgram p.input).findSymbol name = some code ∧
    (Global.ofProgram p.input).findFunctionPointer code = some df ∧
    ClosureObject m b 1 (.pointer code Offset.zero) arity values

/-- Run the whole body, returning the fresh closure and preserving
every block present before the call. -/
theorem Checked.executes (ok : Checked i l df arity ops)
    (length : l.parameters.length = xs.length)
    (members : Passes i.program (dispatcher i.program) l.parameters xs l.operands vs)
    (valid : ∀ v ∈ vs, Word v) (m : Memory.State) :
    let rt := dispatcher i.program
    ∃ final v tr, m.PreservesExistingBlocks final ∧
      Captured i.program l.callee df arity (expand (mask ops) vs) final v ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.calling (.internal i.function) xs .stop m) tr (.returning v .stop final) := by
  let p := i.program
  let rt := dispatcher p
  have params : i.function.parameters = l.parameters := by rw [ok.body]; rfl
  have ret : i.function.returnType = object := by rw [ok.body]; rfl
  obtain ⟨locals, temps, start, entry⟩ := Laws.functionEntry_nonempty p rt i.function xs m ok.unique
    (fun param h => byValueType_of_byValue
      (List.all_eq_true.mp ok.values param.2 (List.mem_map_of_mem h))) (params.symm ▸ length)
  have layer := closureRuntimeIncludes_dispatcher p
  have names := i.programCertificate.definitionNamesNodup
  let resolved := (Laws.globalEnvironment p rt start).functionDefinitionResolution names
    l.callee df (EndToEnd.mem_of_lookup (lookup_of_lookupKey ok.code))
  rw [ok.order, ← params] at members
  obtain ⟨allocated, var, ready, pre, built, reads, setup⟩ := allocate (i := i)
    entry members (fun _ h => Word.cast (i := i) (valid _ h) rt) layer
    ⟨names, EndToEnd.mem_of_lookup (lookup_of_lookupKey ok.allocator), ok.allocFree⟩
    resolved (entry.localAbsent ok.global) (by rw [ok.body]; exact List.mem_append_right _ List.mem_cons_self)
    ok.fresh ok.partialCall ok.fits (.sequence (tail l.dst 0 ops) .stop)
  obtain ⟨supplied, stored⟩ := arrange reads valid
  have size := supplied.length_eq
  have fit := ok.fits
  have lt := ok.partialCall
  obtain ⟨current, finished, mid, filled, run⟩ := built.fill layer
    ⟨names, EndToEnd.mem_of_lookup (lookup_of_lookupKey ok.setter), ok.setFree⟩
    (entry.localAbsent ok.setFree) (entry.localAbsent ok.boxFree)
    (by omega) (by simp only [List.length_nil, Nat.zero_add]; exact size.symm)
    supplied (fun _ h => Word.cast (i := i) (stored _ h) rt) ready .stop
  simp only [List.nil_append, List.length_nil] at filled run
  rw [size] at filled
  obtain ⟨final, post, kept, obj, endSteps⟩ :=
    filled.finish entry ret (fun _ h => (stored _ h).load) finished
  have body : i.function.body = .label l.start (.sequence (allocation l df arity ops.length)
      (tail l.dst 0 ops)) := congrArg Clight.Function.body ok.body
  have transitions := Steps.cons (.label (label := l.start)) <| Steps.cons .sequence <|
    setup.trans <| .cons .skipSequence <| run.trans endSteps
  rw [← body] at transitions
  exact ⟨final, _, _, kept, ⟨_, _, rfl, resolved.symbol, resolved.functionPointer, obj⟩,
    .cons (.internalFunction entry) transitions⟩

end CertiLean.EmitC.Partial
