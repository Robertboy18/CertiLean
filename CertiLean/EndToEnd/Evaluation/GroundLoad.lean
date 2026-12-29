/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Partial
public import CertiLean.EndToEnd.Evaluation.Cached.Static
public import CertiLean.Program.Ground.Represents

/-!
# Loading a ground object

The function reads the word held in a pointer global, casts it to the
object ABI and returns it. The call preserves every existing block.
The initialization and the source decoder can be supplied separately.
-/

@[expose] public section

namespace CertiLean.EmitC.GroundLoad
open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)
open CertiLean.Runtime.Header.Inline EndToEnd Source.Claim
open GeneratedMain RuntimeRefinement DirectCall Callback ClosureRuntimeLayer
open CompCert.V318.Concrete.Global ToClight
local notation "ctx" => LP64ClightContext.context

/-- The three names in a global read, and the type of the global. -/
structure Layout where
  start : Clight.Ident
  dst : Clight.Ident
  global : Clight.Ident
  type : Clight.CType

/-- Identify the source of the assignment. `Checked` validates its types,
the destination, the return and the rest of the function. -/
def inspect (fn : Clight.Function) : Option Layout := do
  let .label start (.sequence (.sequence .skip (.assign (.variable dst _)
    (.cast (.variable symbol ty) _))) _) := fn.body | none
  return ⟨start, dst, symbol, ty⟩

/-- The getter has no calls, even when the optimized IR has an increment
of an uncounted static object. -/
def body (l : Layout) : Clight.Statement :=
  .label l.start <| .sequence
    (.sequence .skip <| .assign (.variable l.dst object)
      (.cast (.variable l.global l.type) object))
    (.sequence .skip <| .return (some (.variable l.dst object)))

/-- Check the actual function and the pointer symbol in its own program. -/
structure Checked (i : Closing.Input) (l : Layout) (name : String) : Prop where
  bodyEq : i.function.body = body l
  symbol : l.global = LP64ClightContext.sourceIdentifier name
  globalType : l.type = object
  result : i.function.returnType = object
  dst : i.function.variables.find? (·.1 == l.dst) = some (l.dst, object)
  free : l.global ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  unique : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  params : (i.function.parameters.map Prod.snd).all byValue = true
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program [i.identifier] = true
  targets : calledExternalsCheckKey i.program [i.identifier] [] = true

variable {i : Closing.Input} {l : Layout} {name : String} {word : Value}
  {m : Memory.State} {block : Block} {xs : List Value}

/-- Execute the getter with any runtime, any arguments of the right arity
and any live global slot that stores an object word. -/
theorem Checked.executes (ok : Checked i l name) (rt : Interface)
    (length : i.function.parameters.length = xs.length)
    (address : (ofProgram i.program.input).findSymbol (LP64ClightContext.sourceIdentifier name) =
        some block)
    (valid : m.validBlock block) (read : m.load .int64 block 0 = some word)
    (objectWord : Partial.Word word) :
    ∃ final tr, m.PreservesExistingBlocks final ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.calling (.internal i.function) xs .stop m) tr (.returning word .stop final) := by
  let p := i.program
  obtain ⟨locals, temps, start, entry⟩ := Laws.functionEntry_nonempty p rt i.function xs m ok.unique
    (fun param h => byValueType_of_byValue
      (List.all_eq_true.mp ok.params param.2 (List.mem_map_of_mem h))) length
  have cast := Partial.Word.cast (i := i) objectWord rt
  have preserved := Memory.functionEntry_preservesExistingBlocks p rt entry
  have expr : EvalExpr (clightModel p rt) locals temps start
      (.variable l.global l.type) word := by
    have found : (clightModel p rt).findSymbol l.global = some block := by
      rw [ok.symbol]
      exact address
    refine .lvalue (.global (entry.localAbsent ok.free) found) ?_
    rw [ok.globalType]
    exact (preserved.load valid .int64 0).symm.trans read
  obtain ⟨b, localVar⟩ := entry.localLookup (List.mem_append_right i.function.parameters
    (List.mem_of_find?_eq_some ok.dst))
  have frame := Partial.wordFrame (i := i) entry
  obtain ⟨stored, assign⟩ :=
    (Memory.LocalAllocationInvariant.toStoresAvailable (runtime := rt) frame.allocated).scalar
      (value := word) (.pointer _ _) localVar
  have load := (Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) cast assign
  obtain ⟨final, free⟩ := (frame.allocated.assign (runtime := rt) assign).freeLocalsExists
    (Memory.functionEntry_localBlocksInjective p rt entry)
  have kept := (preserved.assignLocation (fun h =>
    Laws.functionEntryPreexistingBlockDistinctFromLocals p rt entry h localVar rfl) assign).freeList
      (Memory.functionEntry_blocksOfLocalsFresh p rt entry) free
  suffices ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
      (.executing i.function (body l) .stop locals temps start) tr (.returning word .stop final) by
    obtain ⟨_, steps⟩ := this
    rw [← ok.bodyEq] at steps
    exact ⟨_, _, kept, .cons (.internalFunction entry) steps⟩
  exact ⟨_, .cons .label <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.assign (.local localVar) (.cast expr (by rw [ok.globalType]; exact cast _))
      (cast _) assign) <| .cons .skipSequence <| .cons .sequence <| .cons .skipSequence <|
    .single (.returnSome (.lvalue (.local localVar) load) (ok.result ▸ cast _) free)⟩

/-- Every word in the static graph, including nested fields, arrays,
closures and strings, survives allocations outside the original memory. -/
theorem preserves {env : Global.Environment} {g : GroundValue} {later : Memory.State}
    (kept : m.PreservesExistingBlocks later) (rep : GroundRepresents m env word g) :
    GroundRepresents later env word g := by
  have load {b : Block} (valid : m.validBlock b) {chunk off v}
      (read : m.load chunk b off = some v) : later.load chunk b off = some v :=
    (kept.load valid chunk off).symm.trans read
  induction rep using GroundRepresents.rec
      (motive_2 := fun b off vs _ => m.validBlock b → FieldsRepresent later env b off vs) with
  | boxed n => exact .boxed n
  | string b o valid data bytes =>
    exact .string b o (kept.validBlock valid) data (bytes.ofPreservesExistingBlocks valid kept)
  | constructor b tag size fields words valid rc header _ scalars ih =>
    exact .constructor b tag size fields words (kept.validBlock valid) (load valid rc)
      (load valid header) (ih valid) fun k h => load valid (scalars k h)
  | array b size elements valid rc header length capacity _ ih =>
    exact .array b size elements (kept.validBlock valid) (load valid rc) (load valid header)
      (load valid length) (load valid capacity) (ih valid)
  | closure b target size symbol arity fixed valid rc header addr code count n _ ih =>
    exact .closure b target size symbol arity fixed (kept.validBlock valid) (load valid rc)
      (load valid header) addr (load valid code) (load valid count) (load valid n) (ih valid)
  | byteArray b size bytes valid rc header length capacity data =>
    exact .byteArray b size bytes (kept.validBlock valid) (load valid rc) (load valid header)
      (load valid length) (load valid capacity) fun k h => load valid (data k h)
  | nil b off => exact .nil b off
  | cons b off w g gs read _ _ ih rest =>
    rename_i valid
    exact .cons b off w g gs (load valid read) ih (rest valid)

/-- The getter ignores its parameters. It accepts every caller with the
right arity that still has all the program's initial blocks. -/
def inputs (i : Closing.Input) (rt : Interface) (initial : Memory.State) :
    Inputs Unit (ClightCall i.program rt) where
  Rep _ call := i.function.parameters.length = call.arguments.length ∧
    initial.PreservesExistingBlocks call.memory
  covers _ := ⟨⟨List.replicate i.function.parameters.length .undefined, initial, .stop⟩,
    List.length_replicate.symm, .refl _⟩

/-- The result of a call has the same word and the same representation
in the final heap as the initial static value. -/
def Returns (i : Closing.Input) (initial : Memory.State) (word : Value)
    (graph : GroundValue) : Prop :=
  ∀ rt, TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs i rt initial).atCalls fun _ _ h => h)
    ((⟨fun final (_ : Unit) v => v = word ∧ initial.PreservesExistingBlocks final ∧
        GroundRepresents final (ofProgram i.program.input) v graph,
        fun _ _ _ _ _ _ => Subsingleton.elim ..⟩ : MemRep Unit).outputs i.program rt)
    (fun _ => ())

/-- No assumption on runtime calls is needed because the getter calls no
externals. The proof supplies a run and covers every run of each call. -/
theorem Checked.returns {g : GroundValue}
    (ok : Checked i l name)
    (initial : initialMemory i.program.input = some m)
    (address : (ofProgram i.program.input).findSymbol (LP64ClightContext.sourceIdentifier name) =
        some block)
    (read : m.load .int64 block 0 = some word)
    (rep : GroundRepresents m (ofProgram i.program.input) word g) : Returns i m word g := by
  have valid := initialMemory_findSymbol_validBlock i.programCertificate.definitionNamesNodup
    initial address
  have wordOk : Partial.Word word := by cases rep <;> trivial
  intro rt
  have det : ExternalsFunctional (clightModel i.program rt)
      (CalledExternals i.program [i.identifier]) := by
    intro ext args m tr v exit tr' v' exit' called
    exact False.elim (List.not_mem_nil (mem_of_calledExternalsCheck
      (calledExternalsCheck_of_key ok.targets) called))
  apply totalWith ok.member ok.closed det
  intro call input
  obtain ⟨len, prior⟩ := input
  obtain ⟨final, tr, keep, run⟩ := ok.executes rt len address (prior.validBlock valid)
    ((prior.load valid .int64 0).symm.trans read) wordOk
  have both := prior.trans keep
  exact ⟨_, _, tr, ⟨rfl, both, preserves both rep⟩, run⟩

/-- A read of the reconstructed file's initial value followed by a total
correctness theorem in every runtime. `graph` fixes the result, independently
of the particular call. -/
def Loaded (i : Closing.Input) (name : String) (graph : GroundValue) : Prop :=
  ∃ initial block word, initialMemory i.program.input = some initial ∧
    (ofProgram i.program.input).findSymbol (LP64ClightContext.sourceIdentifier name) = some block ∧
    initial.load .int64 block 0 = some word ∧
    GroundRepresents initial (ofProgram i.program.input) word graph ∧
    Returns i initial word graph

/-- Only the selected global definitions need be reduced. The checked file
and the execution theorem use the same program and symbol. -/
theorem Checked.loaded (ok : Checked i l name) (indices : List Nat) (fuel : Nat)
    (graph : GroundValue)
    (read : pointerGroundValue?
      (indices.filterMap (i.programCertificate.surfaceUnit.items[·]?)) fuel name = some graph) :
    Loaded i name graph := by
  obtain ⟨memory, initial⟩ := i.initialMemory_exists
  obtain ⟨block, word, symbol, field, placed⟩ :=
    i.programCertificate.pointerGroundValue?_represents initial
      (fun _ inside => mem_of_mem_filterMap_getElem? inside) read
  exact ⟨memory, block, word, initial, symbol, field, placed,
    ok.returns initial symbol field placed⟩

/-- A source value decoded from the data in the emitted global, including
the outcome of executing each eligible call of the getter. -/
def Computes {A : Type} (i : Closing.Input) (name : String) (g : GroundValue)
    (d : Cached.Decoder A) (x : A) : Prop :=
  Loaded i name g ∧ ∀ y, d.run (Cached.groundView g) = some y ↔ y = x

/-- The source proof is an equation for the complete decoded graph. -/
theorem data {g : GroundValue} {A : Type} (loaded : Loaded i name g) (d : Cached.Decoder A)
    (x : A) (agree : d.run (Cached.groundView g) = some x) : Computes i name g d x := by
  refine ⟨loaded, ?_⟩
  intro y
  rw [agree, Option.some.injEq, eq_comm]

/-! ## Reading a function from static data -/

universe u v

/-- The returned word points to the resolved function. Its only fixed
operands are erased, and its source-level value determines the entire
result, including a one-field wrapper. Calling the function is separate. -/
def FunctionResult {A : Sort u} {B : Sort v} (i : Closing.Input) (name : String)
    (entry : Lean.Name) (symbol : String) (arity erased : Nat)
    (target : B) (view : A → B) (result : A) : Prop :=
  Loaded i name (.closure symbol arity (List.replicate erased (.boxed 0))) ∧
  (i.resolved.functions.lookup entry).map (fun fn => (fn.cName, fn.signature.params.size)) =
    some (symbol, arity) ∧ erased < arity ∧
  Function.Injective view ∧ ∀ y, target = view y ↔ y = result

/-- Identify the function by both its C symbol and arity. The source
equation must hold for every argument of the getter. -/
theorem function {A : Sort u} {B : Sort v}
    (entry : Lean.Name) (symbol : String) (arity erased : Nat)
    (loaded : Loaded i name (.closure symbol arity (List.replicate erased (.boxed 0))))
    (target : B) (view : A → B) (inj : Function.Injective view) (result : A)
    (resolved : (i.resolved.functions.lookup entry).map
      (fun fn => (fn.cName, fn.signature.params.size)) = some (symbol, arity))
    (partialArgs : erased < arity)
    (source : target = view result) :
    FunctionResult i name entry symbol arity erased target view result := by
  refine ⟨loaded, resolved, partialArgs, inj, ?_⟩
  intro y
  rw [source, inj.eq_iff, eq_comm]

end CertiLean.EmitC.GroundLoad
