/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.GroundLoad
public import CertiLean.Simulation.Concrete.Cases.If

/-! # Reading a static value selected by a byte

A two-way test lowers to a comparison, larger tables to a switch.
For each source constructor check the actual selected Clight arm,
including the global identifier, its cast and the returned local.
The global is read from the same file's initial memory. Existing
blocks, including the result graph, survive the call.
-/

@[expose] public section
namespace CertiLean.EmitC.GroundSwitch
open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)
open CertiLean.Runtime.Header.Inline EndToEnd Source.Claim
open GeneratedMain RuntimeRefinement DirectCall Callback ClosureRuntimeLayer
open CompCert.V318.Concrete.Global ToClight
local notation "ctx" => LP64ClightContext.context
local notation "byte" => ScalarClight.uint8Type

/-- The two ways of selecting a branch in the emitted Clight. -/
inductive Test where
  | binary (pivot : Nat) (yes no : Clight.Statement)
  | switch (rows : Clight.LabeledStatements)

def Test.statement (arg : Clight.Ident) : Test → Clight.Statement
  | .binary pivot yes no => .ifThenElse
    (.binary .equal (.variable arg byte) (emittedNatLiteralClightExpr ctx pivot)
      (intType .signed)) yes no
  | .switch rows => .switch (.variable arg byte) rows

def Test.pivot : Test → Nat
  | .binary n _ _ => n
  | .switch _ => 0

/-- Use Clight's own switch selection, including the default case. -/
def Test.selected (b : UInt8) : Test → Option Clight.Statement
  | .binary pivot yes no => some (if pivot = b.toNat then yes else no)
  | .switch rows => match selectSwitch (.ofNat b.toNat) rows with
    | .cons _ body _ => some body
    | .nil => none

structure Layout where
  start : Clight.Ident
  arg : Clight.Ident
  test : Test
  dst : Clight.Ident

/-- Read only the identifiers and branch structure needed to propose a
layout. The kernel checks the complete body against that layout. -/
def inspect (fn : Clight.Function) (b : UInt8) : Option Layout := do
  let .label start (.sequence _ branch) := fn.body | none
  let (arg, test) ← match branch with
    | .switch (.variable x _) rows => some (x, Test.switch rows)
    | .ifThenElse (.binary .equal (.variable x _) (.constInt pivot _) _) yes no =>
      some (x, Test.binary pivot.toNat yes no)
    | _ => none
  let .sequence (.sequence _ (.assign (.variable dst _) _)) _ ← test.selected b | none
  return ⟨start, arg, test, dst⟩

def Layout.body (l : Layout) : Clight.Statement :=
  .label l.start (.sequence .skip (l.test.statement l.arg))

def arm (dst : Clight.Ident) (name : String) : Clight.Statement :=
  .sequence
    (.sequence .skip <| .assign (.variable dst object)
      (.cast (.variable (LP64ClightContext.sourceIdentifier name) object) object))
    (.sequence .skip <| .return (some (.variable dst object)))

/-- Entry, control flow, selected read and global access for the very
function named by the checked input. -/
structure Checked (i : Closing.Input) (l : Layout) (b : UInt8) (name : String) : Prop where
  body : i.function.body = l.body
  parameters : i.function.parameters = [(l.arg, byte)]
  returns : i.function.returnType = object
  unique : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  dst : i.function.variables.find? (·.1 == l.dst) = some (l.dst, object)
  free : LP64ClightContext.sourceIdentifier name ∉
    (i.function.parameters ++ i.function.variables).map Prod.fst
  selected : l.test.selected b = some (arm l.dst name)
  pivot : (Surface.integerLiteralType (ctx).target.integers l.test.pivot .none).isSome = true
  canonical : Word32.cast .i8 .unsigned b.toUInt32 = b.toUInt32
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program [i.identifier] = true
  targets : calledExternalsCheckKey i.program [i.identifier] [] = true

variable {i : Closing.Input} {l : Layout} {b : UInt8} {name : String} {word : Value}
  {m : Memory.State} {block : Block} {rt : Interface}

/-- Execution of a selected arm discards any remaining switch labels.
The return uses the exact local assigned by the global read. -/
private theorem Checked.readArm (ok : Checked i l b name)
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)} {start : Memory.State}
    (entry : Laws.Clight1FunctionEntry i.program rt i.function [.int b.toUInt32]
      m locals temps start)
    (address : (ofProgram i.program.input).findSymbol (LP64ClightContext.sourceIdentifier name) =
        some block)
    (valid : m.validBlock block) (read : m.load .int64 block 0 = some word)
    (objectWord : Partial.Word word) (k : Continuation (clightModel i.program rt)) :
    ∃ final tr, m.PreservesExistingBlocks final ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (arm l.dst name) k locals temps start) tr
        (.returning word k.callContinuation final) := by
  let p := i.program
  have cast := Partial.Word.cast (i := i) objectWord rt
  have frame := Memory.ActiveLocals.ofEntry entry
  have expr : EvalExpr (clightModel p rt) locals temps start
      (.variable (LP64ClightContext.sourceIdentifier name) object) word :=
    .lvalue (.global (entry.localAbsent ok.free) address)
      ((frame.preserved.load valid .int64 0).symm.trans read)
  have member := List.mem_of_find?_eq_some ok.dst
  obtain ⟨_, localVar⟩ := entry.localLookup (List.mem_append_right i.function.parameters member)
  obtain ⟨stored, assign, last⟩ := frame.store entry localVar (.pointer _ _) word
  have load := (Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) cast assign
  obtain ⟨final, free, kept⟩ := last.free entry
  exact ⟨_, _, kept, .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.assign (.local localVar) (.cast expr (cast _)) (cast _) assign) <|
    .cons .skipSequence <| .cons .sequence <| .cons .skipSequence <|
    .single (.returnSome (.lvalue (.local localVar) load) (ok.returns ▸ cast _) free)⟩

/-- Pass the actual byte through the function entry and evaluate the
comparison or switch before executing the selected read. -/
theorem Checked.executes (ok : Checked i l b name) (rt : Interface)
    (address : (ofProgram i.program.input).findSymbol (LP64ClightContext.sourceIdentifier name) =
        some block)
    (valid : m.validBlock block) (read : m.load .int64 block 0 = some word)
    (objectWord : Partial.Word word) :
    ∃ final tr, m.PreservesExistingBlocks final ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.calling (.internal i.function) [.int b.toUInt32] .stop m) tr (.returning word .stop final) := by
  let p := i.program
  obtain ⟨locals, temps, start, entry⟩ := Laws.functionEntry_nonempty p rt i.function
    [.int b.toUInt32] m ok.unique (by
      intro param mem
      rw [ok.parameters, List.mem_singleton] at mem
      subst param
      exact .int _ _ _) (by rw [ok.parameters]; rfl)
  have source : ParameterValueMember (model := clightModel p rt) l.arg byte (.int b.toUInt32)
      i.function.parameters [.int b.toUInt32] := by
    rw [ok.parameters]
    exact .head _ _
  have cast : CastedValue (clightModel p rt) byte (.int b.toUInt32) :=
    fun _ => congrArg (fun w => some (Value.int w)) ok.canonical
  obtain ⟨_, lookup, load⟩ := entry.parameterDereference (Laws.assignmentSeparation p rt)
    (Memory.functionEntry_localBlocksInjective p rt entry) source
    ((Laws.byValueAssignment p rt).byValueReadback (.int _ _ _) cast)
  have value : EvalExpr (clightModel p rt) locals temps start (.variable l.arg byte)
      (.int b.toUInt32) := .lvalue (.local lookup) load
  let e := (clightModel p rt).emptyTrace
  suffices ∃ final tr, m.PreservesExistingBlocks final ∧
      Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing i.function (l.test.statement l.arg) .stop locals temps start) tr
        (.returning word .stop final) by
    obtain ⟨_, tr, kept, steps⟩ := this
    refine ⟨_, e :: e :: e :: e :: tr, kept, .cons (.internalFunction entry) ?_⟩
    rw [ok.body]
    exact .cons .label (.cons .sequence (.cons .skipSequence steps))
  have selected := ok.selected
  have supported : EmittedNatLiteralSupported ctx l.test.pivot := Option.isSome_iff_exists.mp ok.pivot
  cases h : l.test with
  | binary pivot yes no =>
    rw [h] at selected supported
    obtain ⟨cond, cmp, decision⟩ := uint8Condition b rfl value supported
    obtain ⟨_, tr, kept, steps⟩ := ok.readArm entry address valid read objectWord .stop
    refine ⟨_, e :: tr, kept, .cons (.ifThenElse cmp decision) ?_⟩
    by_cases same : pivot = b.toNat <;>
      simp [Test.selected, same, Test.pivot] at selected ⊢ <;> rw [selected] <;> exact steps
  | switch rows =>
    rw [h] at selected
    simp only [Test.selected] at selected
    split at selected <;> try contradiction
    rename_i label body tail eq
    have chosen := Option.some.inj selected
    obtain ⟨_, tr, kept, steps⟩ := ok.readArm entry address valid read objectWord
      (.sequence (sequenceOfLabeledStatements tail) (.switch .stop))
    refine ⟨_, e :: e :: tr, kept, .cons (.switch value ((Laws.CaseOperators.laws p rt).switch_uint8 b)) ?_⟩
    rw [eq, chosen]
    exact .cons .sequence steps

/-- Every call uses the selected source tag and extends the initial
memory without changing any of its existing blocks. -/
def inputs (i : Closing.Input) (rt : Interface) (initial : Memory.State) (b : UInt8) :
    Inputs Unit (ClightCall i.program rt) where
  Rep _ call := call.arguments = [.int b.toUInt32] ∧ initial.PreservesExistingBlocks call.memory
  covers _ := ⟨⟨[.int b.toUInt32], initial, .stop⟩, rfl, .refl _⟩

/-- The word returned by C must represent precisely the selected graph.
Decoding the entire graph determines the Lean result. -/
def output {A : Type} (i : Closing.Input) (initial : Memory.State)
    (original : Value) (graph : GroundValue) (decode : Cached.Decoder A) : MemRep A where
  holds final y word := word = original ∧ initial.PreservesExistingBlocks final ∧
    GroundRepresents final (ofProgram i.program.input) word graph ∧
    decode.run (Cached.groundView graph) = some y
  functional _ _ _ _ h h' := Option.some.inj (h.2.2.2.symm.trans h'.2.2.2)

/-- A word loaded from a named global in the actual initial memory.
At every runtime interface, each eligible call terminates and returns
that same word, still representing the decoded source value. -/
def Computes {A : Type} (i : Closing.Input) (b : UInt8) (name : String)
    (graph : GroundValue) (decode : Cached.Decoder A) (value : A) : Prop :=
  ∃ initial block word, initialMemory i.program.input = some initial ∧
    (ofProgram i.program.input).findSymbol (LP64ClightContext.sourceIdentifier name) = some block ∧
    initial.load .int64 block 0 = some word ∧
    GroundRepresents initial (ofProgram i.program.input) word graph ∧
    ∀ rt, TotalCorrect (clightMemorySystem i.program rt i.function)
      ((inputs i rt initial b).atCalls fun _ _ h => h)
      ((output i initial word graph decode).outputs i.program rt) (fun _ => value)

/-- Both the execution and the graph lookup use the same global symbol
of the same program. -/
theorem Checked.computes (ok : Checked i l b name)
    (indices : List Nat) (fuel : Nat) (graph : GroundValue)
    (read : pointerGroundValue?
      (indices.filterMap (i.programCertificate.surfaceUnit.items[·]?)) fuel name = some graph)
    {A : Type} (decode : Cached.Decoder A) (value : A)
    (agree : decode.run (Cached.groundView graph) = some value) :
    Computes i b name graph decode value := by
  obtain ⟨memory, initial⟩ := i.initialMemory_exists
  obtain ⟨block, word, symbol, field, placed⟩ :=
    i.programCertificate.pointerGroundValue?_represents initial
      (fun _ inside => mem_of_mem_filterMap_getElem? inside) read
  have valid := initialMemory_findSymbol_validBlock i.programCertificate.definitionNamesNodup
    initial symbol
  have wordOk : Partial.Word word := by cases placed <;> trivial
  refine ⟨_, _, _, initial, symbol, field, placed, fun rt => ?_⟩
  have det : ExternalsFunctional (clightModel i.program rt)
      (CalledExternals i.program [i.identifier]) := by
    intro ext args m tr v exit tr' v' exit' called
    exact False.elim (List.not_mem_nil (mem_of_calledExternalsCheck
      (calledExternalsCheck_of_key ok.targets) called))
  apply totalWith ok.member ok.closed det
  intro call input
  obtain ⟨arg, prior⟩ := input
  obtain ⟨final, tr, keep, run⟩ := ok.executes rt symbol (prior.validBlock valid)
    ((prior.load valid .int64 0).symm.trans field) wordOk
  have both := prior.trans keep
  exact ⟨_, _, tr, ⟨rfl, both, GroundLoad.preserves both placed, agree⟩, arg.symm ▸ run⟩

end CertiLean.EmitC.GroundSwitch
