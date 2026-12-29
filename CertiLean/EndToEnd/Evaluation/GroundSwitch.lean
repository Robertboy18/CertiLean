/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.GroundLoad
public import CertiLean.Simulation.Concrete.Cases.If

/-! # Reading a static value selected by byte arguments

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

/-- Actual formal identifiers paired with the bytes of the source
arguments in declaration order. -/
abbrev Bindings := List (Clight.Ident × UInt8)

def parameters (env : Bindings) : List (Clight.Ident × Clight.CType) :=
  env.map fun arg => (arg.1, byte)

def arguments (bytes : List UInt8) : List Value :=
  bytes.map fun b => .int b.toUInt32

/-- A path through a decision tree. Every step records its discriminant,
the tested byte and the statements of the lowered test. -/
inductive Path where
  | load
  | jump (target : Clight.Ident)
  | branch (arg : Clight.Ident) (b : UInt8) (test : Test) (tail : Path)

structure Layout where
  start : Clight.Ident
  env : Bindings
  ending : Option (Clight.Ident × Clight.Statement)
  path : Path
  dst : Clight.Ident

/-- Read only enough of the tree to propose a proof. Exhausting the
bound or reading an unknown variable rejects this candidate. -/
def walk (env : Bindings) (ending : Option (Clight.Ident × Clight.Statement)) :
    Nat → Clight.Statement → Option (Path × Clight.Ident)
  | 0, _ => none
  | _ + 1, .sequence (.sequence _ (.assign (.variable dst _) _)) _ => some (.load, dst)
  | _ + 1, .goto label => do
    let (target, .sequence (.sequence _ (.assign (.variable dst _) _)) _) ← ending | none
    guard (target = label)
    return (.jump label, dst)
  | fuel + 1, .sequence .skip branch => do
    let (arg, test) ← match branch with
      | .switch (.variable x _) rows => some (x, Test.switch rows)
      | .ifThenElse (.binary .equal (.variable x _) (.constInt pivot _) _) yes no =>
        some (x, Test.binary pivot.toNat yes no)
      | _ => none
    let b ← env.lookup arg
    let (tail, dst) ← walk env ending fuel (← test.selected b)
    return (.branch arg b test tail, dst)
  | _, _ => none

def inspect (fn : Clight.Function) (bytes : List UInt8) (fuel : Nat) : Option Layout := do
  let .label start body := fn.body | none
  let env := (fn.parameters.map Prod.fst).zip bytes
  let (head, ending) := match body with
    | .sequence first (.label label tail) => (first, some (label, tail))
    | _ => (body, none)
  let (path, dst) ← walk env ending fuel head
  return ⟨start, env, ending, path, dst⟩

def arm (dst : Clight.Ident) (name : String) : Clight.Statement :=
  .sequence
    (.sequence .skip <| .assign (.variable dst object)
      (.cast (.variable (LP64ClightContext.sourceIdentifier name) object) object))
    (.sequence .skip <| .return (some (.variable dst object)))

def Path.body (dst : Clight.Ident) (name : String) : Path → Clight.Statement
  | .load => arm dst name
  | .jump label => .goto label
  | .branch x _ test _ => .sequence .skip (test.statement x)

def Layout.body (l : Layout) (name : String) : Clight.Statement :=
  let head := l.path.body l.dst name
  .label l.start (match l.ending with
    | none => head
    | some (label, tail) => .sequence head (.label label tail))

/-- Match each tested byte to a formal parameter. A jump must target
the very same read-and-return arm under Clight's search through the
whole function, including any labels that could shadow the target. -/
def Path.Agrees (model : Model) (body : Clight.Statement) (env : Bindings)
    (dst : Clight.Ident) (name : String) : Path → Prop
  | .load => True
  | .jump label => findLabel label body (model := model) .stop = some (arm dst name, .stop)
  | .branch x b test tail =>
    env.find? (·.1 == x) = some (x, b) ∧
    Word32.cast .i8 .unsigned b.toUInt32 = b.toUInt32 ∧
    (Surface.integerLiteralType (ctx).target.integers test.pivot .none).isSome = true ∧
    test.selected b = some (tail.body dst name) ∧ tail.Agrees model body env dst name

/-- Entry, control flow, selected read and global access for the very
function named by the checked input. -/
structure Checked (i : Closing.Input) (l : Layout) (bytes : List UInt8) (name : String) : Prop where
  body : i.function.body = l.body name
  params : i.function.parameters = parameters l.env
  actual : bytes = l.env.map Prod.snd
  returns : i.function.returnType = object
  unique : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  dst : i.function.variables.find? (·.1 == l.dst) = some (l.dst, object)
  free : LP64ClightContext.sourceIdentifier name ∉
    (i.function.parameters ++ i.function.variables).map Prod.fst
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program [i.identifier] = true
  targets : calledExternalsCheckKey i.program [i.identifier] [] = true

variable {i : Closing.Input} {l : Layout} {bytes : List UInt8} {name : String} {word : Value}
  {m : Memory.State} {block : Block} {rt : Interface}

private theorem bound {p : CheckedProgram} {env : Bindings} {x b}
    (mem : (x, b) ∈ env) :
    ParameterValueMember (model := clightModel p rt) x byte (.int b.toUInt32)
      (parameters env) (arguments (env.map Prod.snd)) := by
  induction env with
  | nil => cases mem
  | cons a env ih =>
    rcases List.mem_cons.mp mem with h | h
    · subst a
      exact .head _ _
    · exact .tail _ _ _ (ih h)

/-- Execution of a selected arm discards any remaining switch labels.
The return uses the exact local assigned by the global read. -/
theorem readArm {dst : Clight.Ident}
    (returns : i.function.returnType = object)
    (declared : i.function.variables.find? (·.1 == dst) = some (dst, object))
    (freeSlot : LP64ClightContext.sourceIdentifier name ∉
      (i.function.parameters ++ i.function.variables).map Prod.fst)
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)} {start current : Memory.State}
    {args : List Value}
    (entry : Laws.Clight1FunctionEntry i.program rt i.function args m locals temps start)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (now : TempEnvironment (clightModel i.program rt))
    (address : (ofProgram i.program.input).findSymbol (LP64ClightContext.sourceIdentifier name) =
        some block)
    (valid : m.validBlock block) (read : m.load .int64 block 0 = some word)
    (objectWord : Partial.Word word) (k : Continuation (clightModel i.program rt)) :
    ∃ final tr, m.PreservesExistingBlocks final ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (arm dst name) k locals now current) tr
        (.returning word k.callContinuation final) := by
  let p := i.program
  have cast := Partial.Word.cast (i := i) objectWord rt
  have expr : EvalExpr (clightModel p rt) locals now current
      (.variable (LP64ClightContext.sourceIdentifier name) object) word :=
    .lvalue (.global (entry.localAbsent freeSlot) address)
      ((frame.preserved.load valid .int64 0).symm.trans read)
  have member := List.mem_of_find?_eq_some declared
  obtain ⟨_, localVar⟩ := entry.localLookup (List.mem_append_right i.function.parameters member)
  obtain ⟨stored, assign, last⟩ := frame.store entry localVar (.pointer _ _) word
  have load := (Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) cast assign
  obtain ⟨final, free, kept⟩ := last.free entry
  exact ⟨_, _, kept, .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.assign (.local localVar) (.cast expr (cast _)) (cast _) assign) <|
    .cons .skipSequence <| .cons .sequence <| .cons .skipSequence <|
    .single (.returnSome (.lvalue (.local localVar) load) (returns ▸ cast _) free)⟩

/-- Follow exactly the selected path. Returning from a switch discards
both unselected labels and all enclosing switch continuations. -/
private theorem Checked.follow (ok : Checked i l bytes name)
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)} {start : Memory.State}
    (entry : Laws.Clight1FunctionEntry i.program rt i.function (arguments bytes)
      m locals temps start)
    (address : (ofProgram i.program.input).findSymbol (LP64ClightContext.sourceIdentifier name) =
        some block)
    (valid : m.validBlock block) (read : m.load .int64 block 0 = some word)
    (objectWord : Partial.Word word) (k : Continuation (clightModel i.program rt))
    (stop : k.callContinuation = .stop) {path : Path}
    (steps : path.Agrees (clightModel i.program rt) i.function.body l.env l.dst name) :
    ∃ final tr, m.PreservesExistingBlocks final ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (path.body l.dst name) k locals temps start) tr
        (.returning word k.callContinuation final) := by
  have load := readArm ok.returns ok.dst ok.free entry (Memory.ActiveLocals.ofEntry entry)
    temps address valid read objectWord
  induction path generalizing k with
  | load => exact load k
  | jump label =>
    obtain ⟨_, tr, keep, run⟩ := load .stop
    rw [stop]
    refine ⟨_, _ :: tr, keep, .cons (.goto ?_) run⟩
    rw [stop]
    exact steps
  | branch x b test tail ih =>
    obtain ⟨lookup, canonical, pivot, selected, next⟩ := steps
    let p := i.program
    have source : ParameterValueMember (model := clightModel p rt) x byte (.int b.toUInt32)
        i.function.parameters (arguments bytes) := by
      rw [ok.params, ok.actual]
      exact bound (List.mem_of_find?_eq_some lookup)
    have cast : CastedValue (clightModel p rt) byte (.int b.toUInt32) :=
      fun _ => congrArg (fun w => some (Value.int w)) canonical
    obtain ⟨_, localRead, load⟩ := entry.parameterDereference (Laws.assignmentSeparation p rt)
      (Memory.functionEntry_localBlocksInjective p rt entry) source
      ((Laws.byValueAssignment p rt).byValueReadback (.int _ _ _) cast)
    have value : EvalExpr (clightModel p rt) locals temps start (.variable x byte)
        (.int b.toUInt32) := .lvalue (.local localRead) load
    let e := (clightModel p rt).emptyTrace
    have supported : EmittedNatLiteralSupported ctx test.pivot := Option.isSome_iff_exists.mp pivot
    cases test with
    | binary n yes no =>
      obtain ⟨cond, cmp, decision⟩ := uint8Condition b rfl value supported
      obtain ⟨_, tr, kept, run⟩ := ih k stop next
      refine ⟨_, e :: e :: e :: tr, kept,
        .cons .sequence <| .cons .skipSequence <| .cons (.ifThenElse cmp decision) ?_⟩
      by_cases same : n = b.toNat <;>
        simp [Test.selected, same, Test.pivot] at selected ⊢ <;> rw [selected] <;> exact run
    | switch rows =>
      simp only [Test.selected] at selected
      split at selected <;> try contradiction
      rename_i label body rest eq
      have chosen := Option.some.inj selected
      obtain ⟨_, tr, kept, run⟩ := ih
        (.sequence (sequenceOfLabeledStatements rest) (.switch k)) stop next
      refine ⟨_, e :: e :: e :: e :: tr, kept, .cons .sequence <| .cons .skipSequence <|
        .cons (.switch value ((Laws.CaseOperators.laws p rt).switch_uint8 b)) ?_⟩
      rw [eq, chosen]
      exact .cons .sequence run

/-- The entire parameter list, including any byte not needed on this
path, is passed through Clight function entry. -/
theorem Checked.executes (ok : Checked i l bytes name) (rt : Interface)
    (path : l.path.Agrees (clightModel i.program rt) i.function.body l.env l.dst name)
    (address : (ofProgram i.program.input).findSymbol (LP64ClightContext.sourceIdentifier name) =
        some block)
    (valid : m.validBlock block) (read : m.load .int64 block 0 = some word)
    (objectWord : Partial.Word word) :
    ∃ final tr, m.PreservesExistingBlocks final ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.calling (.internal i.function) (arguments bytes) .stop m) tr
        (.returning word .stop final) := by
  let p := i.program
  obtain ⟨locals, temps, start, entry⟩ := Laws.functionEntry_nonempty p rt i.function
    (arguments bytes) m ok.unique (by
      intro param mem
      rw [ok.params] at mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      exact .int _ _ _) (by simp only [ok.params, ok.actual, parameters, arguments, List.length_map])
  let e := (clightModel p rt).emptyTrace
  have body := ok.body
  unfold Layout.body at body
  cases h : l.ending with
  | none =>
    obtain ⟨_, tr, keep, run⟩ := ok.follow entry address valid read objectWord .stop rfl path
    refine ⟨_, e :: e :: tr, keep, .cons (.internalFunction entry) ?_⟩
    rw [body, h]
    exact .cons .label run
  | some pair =>
    obtain ⟨label, tail⟩ := pair
    obtain ⟨_, tr, keep, run⟩ := ok.follow entry address valid read objectWord
      (.sequence (.label label tail) .stop) rfl path
    refine ⟨_, e :: e :: e :: tr, keep, .cons (.internalFunction entry) ?_⟩
    rw [body, h]
    exact .cons .label (.cons .sequence run)

/-- Every call uses the selected source tags and extends the initial
memory without changing any of its existing blocks. -/
def inputs (i : Closing.Input) (rt : Interface) (initial : Memory.State) (bytes : List UInt8) :
    Inputs Unit (ClightCall i.program rt) where
  Rep _ call := call.arguments = arguments bytes ∧ initial.PreservesExistingBlocks call.memory
  covers _ := ⟨⟨arguments bytes, initial, .stop⟩, rfl, .refl _⟩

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
def Computes {A : Type} (i : Closing.Input) (bytes : List UInt8) (name : String)
    (graph : GroundValue) (decode : Cached.Decoder A) (value : A) : Prop :=
  ∃ initial block word, initialMemory i.program.input = some initial ∧
    (ofProgram i.program.input).findSymbol (LP64ClightContext.sourceIdentifier name) = some block ∧
    initial.load .int64 block 0 = some word ∧
    GroundRepresents initial (ofProgram i.program.input) word graph ∧
    ∀ rt, TotalCorrect (clightMemorySystem i.program rt i.function)
      ((inputs i rt initial bytes).atCalls fun _ _ h => h)
      ((output i initial word graph decode).outputs i.program rt) (fun _ => value)

/-- Both the execution and the graph lookup use the same global symbol
of the same program. -/
theorem Checked.computes (ok : Checked i l bytes name)
    (path : ∀ model, l.path.Agrees model i.function.body l.env l.dst name)
    (indices : List Nat) (fuel : Nat) (graph : GroundValue)
    (read : pointerGroundValue?
      (indices.filterMap (i.programCertificate.surfaceUnit.items[·]?)) fuel name = some graph)
    {A : Type} (decode : Cached.Decoder A) (value : A)
    (agree : decode.run (Cached.groundView graph) = some value) :
    Computes i bytes name graph decode value := by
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
  obtain ⟨final, tr, keep, run⟩ := ok.executes rt (path _) symbol (prior.validBlock valid)
    ((prior.load valid .int64 0).symm.trans field) wordOk
  have both := prior.trans keep
  exact ⟨_, _, tr, ⟨rfl, both, GroundLoad.preserves both placed, agree⟩, arg.symm ▸ run⟩

end CertiLean.EmitC.GroundSwitch
