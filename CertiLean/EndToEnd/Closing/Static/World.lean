/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.ListPositions
public import CertiLean.EndToEnd.Closing.Closure.HeapPlaced
public import CertiLean.EndToEnd.Closing.Static.Held
public import CertiLean.Program.Ground.Source

/-!
# The initial memory of a program holds every static object

A claim of a function that reads a closed term needs a source heap that holds the object of the
term, related to the memory in which the program starts. This module makes that world for all the
statics of a program at once, of every kind that Lean 4.37 emits: strings, constructors (names and
boxed words among them), arrays, closures and byte arrays, each with the statics that it names.

* `StaticPlan`: the statics that a world holds: the positions of their definitions among the items
  of the translation unit, in the order of their source addresses, with their decoded shapes, the
  numbers of `size_t` fields and scalar bytes of the constructors, and the Lean names of the C
  functions. `StaticPlan.object` is the object at a source address and `StaticPlan.state` the
  source state.
* `StaticPlan.Sound`: every position is that of a `const` static whose fields are boxed scalars and
  statics of the plan; `StaticPlan.check` decides it (`StaticPlan.sound_of_check`).
* `StaticWorld`: a world of the statics of a plan at a memory: distinct blocks for the source
  addresses, each block holding its object (`StaticHeld`), with the count 0 and no writable byte.
* `Certificate.staticWorld`: **the initial memory of a certified program has one**, for every sound
  plan, at every code map that gives the functions of the closures their code pointers
  (`StaticPlan.CodesAt`). The world does not depend on the code map.
* `StaticWorld.relation`, `StaticWorld.countsReady`, `StaticWorld.closureHeap`: the relation of the
  source state, its counts and its closures, the caller conditions of the claims.
* `StaticWorld.sourceGround`: a static with the ground value `value` (`shapeValue?`) is the source
  object of `value` (`SourceGround`); `StaticWorld.placed`: the pointer globals of the closed terms
  hold the addresses of their statics (`GroundStatics.Placed`).

All results hold for every program. The tie of the counted route at such a world is in
`CertiLean.EndToEnd.Closing.Static.Tie`.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

open CertiLean.CompCert.V318

/-- The `m_cs_sz` of a constructor static is the size of its words, `8 + 8 * words`, as Lean 4.37
emits it; no condition on another definition. -/
def isSized (definition : Surface.GlobalDefinition) : Bool :=
  match definition.initializer with
  | none => true
  | some initializer =>
      match GroundObject.ofInitializer? objectSizeOf "lean_ctor_object" initializer with
      | some (.constructor header objects) => header.compactSize == 8 + 8 * objects.length
      | _ => true

/-- `isSized` gives the size of every constructor that the parser reads. -/
theorem compactSize_of_isSized {definition : Surface.GlobalDefinition}
    (sized : isSized definition = true) (initializer : Surface.Initializer)
    (header : ObjectHeader) (objects : List GroundWord)
    (initializer_eq : definition.initializer = some initializer)
    (object_eq :
      GroundObject.ofInitializer? (surfaceSizeOf LP64ClightContext.sourceIdentifier)
        "lean_ctor_object" initializer = some (.constructor header objects)) :
    header.compactSize = 8 + 8 * objects.length := by
  rw [surfaceSizeOf_sourceIdentifier] at object_eq
  simp only [isSized, initializer_eq, object_eq, beq_iff_eq] at sized
  exact sized

/-- `pointerPosition?` is the position of the target of the pointer global. -/
theorem pointerPosition?_of_target {items : List Surface.ExternalItem} {name : String}
    {position : Nat} (found : pointerPosition? items name = some position) :
    ∃ target, pointerTarget? items name = some target ∧
      staticPosition? items target = some position := by
  unfold pointerPosition? at found
  rw [staticDefinitionOf?_eq] at found
  unfold pointerTarget?
  split at found
  · cases found
  · rename_i definition definition_eq
    simp only [definition_eq]
    split at found
    · rename_i pointee value type_eq initializer_eq
      simp only [type_eq, initializer_eq]
      split at found
      · rename_i target word
        rw [staticPositionOf?_eq] at found
        simp only [word]
        exact ⟨target, rfl, found⟩
      · cases found
    · cases found

end CertiLean.EmitC.ToClight

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.ToClight
open CertiLean.ListPositions (allAt allAt_sound)

/-- **The statics that a world holds**: the positions `positions` of their definitions among the
items of the translation unit, in the order of their source addresses, the decoded items `table`
(`shapeTable`), for each constructor its numbers of `size_t` fields and of scalar bytes, and the
Lean name of each C function. -/
structure StaticPlan where
  /-- The positions of the statics, in the order of their source addresses. -/
  positions : List Nat
  /-- The decoded items of the translation unit. -/
  table : List (Option StaticShape)
  /-- The numbers of `size_t` fields and of scalar bytes of the constructor at a position. -/
  split : Nat → Nat × Nat := fun _ => (0, 0)
  /-- The Lean name of a C function. -/
  function : String → Name := fun _ => .anonymous

namespace StaticPlan

variable (plan : StaticPlan)

/-- The decoded static at a position. -/
def shape? (position : Nat) : Option StaticShape := plan.table[position]?.join

/-- The source address of the static at a position: its index among the positions. -/
def address (position : Nat) : SourceAddress := plan.positions.idxOf position

/-- The source object at a source address: the one of the static there. -/
def object (source : SourceAddress) : CertiLean.Runtime.HeapObject :=
  match plan.positions[source]?.bind fun position =>
      (plan.shape? position).map (·.object plan.address plan.function (plan.split position)) with
  | some object => object
  | none => .groundString ""

/-- The source state of the statics: no locals, and the object of each static at its address. -/
def state : CertiLean.Runtime.State :=
  GroundStatics.initialSourceOf plan.positions.length plan.object

/-- `definition`, decoded as `shape`, is the static at the position `position` of `items` that the
plan holds: a `const` global, the first one of its name, with the size of its words, and sound for
the statics of the plan. -/
structure StaticAt (items : List Surface.ExternalItem) (position : Nat)
    (definition : Surface.GlobalDefinition) (shape : StaticShape) : Prop where
  definition_eq : globalDefinitionAt? items position = some definition
  shape_eq : plan.shape? position = some shape
  const_eq : definition.const = true
  first : staticPosition? items definition.name = some position
  sized : isSized definition = true
  sound : shape.Sound plan.positions (plan.split position)

/-- The plan holds statics of `items`, each once. -/
structure Sound (items : List Surface.ExternalItem) : Prop where
  table_eq : plan.table = shapeTable items
  nodup : plan.positions.Nodup
  statics : ∀ position ∈ plan.positions, ∃ definition shape,
    plan.StaticAt items position definition shape

attribute [local instance high] KeyTrie.decideMember in
/-- The check of a plan with the decoded items of `items`: the positions increase, and at each there
is a static as `StaticAt` asks. It takes one pass over the items (`allAt`), and looks the fields of
the statics up in one index of the positions (`KeyTrie.decideMember`). -/
def check (items : List Surface.ExternalItem) : Bool :=
  allAt (fun position item =>
    match item with
    | .globalDefinition definition =>
        match StaticShape.of? items definition with
        | some shape =>
            definition.const && isSized definition &&
              staticPositionOf? items definition.name == some position &&
              decide (shape.Sound plan.positions (plan.split position))
        | none => false
    | _ => false) 0 items plan.positions

/-- The check of a plan is sound. -/
theorem sound_of_check {items : List Surface.ExternalItem}
    (table_eq : plan.table = shapeTable items) (checked : plan.check items = true) :
    plan.Sound items := by
  obtain ⟨increasing, found⟩ := allAt_sound checked
  refine ⟨table_eq, increasing.imp Nat.ne_of_lt, fun position member => ?_⟩
  obtain ⟨item, item_eq, here⟩ := found position member
  split at here
  · rename_i definition
    split at here
    · rename_i shape shape_eq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, staticPositionOf?_eq] at here
      refine ⟨definition, shape, ?_, ?_, here.1.1.1, here.1.2, here.1.1.2, here.2⟩
      · rw [globalDefinitionAt?, item_eq]
      · rw [shape?, table_eq, shapeTable_getElem?, item_eq]
        exact shape_eq
    · cases here
  · cases here

/-- The code map gives the function of every closure of the plan the pointer to the block of the
symbol of its C function. The claims of the counted route hold at every code map with the code
pointers of the program, and a static closure fixes the map at its function. -/
def CodesAt (environment : Global.Environment) (codes : Name → Value) : Prop :=
  ∀ position ∈ plan.positions, ∀ cName arity fixed target,
    plan.shape? position = some (.closure cName arity fixed) →
      environment.findSymbol (LP64ClightContext.sourceIdentifier cName) = some target →
        codes (plan.function cName) = .pointer target Offset.zero

variable {plan}

/-- The address of a static of the plan is below the number of statics, and its position is the one
at that index. -/
theorem address_spec {position : Nat} (member : position ∈ plan.positions) :
    plan.address position < plan.positions.length ∧
      plan.positions[plan.address position]? = some position := by
  have below : plan.address position < plan.positions.length :=
    List.idxOf_lt_length_of_mem member
  exact ⟨below, (List.getElem?_eq_getElem below).trans (congrArg some (List.getElem_idxOf below))⟩

/-- Every source address below the number of statics is the address of a static of the plan. -/
theorem exists_address (nodup : plan.positions.Nodup) {source : SourceAddress}
    (below : source < plan.positions.length) :
    ∃ position ∈ plan.positions, plan.address position = source := by
  refine ⟨plan.positions[source], List.getElem_mem below, ?_⟩
  obtain ⟨inside, found⟩ := address_spec (List.getElem_mem below)
  rw [List.getElem?_eq_getElem inside, Option.some.injEq] at found
  exact nodup.eq_of_getElem_eq inside below found

/-- The object at the address of a static is the one of its shape. -/
theorem object_address {position : Nat} (member : position ∈ plan.positions) {shape : StaticShape}
    (shape_eq : plan.shape? position = some shape) :
    plan.object (plan.address position) =
      shape.object plan.address plan.function (plan.split position) := by
  simp only [object, (address_spec member).2, Option.bind_some, shape_eq, Option.map_some]

/-- The heap of the statics holds the object of each static at its address. -/
theorem heap_address {position : Nat} (member : position ∈ plan.positions) {shape : StaticShape}
    (shape_eq : plan.shape? position = some shape) :
    plan.state.heap (plan.address position) =
      some (shape.object plan.address plan.function (plan.split position)) := by
  rw [state, GroundStatics.initialSourceOf_heap (address_spec member).1,
    object_address member shape_eq]

/-- The definition at a position of a sound plan is a global of the items that decodes to its
shape. -/
theorem StaticAt.of?_eq {items : List Surface.ExternalItem}
    (table_eq : plan.table = shapeTable items) {position : Nat}
    {definition : Surface.GlobalDefinition} {shape : StaticShape}
    (static : plan.StaticAt items position definition shape) :
    .globalDefinition definition ∈ items ∧ StaticShape.of? items definition = some shape := by
  have item_eq : items[position]? = some (.globalDefinition definition) := by
    have found := static.definition_eq
    unfold globalDefinitionAt? at found
    split at found
    · rename_i at_
      cases found
      exact at_
    · cases found
  refine ⟨List.mem_of_getElem? item_eq, ?_⟩
  have shape_eq := static.shape_eq
  rw [shape?, table_eq, shapeTable_getElem?, item_eq] at shape_eq
  exact shape_eq

end StaticPlan

/-- **A world of the statics of `plan` at the memory `memory`** of the program `program`, whose
translation unit has the items `items`, at the code map `codes`: the world `allocation` has the
statics of the plan and nothing else below its source frontier, its target frontier is that of the
memory, it maps the address of each static to the block of its symbol (`linked`), and the block of
each source address holds the object of the plan there (`held`), an object of the 64-bit runtime
(`valid`), with the count 0 (`counts`) and no writable byte (`notWritable`). -/
structure StaticWorld (program : Clight.ProgramInput) (items : List Surface.ExternalItem)
    (codes : Name → Value) (plan : StaticPlan) (allocation : BlockAllocation)
    (memory : Memory.State) : Prop where
  sourceNext_eq : allocation.sourceNext = plan.positions.length
  frontier : allocation.targetNext = memory.nextBlock
  sound : plan.Sound items
  linked : StaticsLinked items plan.positions (Global.ofProgram program) allocation.embedding
    plan.address
  valid : ∀ source, source < allocation.sourceNext →
    (plan.object source).Valid CertiLean.RuntimeLimits.lean64
  held : ∀ source, source < allocation.sourceNext →
    StaticHeld codes allocation memory (allocation.embedding source) (plan.object source)
  counts : ∀ source, source < allocation.sourceNext →
    memory.load .int32 (allocation.embedding source) 0 = some (.int 0)
  notWritable : ∀ source, source < allocation.sourceNext →
    ∀ offset, memory.hasPermission .current (allocation.embedding source) offset .writable = false

/-- A world of the statics is one at every table of digits. -/
theorem StaticWorld.withDigits {program : Clight.ProgramInput} {items : List Surface.ExternalItem}
    {codes : Name → Value} {plan : StaticPlan} {allocation : BlockAllocation}
    {memory : Memory.State} (world : StaticWorld program items codes plan allocation memory)
    (digits : DigitTable) :
    StaticWorld program items codes plan (allocation.withDigits digits) memory where
  sourceNext_eq := world.sourceNext_eq
  frontier := world.frontier
  sound := world.sound
  linked := world.linked
  valid := world.valid
  held := fun source below => (world.held source below).withDigits digits
  counts := world.counts
  notWritable := world.notWritable

/-- **The initial memory of a certified program holds every static of a sound plan.** In the initial
memory of an LP64 complete-program certificate there is one allocation that is a world of the
statics of the plan (`StaticWorld`) at every code map that gives the functions of its closures their
code pointers (`StaticPlan.CodesAt`). It holds for every program and every plan of its statics, the
plan of all of them included. -/
theorem _root_.CertiLean.EmitC.Program.Certificate.staticWorld
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certificate :
      Program.Certificate moduleName declarationNames output resolved runtime
        LP64ClightContext.context header main)
    {memory : Memory.State}
    (initialized : Global.initialMemory certificate.program = some memory) {plan : StaticPlan}
    (sound : plan.Sound certificate.surfaceUnit.items) :
    ∃ allocation, ∀ codes, plan.CodesAt (Global.ofProgram certificate.program) codes →
      StaticWorld certificate.program certificate.surfaceUnit.items codes plan allocation
        memory := by
  classical
  -- The block of each static.
  have blockAt : ∀ position : Nat, ∃ block : Block, position ∈ plan.positions →
      ∃ definition shape,
        plan.StaticAt certificate.surfaceUnit.items position definition shape ∧
          (Global.ofProgram certificate.program).findSymbol
              (LP64ClightContext.sourceIdentifier definition.name) = some block ∧
            memory.validBlock block := by
    intro position
    by_cases member : position ∈ plan.positions
    · obtain ⟨definition, shape, static⟩ := sound.statics position member
      obtain ⟨identifier, block, identifier_eq, symbol, valid, -⟩ :=
        certificate.hasPermission_writable_of_const initialized (static.of?_eq sound.table_eq).1
          static.const_eq
      have same : LP64ClightContext.sourceIdentifier definition.name = identifier :=
        Option.some.inj identifier_eq
      exact ⟨block, fun _ => ⟨definition, shape, static, same ▸ symbol, valid⟩⟩
    · exact ⟨.one, fun member' => absurd member' member⟩
  obtain ⟨blockOf, blockOf_spec⟩ := Classical.axiomOfChoice blockAt
  have distinct : (plan.positions.map blockOf).Nodup := by
    refine List.pairwise_map.mpr (sound.nodup.imp_of_mem fun {left right} leftIn rightIn ne same =>
      ne ?_)
    obtain ⟨leftDefinition, _, leftStatic, leftSymbol, -⟩ := blockOf_spec left leftIn
    obtain ⟨rightDefinition, _, rightStatic, rightSymbol, -⟩ := blockOf_spec right rightIn
    rw [same] at leftSymbol
    have names := LP64ClightContext.sourceIdentifier_injective
      ((Global.ofProgram_symbolsDistinct _).injective _ _ _ leftSymbol rightSymbol)
    have positions := leftStatic.first
    rw [names, rightStatic.first] at positions
    exact (Option.some.inj positions).symm
  have valid : ∀ block ∈ plan.positions.map blockOf, memory.validBlock block := by
    intro block member
    obtain ⟨position, positionIn, rfl⟩ := List.mem_map.mp member
    obtain ⟨_, _, _, _, valid⟩ := blockOf_spec position positionIn
    exact valid
  have sourceNext_eq :
      (BlockAllocation.ofBlocks memory (plan.positions.map blockOf) valid distinct).sourceNext =
        plan.positions.length := List.length_map _
  have image : ∀ position ∈ plan.positions,
      (BlockAllocation.ofBlocks memory (plan.positions.map blockOf) valid
        distinct).embedding.toBlock (plan.address position) = blockOf position := by
    intro position member
    show ((plan.positions.map blockOf)[plan.address position]?).getD .one = _
    rw [List.getElem?_map, (StaticPlan.address_spec member).2]
    rfl
  have frontier :
      (BlockAllocation.ofBlocks memory (plan.positions.map blockOf) valid distinct).targetNext =
        memory.nextBlock := rfl
  refine ⟨BlockAllocation.ofBlocks memory (plan.positions.map blockOf) valid distinct,
    fun codes coded => ?_⟩
  generalize BlockAllocation.ofBlocks memory (plan.positions.map blockOf) valid distinct =
    allocation at sourceNext_eq image frontier
  have linked : StaticsLinked certificate.surfaceUnit.items plan.positions
      (Global.ofProgram certificate.program) allocation.embedding plan.address := by
    intro position member definition definition_eq
    obtain ⟨found, shape, static, symbol, -⟩ := blockOf_spec position member
    rw [static.definition_eq, Option.some.injEq] at definition_eq
    subst definition_eq
    exact ⟨sourceNext_eq ▸ (StaticPlan.address_spec member).1,
      symbol.trans (congrArg some (image position member).symm)⟩
  -- Every source address is that of a static of the plan.
  have each : ∀ {holds : SourceAddress → Prop},
      (∀ position (member : position ∈ plan.positions) definition shape,
        plan.StaticAt certificate.surfaceUnit.items position definition shape →
          (Global.ofProgram certificate.program).findSymbol
              (LP64ClightContext.sourceIdentifier definition.name) =
            some (allocation.embedding (plan.address position)) →
              holds (plan.address position)) →
        ∀ source, source < allocation.sourceNext → holds source := by
    intro holds all source below
    obtain ⟨position, member, rfl⟩ := StaticPlan.exists_address sound.nodup (sourceNext_eq ▸ below)
    obtain ⟨definition, shape, static, symbol, -⟩ := blockOf_spec position member
    exact all position member definition shape static
      (symbol.trans (congrArg some (image position member).symm))
  exact
    { sourceNext_eq
      frontier
      sound
      linked
      valid := each fun position member definition shape static symbol => by
        rw [StaticPlan.object_address member static.shape_eq]
        exact static.sound.valid _ _
      held := each fun position member definition shape static symbol => by
        rw [StaticPlan.object_address member static.shape_eq]
        obtain ⟨itemMember, shape_eq⟩ := static.of?_eq sound.table_eq
        exact certificate.staticShape_held initialized itemMember static.const_eq shape_eq
          (compactSize_of_isSized static.sized) static.sound symbol linked
          fun cName arity fixed target closure_eq =>
            coded position member cName arity fixed target (closure_eq ▸ static.shape_eq)
      counts := each fun position member definition shape static symbol =>
        have ⟨itemMember, shape_eq⟩ := static.of?_eq sound.table_eq
        certificate.staticShape_count initialized itemMember shape_eq symbol
      notWritable := each fun position member definition shape static symbol =>
        certificate.const_notWritable initialized (static.of?_eq sound.table_eq).1 static.const_eq
          rfl symbol }

/-- **The initial memory of every closing input holds every static of a sound plan**: it exists, and
`Certificate.staticWorld` holds there. -/
theorem Closing.Input.staticWorld (input : Closing.Input) {plan : StaticPlan}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ allocation, ∀ codes, plan.CodesAt (Global.ofProgram input.program.input) codes →
        StaticWorld input.program.input input.programCertificate.surfaceUnit.items codes plan
          allocation memory := by
  obtain ⟨memory, initialized⟩ := input.initialMemory_exists
  exact ⟨memory, initialized, input.programCertificate.staticWorld initialized sound⟩

/-! ## The source objects of the statics -/

namespace StaticPlan

variable {plan : StaticPlan} {items : List Surface.ExternalItem}

/-- The object fields of a static are ground values of the source heap when the statics that they
name are. -/
private theorem sourceFields {functions : Name → Option (String × Nat)}
    {heap : CertiLean.Runtime.Heap} {valueOf : Nat → Option GroundValue}
    (each : ∀ position ∈ plan.positions, ∀ value, valueOf position = some value →
      SourceGround functions heap (.heap (plan.address position)) value) :
    ∀ {words : List ShapeWord} {values : List GroundValue},
      (∀ word ∈ words, word.IsField plan.positions) →
        words.mapM (ShapeWord.value? valueOf) = some values →
          SourceFields functions heap (words.map (·.source plan.address)) values := by
  intro words
  induction words with
  | nil =>
    intro values _ values_eq
    cases values_eq
    exact .nil
  | cons word rest ih =>
    intro values fields values_eq
    rw [List.mapM_cons] at values_eq
    obtain ⟨head, head_eq, values_eq⟩ := Option.bind_eq_some_iff.mp values_eq
    obtain ⟨tail, tail_eq, values_eq⟩ := Option.bind_eq_some_iff.mp values_eq
    cases values_eq
    refine .cons ?_ (ih (fun other member => fields other (.tail _ member)) tail_eq)
    have field := fields word (.head _)
    cases word with
    | boxed number => cases head_eq; exact .boxed number
    | static position => exact each position field head head_eq
    | invalid => exact field.elim

/-- **A static of the plan is the source object of its ground value.** When the table of a sound
plan gives the static at `position` the ground value `value` (`shapeValue?`, the value that
`pointerGroundValue?` reads from the C), its source address holds `value` in the source state of the
plan (`SourceGround`), at every map `functions` that gives the function of each closure of the plan
its C name and arity. -/
theorem Sound.sourceGround (sound : plan.Sound items) {functions : Name → Option (String × Nat)}
    (named : ∀ position ∈ plan.positions, ∀ cName arity fixed,
      plan.shape? position = some (.closure cName arity fixed) →
        functions (plan.function cName) = some (cName, arity)) :
    ∀ {fuel position : Nat} {value : GroundValue}, position ∈ plan.positions →
      shapeValue? plan.table fuel position = some value →
        SourceGround functions plan.state.heap (.heap (plan.address position)) value := by
  intro fuel
  induction fuel with
  | zero => intro position value _ value_eq; cases value_eq
  | succ fuel ih =>
    intro position value member value_eq
    obtain ⟨definition, shape, static⟩ := sound.statics position member
    have lookup := heap_address member static.shape_eq
    have entry : plan.table[position]? = some (some shape) := by
      have shape_eq := static.shape_eq
      rw [shape?] at shape_eq
      cases found : plan.table[position]? with
      | none => rw [found] at shape_eq; cases shape_eq
      | some entry => rw [found] at shape_eq; exact congrArg some shape_eq
    simp only [shapeValue?, entry] at value_eq
    have fields := fun {words : List ShapeWord} {values : List GroundValue} =>
      sourceFields (plan := plan) (functions := functions) (words := words) (values := values)
        fun position member value => ih member
    have staticSound := static.sound
    have reads := StaticShape.reads_of? (static.of?_eq sound.table_eq).2
    cases shape with
    | string data =>
      cases value_eq
      exact .string data lookup rfl
    | constructor tag words scalarWords =>
      obtain ⟨values, values_eq, rfl⟩ := Option.map_eq_some_iff.mp value_eq
      obtain ⟨-, -, below, scalars, isField⟩ := staticSound
      have words_eq : ((scalarWords.take (plan.split position).1).map UInt64.ofNat).map
            UInt64.toNat ++
          wordsOfBytes (((bytesOfWords (scalarWords.drop (plan.split position).1)).take
            (plan.split position).2).map UInt8.toNat) = scalarWords := by
        rw [scalars, List.map_map]
        refine (congrArg (· ++ _) ?_).trans (List.take_append_drop _ _)
        exact (List.map_congr_left fun word member =>
          UInt64.toNat_ofNat_of_lt' (below word (List.mem_of_mem_take member))).trans
            (List.map_id' _)
      have ground := SourceGround.constructor lookup rfl rfl (fields isField values_eq)
      rwa [words_eq] at ground
    | array elements =>
      obtain ⟨values, values_eq, rfl⟩ := Option.map_eq_some_iff.mp value_eq
      exact .array (capacity := elements.length) lookup
        (by simp only [StaticShape.object, List.length_map]) (fields staticSound.2 values_eq)
    | closure cName arity fixed =>
      obtain ⟨values, values_eq, rfl⟩ := Option.map_eq_some_iff.mp value_eq
      exact .closure lookup (named position member cName arity fixed static.shape_eq) rfl
        (fields staticSound.2 values_eq)
    | byteArray bytes =>
      cases value_eq
      cases reads with
      | byteArray _ _ object_eq =>
        have small := GroundObject.ofInitializer?_byteArray_lt object_eq
        have bytes_eq : (bytes.map UInt8.ofNat).map UInt8.toNat = bytes := by
          rw [List.map_map]
          exact (List.map_congr_left fun byte member =>
            UInt8.toNat_ofNat_of_lt' (small byte member)).trans (List.map_id' bytes)
        have ground := SourceGround.byteArray (functions := functions)
          (capacity := bytes.length) (bytes := bytes.map UInt8.ofNat) lookup
          (by simp only [StaticShape.object, List.length_map])
        rwa [bytes_eq] at ground

end StaticPlan

/-! ## The caller conditions of the claims -/

namespace StaticWorld

variable {program : Clight.ProgramInput} {items : List Surface.ExternalItem}
  {codes : Name → Value} {plan : StaticPlan} {allocation : BlockAllocation}
  {memory : Memory.State} (world : StaticWorld program items codes plan allocation memory)

include world

/-- The source heap of the world has exactly the objects of the plan below its source frontier. -/
theorem lookup {source : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (found : plan.state.heap source = some object) :
    source < allocation.sourceNext ∧ object = plan.object source := by
  rw [world.sourceNext_eq]
  by_cases below : source < plan.positions.length
  · rw [StaticPlan.state, GroundStatics.initialSourceOf_heap below] at found
    exact ⟨below, (Option.some.inj found).symm⟩
  · simp only [StaticPlan.state, GroundStatics.initialSourceOf, below, ↓reduceIte,
      reduceCtorEq] at found

/-- The source state of the statics is related to the memory in the world, at every projection
identifiers and every set of reserved blocks that the world avoids. -/
theorem relation {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    (avoids : allocation.embedding.Avoids reserved) :
    AllocationStateRelation ids reserved allocation plan.state memory := by
  have built := AllocationStateRelation.ofInitialObjects (ids := ids) avoids world.frontier
    world.valid fun source below fields usizes bytes payload => by
      have held := world.held source below
      generalize plan.object source = object at held payload ⊢
      cases held with
      | constructor represented => cases payload; exact represented ids
      | _ => cases payload
  rwa [world.sourceNext_eq] at built

/-- The counts of the statics fit every headroom: each is uncounted and its count word is 0. -/
theorem countsReady (headroom : Nat) : CountsReady headroom allocation plan.state memory := by
  intro source object found
  obtain ⟨below, rfl⟩ := world.lookup found
  rw [(world.held source below).uncounted]
  exact ⟨⟨0, world.counts source below, rfl⟩, trivial, fun counted => (counted rfl).elim⟩

/-- Every closure static is related to its block at the code map of the world. -/
theorem closureHeap :
    EmbeddedClosureHeapRelation allocation.embedding codes plan.state.heap memory := by
  intro source object function arity fixed found payload
  obtain ⟨below, rfl⟩ := world.lookup found
  have held := world.held source below
  generalize plan.object source = object at held payload ⊢
  cases held with
  | closure related => cases payload; exact related
  | _ => cases payload

/-- **The world of the statics meets the caller conditions of the closure claims**
(`ClosureCallerReady`), at every projection identifiers and every set of reserved blocks that it
avoids. -/
theorem closureCallerReady {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    (avoids : allocation.embedding.Avoids reserved) :
    ClosureCallerReady ids codes allocation plan.state memory reserved :=
  ⟨world.relation avoids, world.countsReady 0, world.closureHeap⟩

/-- Every static is persistent in the source state. -/
theorem persistent {source : SourceAddress} (below : source < allocation.sourceNext) :
    plan.state.Persistent (.heap source) := by
  intro found same
  cases same
  refine ⟨plan.object source, ?_, (world.held source below).uncounted⟩
  rw [world.sourceNext_eq] at below
  exact GroundStatics.initialSourceOf_heap below

end StaticWorld

/-! ## The pointer globals of the closed terms -/

/-- **The pointer global of a closed term holds the address of its static.** In a world of the
statics of a certified program at its initial memory, the pointer global `cName` whose static is at
the position `position` of the plan (`pointerPosition?`) has a valid block that holds the pointer to
the block of that static, and the block of no static is that block. -/
theorem _root_.CertiLean.EmitC.Program.Certificate.staticWorld_pointer
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certificate :
      Program.Certificate moduleName declarationNames output resolved runtime
        LP64ClightContext.context header main)
    {memory : Memory.State}
    (initialized : Global.initialMemory certificate.program = some memory) {plan : StaticPlan}
    {codes : Name → Value} {allocation : BlockAllocation}
    (world : StaticWorld certificate.program certificate.surfaceUnit.items codes plan allocation
      memory) {cName : String} {position : Nat}
    (found : pointerPosition? certificate.surfaceUnit.items cName = some position)
    (member : position ∈ plan.positions) :
    ∃ block,
      (Global.ofProgram certificate.program).findSymbol (LP64ClightContext.sourceIdentifier cName) =
          some block ∧
        memory.validBlock block ∧
        plan.address position < allocation.sourceNext ∧
        memory.load .int64 block 0 =
          some (.pointer (allocation.embedding (plan.address position)) (Offset.ofInt 0)) ∧
        ∀ source, source < allocation.sourceNext → allocation.embedding source ≠ block := by
  obtain ⟨target, pointer, static⟩ := pointerPosition?_of_target found
  obtain ⟨block, targetBlock, symbol, valid, targetSymbol, -, load⟩ :=
    certificate.pointerTarget?_load initialized pointer
  obtain ⟨definition, definition_eq, rfl⟩ := globalDefinitionAt?_of_staticPosition? static
  obtain ⟨below, linked⟩ := world.linked position member definition definition_eq
  cases targetSymbol.symm.trans linked
  refine ⟨block, symbol, valid, below, load, ?_⟩
  intro source sourceBelow same
  rw [world.sourceNext_eq] at sourceBelow
  obtain ⟨other, otherIn, rfl⟩ := StaticPlan.exists_address world.sound.nodup sourceBelow
  obtain ⟨otherDefinition, shape, otherStatic⟩ := world.sound.statics other otherIn
  have otherSymbol := (world.linked other otherIn _ otherStatic.definition_eq).2
  rw [show allocation.embedding.toBlock (plan.address other) = block from same] at otherSymbol
  have names := LP64ClightContext.sourceIdentifier_injective
    ((Global.ofProgram_symbolsDistinct _).injective _ _ _ otherSymbol symbol)
  have reads := StaticShape.reads_of? (otherStatic.of?_eq world.sound.table_eq).2
  have type_ne : ∀ type, otherDefinition.type ≠ .pointer type := by
    intro type
    cases reads with
    | string type_eq | constructor type_eq | array type_eq | closure type_eq | byteArray type_eq =>
      rw [type_eq]
      exact nofun
  unfold pointerTarget? at pointer
  rw [findGlobalDefinition?_eq_bind, ← names, otherStatic.first, Option.bind_some,
    otherStatic.definition_eq] at pointer
  dsimp only at pointer
  split at pointer
  · rename_i type_eq _
    exact type_ne _ type_eq
  · cases pointer

end CertiLean.EndToEnd
