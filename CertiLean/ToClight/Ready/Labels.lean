/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.LoweringCases
public import CertiLean.EmitC.Direct.SwitchArms
public import CertiLean.EmitC.Ready.Basic
public import CertiLean.EmitC.Resolve
public import CertiLean.EmitC.TailCall
public import CertiLean.ToClight.Labels
public import CertiLean.ToClight.Ready.LabelFold

/-!
# Generated-label readiness

Control-flow labels come only from LCNF binder names. This module gives the exact
label inventory of a declaration as the emitter walks it, proves that a reserved
label distinct from every binder name is fresh, and checks the labels of every
declaration retained after Lean's internalization pass.
-/

@[expose] public section

/-!
## Generated-label readiness

This module connects the label inventory of real impure LCNF to
the labels declared by `Direct.emitCode`. The inventory follows the emitter's
control flow exactly: a recognized tail call ends basic-block emission, case
alternative bodies contribute their complete emitted labels, and join-point
bodies are emitted after the enclosing basic block.
-/

namespace CertiLean.EmitC.GeneratedLabelReadiness

open Lean
open Lean.Compiler.LCNF

mutual

  /--
  Labels emitted by a source-order list of case alternatives.
  -/
  def Alternatives.emittedLabels
      (context : Direct.Context) :
      List (Alt .impure) → List String
    | [] =>
        []
    | .ctorAlt _ code :: alternatives
    | .default code :: alternatives =>
        Code.emittedLabels context code ++
          Alternatives.emittedLabels context alternatives

  termination_by alternatives =>
    6 * sizeOf alternatives + 1
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  Labels emitted while constructing the executable basic block of a
  code node.
  -/
  def Code.basicBlockLabels
      (context : Direct.Context) :
      Code .impure → List String
    | .jp (k := next) .. =>
        Code.basicBlockLabels context next
    | code@(.let _ next) =>
        if Direct.isTailCall context code then
          []
        else
          Code.basicBlockLabels context next
    | .inc (k := next) ..
    | .dec (k := next) ..
    | .del (k := next) ..
    | .setTag (k := next) ..
    | .oset (k := next) ..
    | .uset (k := next) ..
    | .sset (k := next) .. =>
        Code.basicBlockLabels context next
    | .cases (.mk _ _ _ ⟨alternatives⟩) =>
        Alternatives.emittedLabels context alternatives
    | .return ..
    | .jmp ..
    | .unreach .. =>
        []

  termination_by code =>
    6 * sizeOf code + 4
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  Labels emitted by the join-point suffix of a code node.
  -/
  def Code.joinPointLabels
      (context : Direct.Context) :
      Code .impure → List String
    | .jp (.mk _ name _ _ bodyCode) next =>
        Direct.binderName name ::
          (Code.emittedLabels context bodyCode ++
            Code.joinPointLabels context next)
    | .let (k := next) ..
    | .inc (k := next) ..
    | .dec (k := next) ..
    | .del (k := next) ..
    | .setTag (k := next) ..
    | .oset (k := next) ..
    | .uset (k := next) ..
    | .sset (k := next) .. =>
        Code.joinPointLabels context next
    | .cases ..
    | .return ..
    | .jmp ..
    | .unreach .. =>
        []

  termination_by code =>
    6 * sizeOf code + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- Source-order label inventory emitted for code. -/
  def Code.emittedLabels
      (context : Direct.Context)
      (code : Code .impure) : List String :=
    Code.basicBlockLabels context code ++
      Code.joinPointLabels context code

  termination_by
    6 * sizeOf code + 5
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

end

/--
The complete label inventory generated from one code value contains
no duplicate C labels.

This is the exact post-internalization freshness property required by generated
`goto` execution. It is stated over the context-sensitive inventory,
so recognized self-tail calls and every nested case/join body are covered.
-/
def Code.GeneratedLabelsUnique
    (context : Direct.Context)
    (code : Code .impure) : Prop :=
  (Code.emittedLabels context code).Nodup

mutual

/-- Both components are exactly the emitter's inventories, including the
join-point suffix of a block whose main path ends at a tail call. -/
theorem inventory_eq (context : Direct.Context) (code : Code .impure) :
    inventory code =
      (Code.basicBlockLabels context code, Code.joinPointLabels context code) := by
  cases code with
  | «let» d tail =>
    rw [Code.basicBlockLabels, Code.joinPointLabels]
    have ht : (if Direct.isTailCall context (.let d tail) then [] else Code.basicBlockLabels context tail) =
        Code.basicBlockLabels context tail := by
      split
      · rename_i h
        cases tail <;> first | contradiction | cases h | rw [Code.basicBlockLabels]
      · rfl
    rw [ht]
    exact inventory_eq context tail
  | jp decl tail =>
    cases decl with
    | mk f n p t body =>
      have step : inventory (.jp ⟨f, n, p, t, body⟩ tail) =
          ((inventory tail).1, (Direct.binderName n ::
            ((inventory body).1 ++ (inventory body).2)) ++
            (inventory tail).2) := rfl
      rw [step, inventory_eq context tail, inventory_eq context body,
        Code.basicBlockLabels, Code.joinPointLabels, Code.emittedLabels]
      rfl
  | cases c =>
    obtain ⟨n, t, x, ⟨alts⟩⟩ := c
    rw [Code.basicBlockLabels, Code.joinPointLabels]
    exact inventory_cases context n t x alts
  | oset _ _ _ tail | uset _ _ _ tail | sset _ _ _ _ _ tail | setTag _ _ tail
  | inc _ _ _ _ tail | dec _ _ _ _ _ tail | del _ tail =>
    rw [Code.basicBlockLabels, Code.joinPointLabels]
    exact inventory_eq context tail
  | «fun» _ _ h => contradiction
  | jmp _ _ | «return» _ | unreach _ =>
    rw [Code.basicBlockLabels, Code.joinPointLabels]
    rfl
termination_by sizeOf code

/-- The alternatives contribute their complete inventories in source order. -/
theorem inventory_cases (context : Direct.Context) (n : Name) (t : Expr) (x : FVarId)
    (alts : List (Alt .impure)) :
    inventory (.cases ⟨n, t, x, ⟨alts⟩⟩) =
      (Alternatives.emittedLabels context alts, []) := by
  cases alts with
  | nil =>
    rw [Alternatives.emittedLabels]
    rfl
  | cons a tail =>
    cases a with
    | alt _ _ _ _ => contradiction
    | default body | ctorAlt _ body =>
      rw [Alternatives.emittedLabels, Code.emittedLabels]
      have h := inventory_eq context body
      have k := inventory_cases context n t x tail
      have first : (inventory body).1 = Code.basicBlockLabels context body := congrArg Prod.fst h
      have later : (inventory body).2 = Code.joinPointLabels context body := congrArg Prod.snd h
      have rest : (inventory (.cases ⟨n, t, x, ⟨tail⟩⟩)).1 =
          Alternatives.emittedLabels context tail := congrArg Prod.fst k
      rw [← first, ← later, ← rest]
      rfl
termination_by sizeOf alts + 1

end

/-- Check the inventory through a trie of exact numbers, retaining source
order and avoiding pairwise scans through the mangled names. -/
noncomputable def distinct (_context : Direct.Context) (code : Code .impure) : Bool :=
  let names := inventory code
  KeyTrie.nodupCheck ((names.1 ++ names.2).map fun s => Utf8.number (Utf8.bytes s))

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/-- Decide the same predicate on the original context-sensitive inventory. -/
def distinctCompiled (context : Direct.Context) (code : Code .impure) :=
  decide (Code.emittedLabels context code).Nodup

/-- Compiled code uses the emitter's original decision. The kernel evaluates
the equivalent single walk and exact numeric check. -/
@[csimp] theorem distinct_eq : distinct = distinctCompiled := by
  funext context code
  apply Bool.eq_iff_iff.mpr
  simp only [distinct, inventory_eq context code, KeyTrie.nodupCheck_eq_decide, decide_eq_true_eq,
    number_nodup, distinctCompiled, Code.emittedLabels]

end ByteComparisons

/-- Surface-C label inventories distribute over statement-list append. -/
theorem surfaceDeclaredLabels_append
    (left right : List Surface.Statement) :
    Surface.Statements.declaredLabels (left ++ right) =
      Surface.Statements.declaredLabels left ++
        Surface.Statements.declaredLabels right := by
  induction left with
  | nil =>
      rfl
  | cons statement statements inductionHypothesis =>
      simp only [List.cons_append, Surface.Statements.declaredLabels,
        inductionHypothesis, List.append_assoc]

/--
A successful monadic statement map is label-free when every emitted element
is label-free.
-/
theorem mapM_declaredLabels
    {emit : α → Except Direct.Error Surface.Statement}
    (inputs : List α)
    (hempty :
      ∀ input statement,
        emit input = .ok statement →
          statement.declaredLabels = [])
    {statements : List Surface.Statement}
    (hemitted : inputs.mapM emit = .ok statements) :
    Surface.Statements.declaredLabels statements = [] :=
  Readiness.mapM_ok_induction (motive := fun _ statements => Surface.Statements.declaredLabels statements = [])
    rfl (fun input statement _ _ emission (tailLabels : Surface.Statements.declaredLabels _ = []) => by
      simp [Surface.Statements.declaredLabels, hempty input statement emission, tailLabels]) hemitted

/--
The declarations allocated for join parameters contain no C labels.
-/
theorem parameterDeclarations_declaredLabels
    {parameters : List (Param .impure)}
    {statements : List Surface.Statement}
    (hemitted :
      parameters.mapM (fun parameter => do
        return Surface.Statement.declare .automatic
          (← Direct.ofImpureType parameter.type)
          (Direct.binderName parameter.binderName) none) =
        .ok statements) :
    Surface.Statements.declaredLabels statements = [] :=
  mapM_declaredLabels parameters (fun parameter statement h => by
    lowering_cases h with type
    subst h
    rfl) hemitted

/-- Variable-allocation declarations contain no C labels. -/
theorem declareVariables_declaredLabels
    {context : Direct.Context}
    {code : Code .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.declareVariables context code = .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  match code with
  | .let declaration next =>
      cases htail :
          Direct.isTailCall context (.let declaration next) with
      | true =>
          simp only [Direct.declareVariables, htail, ite_eq_left]
            at hemitted
          injection hemitted with hequal
          subst statements
          rfl
      | false =>
          lowering_cases hemitted [Direct.declareVariables, htail] with type rest
          subst hemitted
          simp [Surface.Statements.declaredLabels, Surface.Statement.declaredLabels,
            declareVariables_declaredLabels hrest]
  | .fun declaration next purity =>
      cases purity
  | .jp declaration next =>
      lowering_cases hemitted [Direct.declareVariables] with parameterStatements rest
      subst hemitted
      rw [surfaceDeclaredLabels_append, parameterDeclarations_declaredLabels hparameterStatements,
        declareVariables_declaredLabels hrest]
      rfl
  | .jmp _ _
  | .cases _
  | .return _
  | .unreach _ =>
      simp only [Direct.declareVariables] at hemitted
      injection hemitted with hequal
      subst statements
      rfl
  | .oset _ _ _ next _
  | .uset _ _ _ next _
  | .sset _ _ _ _ _ next _
  | .setTag _ _ next _
  | .inc _ _ _ _ next _
  | .dec _ _ _ _ _ next _
  | .del _ next _ =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      exact declareVariables_declaredLabels hnext

termination_by 6 * sizeOf code
decreasing_by all_goals decreasing_tactic

/--
A successful `filterMapM` has an empty label inventory when every retained
statement has an empty label inventory.
-/
theorem filterMapM_declaredLabels
    {emit : α → Except Direct.Error (Option Surface.Statement)}
    (inputs : List α)
    (hempty :
      ∀ input statement,
        emit input = .ok (some statement) →
          statement.declaredLabels = [])
    {statements : List Surface.Statement}
    (hemitted : inputs.filterMapM emit = .ok statements) :
    Surface.Statements.declaredLabels statements = [] :=
  Readiness.filterMapM_ok_induction
    (motive := fun _ statements => Surface.Statements.declaredLabels statements = []) rfl
    (fun _ _ _ _ tailLabels => tailLabels)
    (fun input statement _ _ emission (tailLabels : Surface.Statements.declaredLabels _ = []) => by
      simp [Surface.Statements.declaredLabels, hempty input statement emission, tailLabels]) hemitted

open CertiLean.EmitC.ConstructorCorrespondence
  (TailCallTriple IndexedTailCallTriple emitTailAssignment emitTailDeclaration emitTailCopy
    emitTailAssignment_some emitTailDeclaration_some emitTailCopy_some)

/-- If `emitTailAssignment triple` succeeds with `some statement`, then `statement` declares no labels. -/
theorem emitTailAssignment_declaredLabels
    (triple : TailCallTriple)
    (statement : Surface.Statement)
    (hemitted :
      emitTailAssignment triple = .ok (some statement)) :
    statement.declaredLabels = [] := by
  obtain ⟨_, _, _, rfl⟩ := emitTailAssignment_some hemitted
  rfl

/-- If `emitTailDeclaration triple` succeeds with `some statement`, then `statement` declares no labels. -/
theorem emitTailDeclaration_declaredLabels
    (triple : IndexedTailCallTriple)
    (statement : Surface.Statement)
    (hemitted :
      emitTailDeclaration triple = .ok (some statement)) :
    statement.declaredLabels = [] := by
  obtain ⟨_, _, _, rfl⟩ := emitTailDeclaration_some hemitted
  rfl

/-- If `emitTailCopy triple` succeeds with `some statement`, then `statement` declares no labels. -/
theorem emitTailCopy_declaredLabels
    (triple : IndexedTailCallTriple)
    (statement : Surface.Statement)
    (hemitted :
      emitTailCopy triple = .ok (some statement)) :
    statement.declaredLabels = [] := by
  obtain ⟨_, _, _, _, _, rfl⟩ := emitTailCopy_some hemitted
  rfl

/-- A successful buffered self-tail-call emission declares no labels. -/
theorem emitTailCall_declaredLabels
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitTailCall context declaration = .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  obtain ⟨_, _, _, _, _, _, triples, _, _, _, _, _, _, _, _, _, assignmentsEmission,
    prefixEmission, rfl⟩ := SemanticBridge.emitTailCall_decompose hemitted
  rw [surfaceDeclaredLabels_append]
  cases prefixEmission with
  | direct =>
      rw [filterMapM_declaredLabels triples emitTailAssignment_declaredLabels
        assignmentsEmission]
      rfl
  | buffered declarations copies _ declarationsEmission copiesEmission =>
      simp [Surface.Statements.declaredLabels, Surface.Statement.declaredLabels,
        surfaceDeclaredLabels_append,
        filterMapM_declaredLabels triples.zipIdx emitTailDeclaration_declaredLabels
          declarationsEmission,
        filterMapM_declaredLabels triples.zipIdx emitTailCopy_declaredLabels copiesEmission]

/-- Constructor-field stores introduce no labels. -/
theorem ctorSetStatements_declaredLabels
    {context : Direct.Context}
    {target : Surface.Expr}
    {arguments : List Surface.Expr}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.ctorSetStatements context target arguments =
        .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  refine mapM_declaredLabels
    (emit := fun (argument, index) => do
      return Surface.Statement.expression
        (Direct.runtimeCallWithPrototype "lean_ctor_set" .void
          Direct.objectSetParameterTypes
          [target, ← Direct.natLiteral context index, argument]))
    arguments.zipIdx ?_ ?_
  · intro input statement hstatement
    rcases input with ⟨argument, index⟩
    lowering_cases hstatement with literal
    subst hstatement
    rfl
  · simpa only [Direct.ctorSetStatements] using hemitted

/-- Constructor-field release statements introduce no labels. -/
theorem constructorReleases_declaredLabels
    {context : Direct.Context}
    {object : Surface.Expr}
    {indices : List Nat}
    {statements : List Surface.Statement}
    (hemitted :
      indices.mapM (fun index => do
        return Surface.Statement.expression
          (Direct.runtimeCallWithPrototype
            "lean_ctor_release" .void Direct.ctorReleaseParameterTypes
            [object, ← Direct.natLiteral context index])) =
        .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  refine mapM_declaredLabels indices ?_ hemitted
  intro index statement hstatement
  lowering_cases hstatement with literal
  subst hstatement
  rfl

/-- Closure-environment stores introduce no labels. -/
theorem closureSetStatements_declaredLabels
    {context : Direct.Context}
    {target : Surface.Expr}
    {arguments : List (Surface.Expr × Nat)}
    {statements : List Surface.Statement}
    (hemitted :
      arguments.mapM (fun (argument, index) => do
        return Surface.Statement.expression
          (Direct.runtimeCallWithPrototype "lean_closure_set" .void
            Direct.objectSetParameterTypes
            [target, ← Direct.natLiteral context index, argument])) =
        .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  refine mapM_declaredLabels arguments ?_ hemitted
  intro input statement hstatement
  rcases input with ⟨argument, index⟩
  lowering_cases hstatement with literal
  subst hstatement
  rfl

/-- Ordinary let-value emission introduces no C labels. -/
theorem emitLet_declaredLabels
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  simp only [Direct.emitLet] at hemitted
  repeat' first
    | split at hemitted
    | simp_all [Direct.emitFullApplication, EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq,
        Direct.emitPartialApplication,
        Direct.emitClosureApplication,
        Direct.emitLiteral, Direct.assignment]
  all_goals
    simp only [Bind.bind, Except.bind, Functor.map,
      Except.map] at hemitted
    repeat' first
      | split at hemitted
      | simp_all
  all_goals
    subst statements
    simp only [Surface.Statements.declaredLabels,
      Surface.Statement.declaredLabels,
      surfaceDeclaredLabels_append, List.append_nil,
      List.nil_append] <;>
      first
      | exact ctorSetStatements_declaredLabels (by assumption)
      | exact constructorReleases_declaredLabels (by assumption)
      | exact closureSetStatements_declaredLabels (by assumption)
      | rfl

/-- Reference-count increment emission introduces no C labels. -/
theorem emitIncrement_declaredLabels
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {statement : Surface.Statement}
    (hemitted :
      Direct.emitIncrement context fvarId count check =
        .ok statement) :
    statement.declaredLabels = [] := by
  simp only [Direct.emitIncrement] at hemitted
  repeat' first
    | split at hemitted
    | simp_all
  all_goals
    simp only [Bind.bind, Except.bind, Functor.map,
      Except.map] at hemitted
    repeat' first
      | split at hemitted
      | simp_all
  all_goals
    subst statement
    rfl

/-- Reference-count decrement emission introduces no C labels. -/
theorem emitDecrement_declaredLabels
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {statement : Surface.Statement}
    (hemitted :
      Direct.emitDecrement context fvarId count check objects =
        .ok statement) :
    statement.declaredLabels = [] := by
  simp only [Direct.emitDecrement] at hemitted
  repeat' first
    | split at hemitted
    | simp_all
  all_goals
    simp only [Bind.bind, Except.bind, Functor.map,
      Except.map] at hemitted
    repeat' first
      | split at hemitted
      | simp_all
  all_goals
    subst statement
    rfl

/-- Scalar-field update emission introduces no C labels. -/
theorem emitScalarUpdate_declaredLabels
    {context : Direct.Context}
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {statement : Surface.Statement}
    (hemitted :
      Direct.emitScalarUpdate
          context objectId wordIndex offset valueId type =
        .ok statement) :
    statement.declaredLabels = [] := by
  simp only [Direct.emitScalarUpdate] at hemitted
  repeat' first
    | split at hemitted
    | simp_all
  all_goals
    simp only [Bind.bind, Except.bind, Functor.map,
      Except.map] at hemitted
    repeat' first
      | split at hemitted
      | simp_all
  all_goals
    subst statement
    rfl

/-- Parameter assignments generated before a jump introduce no labels. -/
theorem jumpAssignments_declaredLabels
    {assignments : List (Param .impure × Surface.Expr)}
    {statements : List Surface.Statement}
    (hemitted :
      assignments.mapM (fun assignment => do
        return Surface.Statement.assign
          (← Direct.parameterExpression assignment.1)
          assignment.2) =
        .ok statements) :
    Surface.Statements.declaredLabels statements = [] :=
  mapM_declaredLabels assignments (fun assignment statement h => by
    lowering_cases h with parameter
    subst h
    rfl) hemitted

mutual

  /--
  Switch-arm emission preserves the complete alternative label
  inventory.
  -/
  theorem emitSwitchArms_declaredLabels
      {context : Direct.Context}
      {replaceFinal : Bool}
      {alternatives : List (Alt .impure)}
      {arms : List (Option Nat × List Surface.Statement)}
      (hemitted :
        Direct.emitSwitchArms context replaceFinal alternatives =
          .ok arms) :
      Surface.Arms.declaredLabels arms =
        Alternatives.emittedLabels context alternatives := by
    match alternatives with
    | [] =>
        simp only [Direct.emitSwitchArms] at hemitted
        injection hemitted with hequal
        subst arms
        simp [Surface.Arms.declaredLabels,
          Alternatives.emittedLabels]
    | .ctorAlt info code :: alternatives =>
        obtain ⟨body, rest, hbody, hrest, rfl⟩ := Direct.emitSwitchArms_ctorAlt_ok hemitted
        simp [Surface.Arms.declaredLabels, Surface.Statements.declaredLabels,
          Alternatives.emittedLabels, emitCode_declaredLabels hbody,
          emitSwitchArms_declaredLabels hrest]
    | .default code :: alternatives =>
        obtain ⟨body, rest, hbody, hrest, rfl⟩ := Direct.emitSwitchArms_default_ok hemitted
        simp [Surface.Arms.declaredLabels, Surface.Statements.declaredLabels,
          Alternatives.emittedLabels, emitCode_declaredLabels hbody,
          emitSwitchArms_declaredLabels hrest]

  termination_by
    6 * sizeOf alternatives + 1
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  The selected conditional-or-switch representation preserves exactly the
  labels of its alternatives.
  -/
  theorem emitCaseAlternatives_declaredLabels
      {context : Direct.Context}
      {tag : Surface.Expr}
      {alternatives : List (Alt .impure)}
      {statement : Surface.Statement}
      (hemitted :
        Direct.emitCaseAlternatives context tag alternatives =
          .ok statement) :
      statement.declaredLabels =
        Alternatives.emittedLabels context alternatives := by
    have switchCase
        (hswitch :
          (do
            let arms ←
              Direct.emitSwitchArms context
                (Direct.switchReplacesFinal alternatives)
                alternatives
            return Surface.Statement.switch tag arms) =
            .ok statement) :
        statement.declaredLabels =
          Alternatives.emittedLabels context alternatives := by
      lowering_cases hswitch with arms
      subst hswitch
      simpa [Surface.Statement.declaredLabels] using emitSwitchArms_declaredLabels harms
    match alternatives with
    | []
    | [.ctorAlt _ _]
    | [.default _]
    | .default _ :: _ :: []
    | _ :: _ :: _ :: _ =>
        exact switchCase
          (by simpa only [Direct.emitCaseAlternatives] using hemitted)
    | .ctorAlt info thenCode :: .ctorAlt _ elseCode :: []
    | .ctorAlt info thenCode :: .default elseCode :: [] =>
        lowering_cases hemitted [Direct.emitCaseAlternatives] with thenBranch elseBranch literal
        subst hemitted
        have hthenLabels :=
          emitCode_declaredLabels hthenBranch
        have helseLabels :=
          emitCode_declaredLabels helseBranch
        simp [Surface.Statement.declaredLabels,
          Alternatives.emittedLabels, hthenLabels,
          helseLabels]

  termination_by
    6 * sizeOf alternatives + 2
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- Case emission preserves the alternative label inventory. -/
  theorem emitCases_declaredLabels
      {context : Direct.Context}
      {cases : Cases .impure}
      {statement : Surface.Statement}
      (hemitted :
        Direct.emitCases context cases = .ok statement) :
      statement.declaredLabels =
        match cases with
        | .mk _ _ _ ⟨alternatives⟩ =>
            Alternatives.emittedLabels context alternatives := by
    match cases with
    | .mk typeName resultType discriminant ⟨alternatives⟩ =>
        lowering_cases hemitted [Direct.emitCases] with tag
        exact emitCaseAlternatives_declaredLabels hemitted

  termination_by
    6 * sizeOf cases + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  Basic-block emission declares exactly the labels contributed by
  case bodies reached in that executable block.
  -/
  theorem emitBasicBlock_declaredLabels
      {context : Direct.Context}
      {code : Code .impure}
      {statements : List Surface.Statement}
      (hemitted :
        Direct.emitBasicBlock context code = .ok statements) :
      Surface.Statements.declaredLabels statements =
        Code.basicBlockLabels context code := by
    match code with
    | .let declaration next =>
        cases htail :
            Direct.isTailCall context (.let declaration next) with
        | true =>
            lowering_cases hemitted [Direct.emitBasicBlock, htail]
            simpa [Code.basicBlockLabels, htail] using
              emitTailCall_declaredLabels hemitted
        | false =>
            lowering_cases hemitted [Direct.emitBasicBlock, htail] with letStatements nextStatements
            subst hemitted
            rw [surfaceDeclaredLabels_append, emitLet_declaredLabels hletStatements,
              emitBasicBlock_declaredLabels hnextStatements]
            simp [Code.basicBlockLabels, htail]
    | .fun declaration next purity =>
        cases purity
    | .jp declaration next =>
        have hnext :
            Direct.emitBasicBlock context next = .ok statements := by
          simpa only [Direct.emitBasicBlock] using hemitted
        simpa only [Code.basicBlockLabels] using
          emitBasicBlock_declaredLabels hnext
    | .inc fvarId count check persistent next purity =>
        cases persistent with
        | true =>
            have hnext :
                Direct.emitBasicBlock context next =
                  .ok statements := by
              simpa only [Direct.emitBasicBlock, ite_true] using
                hemitted
            simpa only [Code.basicBlockLabels] using
              emitBasicBlock_declaredLabels hnext
        | false =>
            lowering_cases hemitted [Direct.emitBasicBlock] with increment nextStatements
            subst hemitted
            simp [Surface.Statements.declaredLabels, emitIncrement_declaredLabels hincrement,
              emitBasicBlock_declaredLabels hnextStatements, Code.basicBlockLabels]
    | .dec fvarId count check persistent objects next purity =>
        cases persistent with
        | true =>
            have hnext :
                Direct.emitBasicBlock context next =
                  .ok statements := by
              simpa only [Direct.emitBasicBlock, ite_true] using
                hemitted
            simpa only [Code.basicBlockLabels] using
              emitBasicBlock_declaredLabels hnext
        | false =>
            lowering_cases hemitted [Direct.emitBasicBlock] with decrement nextStatements
            subst hemitted
            simp [Surface.Statements.declaredLabels, emitDecrement_declaredLabels hdecrement,
              emitBasicBlock_declaredLabels hnextStatements, Code.basicBlockLabels]
    | .del fvarId next purity =>
        lowering_cases hemitted [Direct.emitBasicBlock] with _ nextStatements
        subst hemitted
        have hnextLabels := emitBasicBlock_declaredLabels hnextStatements
        simp [Surface.Statements.declaredLabels, Surface.Statement.declaredLabels, hnextLabels, Code.basicBlockLabels]
    | .setTag fvarId tag next purity =>
        lowering_cases hemitted [Direct.emitBasicBlock] with _ _ nextStatements
        subst hemitted
        have hnextLabels := emitBasicBlock_declaredLabels hnextStatements
        simp [Surface.Statements.declaredLabels, Surface.Statement.declaredLabels, hnextLabels, Code.basicBlockLabels]
    | .oset _ _ _ _ _
    | .uset _ _ _ _ _ =>
        lowering_cases hemitted [Direct.emitBasicBlock] with _ _ _ nextStatements
        subst hemitted
        have hnextLabels := emitBasicBlock_declaredLabels hnextStatements
        simp [Surface.Statements.declaredLabels, Surface.Statement.declaredLabels, hnextLabels, Code.basicBlockLabels]
    | .sset objectId wordIndex offset valueId type next purity =>
        lowering_cases hemitted [Direct.emitBasicBlock] with update nextStatements
        subst hemitted
        simp [Surface.Statements.declaredLabels, emitScalarUpdate_declaredLabels hupdate,
          emitBasicBlock_declaredLabels hnextStatements, Code.basicBlockLabels]
    | .cases (.mk typeName resultType discriminant
          ⟨alternatives⟩) =>
        lowering_cases hemitted [Direct.emitBasicBlock] with caseStatement
        subst hemitted
        simpa [Surface.Statements.declaredLabels,
          Code.basicBlockLabels] using emitCases_declaredLabels hcaseStatement
    | .return fvarId =>
        lowering_cases hemitted [Direct.emitBasicBlock] with _
        subst hemitted
        simp [Surface.Statements.declaredLabels,
          Surface.Statement.declaredLabels,
          Code.basicBlockLabels]
    | .jmp fvarId arguments =>
        obtain ⟨join, _, _, -, -, -, hassignments, rfl⟩ := Direct.emitBasicBlock_jmp_ok hemitted
        rw [surfaceDeclaredLabels_append, jumpAssignments_declaredLabels hassignments]
        simp [Surface.Statements.declaredLabels, Surface.Statement.declaredLabels,
          Code.basicBlockLabels]
    | .unreach type =>
        simp only [Direct.emitBasicBlock] at hemitted
        injection hemitted with hequal
        subst statements
        simp [Surface.Statements.declaredLabels,
          Surface.Statement.declaredLabels,
          Code.basicBlockLabels]

  termination_by
    6 * sizeOf code + 4
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  Join-point emission declares its binder label followed by the complete
  labels of the join body and continuation.
  -/
  theorem emitJoinPoints_declaredLabels
      {context : Direct.Context}
      {code : Code .impure}
      {statements : List Surface.Statement}
      (hemitted :
        Direct.emitJoinPoints context code = .ok statements) :
      Surface.Statements.declaredLabels statements =
        Code.joinPointLabels context code := by
    match code with
    | .jp (.mk type name params value bodyCode) next =>
        lowering_cases hemitted [Direct.emitJoinPoints] with body rest
        subst hemitted
        simp [Surface.Statements.declaredLabels, Surface.Statement.declaredLabels,
          Code.joinPointLabels, emitCode_declaredLabels hbody, emitJoinPoints_declaredLabels hrest]
    | .let _ next
    | .oset _ _ _ next _
    | .uset _ _ _ next _
    | .sset _ _ _ _ _ next _
    | .setTag _ _ next _
    | .inc _ _ _ _ next _
    | .dec _ _ _ _ _ next _
    | .del _ next _ =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa only [Code.joinPointLabels] using
          emitJoinPoints_declaredLabels hnext
    | .fun declaration next purity =>
        cases purity
    | .jmp _ _
    | .cases _
    | .return _
    | .unreach _ =>
        simp only [Direct.emitJoinPoints] at hemitted
        injection hemitted with hequal
        subst statements
        simp [Surface.Statements.declaredLabels,
          Code.joinPointLabels]

  termination_by
    6 * sizeOf code + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  Full code emission declares exactly the source-order inventory
  selected by the emitter.
  -/
  theorem emitCode_declaredLabels
      {context : Direct.Context}
      {code : Code .impure}
      {statement : Surface.Statement}
      (hemitted :
        Direct.emitCode context code = .ok statement) :
      statement.declaredLabels =
        Code.emittedLabels context code := by
    lowering_cases hemitted [Direct.emitCode] with declarations basic joins
    subst hemitted
    simp [Surface.Statement.declaredLabels, surfaceDeclaredLabels_append,
      declareVariables_declaredLabels hdeclarations, emitBasicBlock_declaredLabels hbasic,
      emitJoinPoints_declaredLabels hjoins, Code.emittedLabels]

  termination_by
    6 * sizeOf code + 5
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

end

end CertiLean.EmitC.GeneratedLabelReadiness

/-!
## Checked generated-label certificates

This module lifts the label inventory to the declarations
retained after Lean's internalization pass. Each code declaration
is checked in the same function-specific direct-emitter context installed by
`Direct.emitFunctionDefinition`.
-/

namespace CertiLean.EmitC.GeneratedLabelCertificate

open Lean
open Lean.Compiler.LCNF

/-- The exact direct-emitter context used for one function declaration. -/
def declarationContext
    (baseContext : Direct.Context)
    (declaration : Decl .impure) : Direct.Context :=
  FunctionContext.forDeclaration baseContext declaration

/--
Generated-label uniqueness for one internalized declaration. Extern
declarations emit no function body and therefore impose no label condition.
-/
def DeclarationLabelsUnique
    (baseContext : Direct.Context)
    (declaration : Decl .impure) : Prop :=
  match declaration.value with
  | .code code =>
      GeneratedLabelReadiness.Code.GeneratedLabelsUnique
        (declarationContext baseContext declaration) code
  | .extern _ =>
      True

/-- Generated-label uniqueness for every declaration in source order. -/
def DeclarationsLabelsUnique
    (baseContext : Direct.Context)
    (declarations : List (Decl .impure)) : Prop :=
  Every (DeclarationLabelsUnique baseContext) declarations

/-- Failure of the generated-label check: `repeatedGeneratedLabel` names a declaration whose generated labels are not
unique. -/
inductive CheckError where
  | repeatedGeneratedLabel (declaration : Name)

open GeneratedLabelReadiness in
/-- Retain the original label certificate, using a single structural walk
and the numeric uniqueness check when reduced by the kernel. -/
private def generatedLabelsUniqueDecidable (context : Direct.Context) (code : Code .impure) :
    Decidable (Code.GeneratedLabelsUnique context code) :=
  decidable_of_iff (distinct context code = true) (by
    rw [distinct_eq]
    simp only [distinctCompiled, decide_eq_true_eq, Code.GeneratedLabelsUnique])

/-- Check one exact internalized declaration and retain the kernel proof. -/
@[no_expose] def checkDeclaration
    (baseContext : Direct.Context)
    (declaration : Decl .impure) :
    Except CheckError
      (PLift (DeclarationLabelsUnique baseContext declaration)) := by
  cases hvalue : declaration.value with
  | extern extern =>
      exact .ok ⟨by
        simp [DeclarationLabelsUnique, hvalue]⟩
  | code code =>
      let context := declarationContext baseContext declaration
      letI := generatedLabelsUniqueDecidable context code
      if unique :
          GeneratedLabelReadiness.Code.GeneratedLabelsUnique
            context code then
        exact .ok ⟨by
          simpa [DeclarationLabelsUnique, hvalue, context] using unique⟩
      else
        exact .error (.repeatedGeneratedLabel declaration.name)

/-- Check the complete exact internalized declaration list. -/
def checkDeclarations
    (baseContext : Direct.Context) :
    (declarations : List (Decl .impure)) →
      Except CheckError
        (PLift
          (DeclarationsLabelsUnique baseContext declarations)) :=
  Readiness.checkEvery (checkDeclaration baseContext)

/--
Generated-label uniqueness for the exact declarations and base context passed
to function-section emission.
-/
def FunctionSectionLabelsUnique
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) : Prop :=
  DeclarationsLabelsUnique
    (resolved.context runtime)
    resolved.internalized.declarations.toList

/-- Produce the complete resolved-function-section label certificate. -/
def checkFunctionSection
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) :
    Except CheckError
      (PLift (FunctionSectionLabelsUnique resolved runtime)) :=
  checkDeclarations
    (resolved.context runtime)
    resolved.internalized.declarations.toList

/-- Select one declaration's proof from a complete section certificate. -/
theorem FunctionSectionLabelsUnique.declaration
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {declaration : Decl .impure}
    (unique :
      FunctionSectionLabelsUnique resolved runtime)
    (member :
      declaration ∈
        resolved.internalized.declarations.toList) :
    DeclarationLabelsUnique
      (resolved.context runtime) declaration :=
  CertiLean.Every.of_mem unique member

/--
Select the exact generated-label proof for one code declaration, in the same
per-function context used by emission.
-/
theorem FunctionSectionLabelsUnique.code
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {declaration : Decl .impure}
    {code : Code .impure}
    (unique :
      FunctionSectionLabelsUnique resolved runtime)
    (member :
      declaration ∈
        resolved.internalized.declarations.toList)
    (value : declaration.value = .code code) :
    GeneratedLabelReadiness.Code.GeneratedLabelsUnique
      (declarationContext (resolved.context runtime) declaration)
      code := by
  have declarationUnique := unique.declaration member
  simpa [DeclarationLabelsUnique, value] using declarationUnique

end CertiLean.EmitC.GeneratedLabelCertificate

/-!
## Freshness of reserved labels

Control-flow labels are generated exclusively from LCNF binder
names. This module proves, over the exact recursive label inventory used by
the emitter, that a reserved C label distinct from every generated binder
cannot occur in any nested case or join body.
-/

namespace CertiLean.EmitC.GeneratedLabelReadiness

open Lean
open Lean.Compiler.LCNF

mutual

  /--
  A reserved label distinct from every generated binder is absent from all
  labels emitted by a source-order list of case alternatives.
  -/
  theorem Alternatives.reserved_not_mem_emittedLabels
      (context : Direct.Context)
      (reserved : String)
      (reservedFresh :
        ∀ name, reserved ≠ Direct.binderName name) :
      ∀ alternatives : List (Alt .impure),
        reserved ∉ Alternatives.emittedLabels context alternatives
    | [] => by
        simp [Alternatives.emittedLabels]
    | .ctorAlt _ code :: alternatives
    | .default code :: alternatives => by
        simp only [Alternatives.emittedLabels, List.mem_append, not_or]
        exact
          ⟨Code.reserved_not_mem_emittedLabels
              context reserved reservedFresh code,
            Alternatives.reserved_not_mem_emittedLabels
              context reserved reservedFresh alternatives⟩

  termination_by alternatives =>
    6 * sizeOf alternatives + 1
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  A reserved label distinct from every generated binder is absent from the
  labels emitted in one executable basic block.
  -/
  theorem Code.reserved_not_mem_basicBlockLabels
      (context : Direct.Context)
      (reserved : String)
      (reservedFresh :
        ∀ name, reserved ≠ Direct.binderName name) :
      ∀ code : Code .impure,
        reserved ∉ Code.basicBlockLabels context code
    | .jp _ next => by
        simpa only [Code.basicBlockLabels] using
          Code.reserved_not_mem_basicBlockLabels
            context reserved reservedFresh next
    | code@(.let _ next) => by
        cases tail : Direct.isTailCall context code <;>
          simp [Code.basicBlockLabels,
            Code.reserved_not_mem_basicBlockLabels
              context reserved reservedFresh next]
    | .inc (k := next) ..
    | .dec (k := next) ..
    | .del (k := next) ..
    | .setTag (k := next) ..
    | .oset (k := next) ..
    | .uset (k := next) ..
    | .sset (k := next) .. => by
        simpa only [Code.basicBlockLabels] using
          Code.reserved_not_mem_basicBlockLabels
            context reserved reservedFresh next
    | .cases (.mk _ _ _ ⟨alternatives⟩) => by
        simpa only [Code.basicBlockLabels] using
          Alternatives.reserved_not_mem_emittedLabels
            context reserved reservedFresh alternatives
    | .return ..
    | .jmp ..
    | .unreach .. => by
        simp [Code.basicBlockLabels]

  termination_by code =>
    6 * sizeOf code + 4
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  A reserved label distinct from every generated binder is absent from the
  complete nested join-point suffix.
  -/
  theorem Code.reserved_not_mem_joinPointLabels
      (context : Direct.Context)
      (reserved : String)
      (reservedFresh :
        ∀ name, reserved ≠ Direct.binderName name) :
      ∀ code : Code .impure,
        reserved ∉ Code.joinPointLabels context code
    | .jp (.mk _ name _ _ bodyCode) next => by
        simp only [Code.joinPointLabels, List.mem_cons, List.mem_append,
          not_or]
        exact
          ⟨reservedFresh name,
            Code.reserved_not_mem_emittedLabels
              context reserved reservedFresh bodyCode,
            Code.reserved_not_mem_joinPointLabels
              context reserved reservedFresh next⟩
    | .let _ next
    | .inc (k := next) ..
    | .dec (k := next) ..
    | .del (k := next) ..
    | .setTag (k := next) ..
    | .oset (k := next) ..
    | .uset (k := next) ..
    | .sset (k := next) .. => by
        simpa only [Code.joinPointLabels] using
          Code.reserved_not_mem_joinPointLabels
            context reserved reservedFresh next
    | .cases ..
    | .return ..
    | .jmp ..
    | .unreach .. => by
        simp [Code.joinPointLabels]

  termination_by code =>
    6 * sizeOf code + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  A reserved label distinct from every generated binder is absent from the
  complete generated label inventory.
  -/
  theorem Code.reserved_not_mem_emittedLabels
      (context : Direct.Context)
      (reserved : String)
      (reservedFresh :
        ∀ name, reserved ≠ Direct.binderName name)
      (code : Code .impure) :
      reserved ∉ Code.emittedLabels context code := by
    simp only [Code.emittedLabels, List.mem_append, not_or]
    exact
      ⟨Code.reserved_not_mem_basicBlockLabels
          context reserved reservedFresh code,
        Code.reserved_not_mem_joinPointLabels
          context reserved reservedFresh code⟩

  termination_by
    6 * sizeOf code + 5
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

end

/-- The function-entry label is absent from generated code labels. -/
theorem Code.start_not_mem_emittedLabels
    (context : Direct.Context)
    (code : Code .impure) :
    "_start" ∉ Code.emittedLabels context code :=
  Code.reserved_not_mem_emittedLabels context "_start"
    (fun name => (Direct.binderName_ne_start name).symm) code

end CertiLean.EmitC.GeneratedLabelReadiness
