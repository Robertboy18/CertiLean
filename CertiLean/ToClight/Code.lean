/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.Names

/-!
# Checked lowering of emitted code blocks

Compiler certificates for the lowering of code, free of execution semantics.
`LoweringStateExtension` and `LoweringStateInventoryExtension` record what a
lowering-state transition preserves (local lookups and identifier agreement, and the
variable and string inventories); both are reflexive and transitive and hold for
statement and expression lowering.

`BasicBlockLoweringCertificate` and `CheckedBasicBlockLowering` hold the successful
emission and lowering of the basic block at one recursive entry, with transports after
an emitted prefix, a statement, a void call, a join point and persistent reference-count
operations. `EmittedCodeLowering` and `SingletonEmittedCodeLowering` decompose a lowered
`Direct.emitCode` result into its declaration prefix, basic block and nested joins.
`JoinTailLoweringCertificate` and `JoinPointLoweringDecomposition` describe the lowering
of join tails and decompose it at a `.jp` node. Finally, `LetPrefix` shows
that the statements emitted by `emitLet` preserve the enclosing local stack.
-/

/-!
## Lowering-state extension

Recursive control-flow selection may lower expressions and earlier C
statements before reaching the selected source body. These computations may
allocate temporaries or automatic locals, but they retain every local binding
that was already available and preserve agreement with the Clight identifier
table.

`LoweringStateExtension` packages exactly those two facts. It is deliberately
transitive so switch-arm prefixes, optimized conditions, and generated
declaration prefixes can be composed without exposing lowering-state
implementation details to the execution proof.
-/

namespace CertiLean.EmitC.Simulation

/--
The facts about a checked lowering-state transition needed by the recursive
entry invariant.
-/
structure LoweringStateExtension
    (context : ToClight.Context)
    (initialState finalState : ToClight.State) : Prop where
  preservesLocal :
    ∀ {name binding},
      ToClight.findLocal? name initialState.locals = some binding →
        ToClight.findLocal? name finalState.locals = some binding
  preservesSourceIdentifiers :
    initialState.SourceIdentifiersAgree context →
      finalState.SourceIdentifiersAgree context

/--
The generated-variable and string-table inventories retained across a checked
lowering-state transition.

This is kept separate from `LoweringStateExtension`: recursive semantic entry
transport needs local lookup and identifier agreement, whereas generated-code
occurrence transport needs the two inventories published by the enclosing
Clight function.
-/
structure LoweringStateInventoryExtension
    (initialState finalState : ToClight.State) : Prop where
  preservesVariable :
    ∀ {item},
      item ∈ initialState.variables →
        item ∈ finalState.variables
  preservesStringEntry :
    ∀ {entry},
      entry ∈ initialState.stringTable.entries →
        entry ∈ finalState.stringTable.entries

namespace LoweringStateExtension

/-- A lowering state extends itself. -/
theorem refl
    (context : ToClight.Context)
    (state : ToClight.State) :
    LoweringStateExtension context state state where
  preservesLocal lookup := lookup
  preservesSourceIdentifiers agreement := agreement

/-- Compose two checked lowering-state extensions. -/
theorem trans
    {context : ToClight.Context}
    {initialState middleState finalState : ToClight.State}
    (first :
      LoweringStateExtension context initialState middleState)
    (second :
      LoweringStateExtension context middleState finalState) :
    LoweringStateExtension context initialState finalState where
  preservesLocal lookup :=
    second.preservesLocal (first.preservesLocal lookup)
  preservesSourceIdentifiers agreement :=
    second.preservesSourceIdentifiers
      (first.preservesSourceIdentifiers agreement)

/-- A successful statement-list lowering extends its input state. -/
theorem ofLowerStatements
    {context : ToClight.Context}
    {statements : List Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatements : List CompCert.V318.Clight.Statement}
    (lowering :
      (ToClight.lowerStatements context statements).run initialState =
        .ok (clightStatements, finalState)) :
    LoweringStateExtension context initialState finalState where
  preservesLocal := by
    intro name binding lookup
    exact
      ToClight.lowerStatements_preservesLocal context statements
        initialState clightStatements finalState name binding
        lowering lookup
  preservesSourceIdentifiers := by
    intro agreement
    exact
      ToClight.lowerStatements_preservesSourceIdentifiers context statements
        initialState clightStatements finalState agreement lowering

/-- A successful statement lowering extends its input state. -/
theorem ofLowerStatement
    {context : ToClight.Context}
    {statement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatement : CompCert.V318.Clight.Statement}
    (lowering :
      (ToClight.lowerStatement context statement).run initialState =
        .ok (clightStatement, finalState)) :
    LoweringStateExtension context initialState finalState where
  preservesLocal := by
    intro name binding lookup
    exact
      ToClight.lowerStatement_preservesLocal context statement
        initialState clightStatement finalState name binding
        lowering lookup
  preservesSourceIdentifiers := by
    intro agreement
    exact
      ToClight.lowerStatement_preservesSourceIdentifiers context statement
        initialState clightStatement finalState agreement lowering

/--
Expression lowering preserves the entire local stack and therefore extends
its input state.
-/
theorem ofLowerExpr
    {context : ToClight.Context}
    {expression : Surface.Expr}
    {initialState finalState : ToClight.State}
    {result : ToClight.LoweredExpr}
    (lowering :
      (ToClight.lowerExpr context expression).run initialState =
        .ok (result, finalState)) :
    LoweringStateExtension context initialState finalState where
  preservesLocal := by
    intro name binding lookup
    have localsEqual :=
      ToClight.lowerExpr_preservesLocals context expression
        initialState result finalState lowering
    rw [localsEqual]
    exact lookup
  preservesSourceIdentifiers := by
    intro agreement
    exact
      (ToClight.lowerExpr_preservesLocals context expression)
        |>.preservesSourceIdentifiers
        initialState result finalState agreement lowering

end LoweringStateExtension

namespace LoweringStateInventoryExtension

/-- A lowering state has the same generated inventories as itself. -/
theorem refl
    (state : ToClight.State) :
    LoweringStateInventoryExtension state state where
  preservesVariable member := member
  preservesStringEntry member := member

/-- Compose two generated-inventory extensions. -/
theorem trans
    {initialState middleState finalState : ToClight.State}
    (first :
      LoweringStateInventoryExtension initialState middleState)
    (second :
      LoweringStateInventoryExtension middleState finalState) :
    LoweringStateInventoryExtension initialState finalState where
  preservesVariable member :=
    second.preservesVariable (first.preservesVariable member)
  preservesStringEntry member :=
    second.preservesStringEntry (first.preservesStringEntry member)

/-- A successful statement-list lowering retains both generated inventories. -/
theorem ofLowerStatements
    {context : ToClight.Context}
    {statements : List Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatements : List CompCert.V318.Clight.Statement}
    (lowering :
      (ToClight.lowerStatements context statements).run initialState =
        .ok (clightStatements, finalState)) :
    LoweringStateInventoryExtension initialState finalState where
  preservesVariable member :=
    ToClight.lowerStatements_preservesVariable context statements
      initialState clightStatements finalState _ lowering member
  preservesStringEntry member :=
    (ToClight.lowerStatements_preservesRelation (relation := ToClight.StringRegistryExtension)
      context statements initialState clightStatements finalState
      lowering).entries _ member

/-- A successful statement lowering retains both generated inventories. -/
theorem ofLowerStatement
    {context : ToClight.Context}
    {statement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatement : CompCert.V318.Clight.Statement}
    (lowering :
      (ToClight.lowerStatement context statement).run initialState =
        .ok (clightStatement, finalState)) :
    LoweringStateInventoryExtension initialState finalState where
  preservesVariable member :=
    ToClight.lowerStatement_preservesVariable context statement
      initialState clightStatement finalState _ lowering member
  preservesStringEntry member :=
    (ToClight.lowerStatement_preservesRelation (relation := ToClight.StringRegistryExtension)
      context statement initialState clightStatement finalState
      lowering).entries _ member

end LoweringStateInventoryExtension

end CertiLean.EmitC.Simulation

/-!
## Checked lowering at recursive entries

Execution induction follows suffixes of the emitted basic block.
Successful emission alone does not determine that those suffixes lower at the
state selected by the target execution. This module retains the exact checked
lowering at each recursive entry and provides the two structural transports
needed by the induction:

* visible instructions split an already checked parent lowering after their
  exact emitted prefix;
* emitter-silent instructions reuse the unchanged lowering.

The certificate contains compiler evidence only. Runtime state and semantic
execution remain in the entry invariant.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318

/--
The computational witnesses for successful emission and Clight
lowering of the exact basic block at one recursive entry.
-/
structure BasicBlockLoweringCertificate
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialState : ToClight.State)
    (code : Code .impure) : Type where
  surfaceStatements : List Surface.Statement
  clightStatements : List Clight.Statement
  finalState : ToClight.State
  emission :
    Direct.emitBasicBlock directContext code =
      .ok surfaceStatements
  lowering :
    (ToClight.lowerStatements clightContext surfaceStatements).run
        initialState =
      .ok (clightStatements, finalState)

/--
Successful emission and Clight lowering of the exact basic block
at one recursive entry.

The certificate is hidden behind `Nonempty` so recursive entry relations remain
proof-irrelevant propositions while retaining all existential compiler
witnesses required by later transports.
-/
def CheckedBasicBlockLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialState : ToClight.State)
    (code : Code .impure) : Prop :=
  Nonempty
    (BasicBlockLoweringCertificate directContext clightContext initialState
      code)

namespace CheckedBasicBlockLowering

/-- Forget lowering while retaining successful emission. -/
theorem emissionReady
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {code : Code .impure}
    (checked :
      CheckedBasicBlockLowering directContext clightContext initialState
        code) :
    BasicBlockEmissionReady directContext code := by
  rcases checked with ⟨checked⟩
  exact BasicBlockEmissionReady.ofEmission checked.emission

/--
Recover the exact compiler-selected lowering and intermediate state for any
emitted prefix of a checked recursive block.
-/
theorem prefixLoweringExists
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {code : Code .impure}
    (checked :
      CheckedBasicBlockLowering directContext clightContext initialState
        code)
    {surfacePrefix childSurface : List Surface.Statement}
    (parentEmission :
      Direct.emitBasicBlock directContext code =
        .ok (surfacePrefix ++ childSurface)) :
    ∃ clightPrefix middleState,
      (ToClight.lowerStatements clightContext surfacePrefix).run
          initialState =
        .ok (clightPrefix, middleState) := by
  rcases checked with ⟨checked⟩
  have surfaceShape :
      checked.surfaceStatements = surfacePrefix ++ childSurface :=
    Except.ok.inj (checked.emission.symm.trans parentEmission)
  have parentLowering :
      (ToClight.lowerStatements clightContext
        (surfacePrefix ++ childSurface)).run initialState =
          .ok (checked.clightStatements, checked.finalState) := by
    simpa only [surfaceShape] using checked.lowering
  obtain
      ⟨clightPrefix, middleState, _clightChild, prefixLowering,
        _childLowering, _clightShape⟩ :=
    ToClight.lowerStatements_append_success parentLowering
  exact ⟨clightPrefix, middleState, prefixLowering⟩

/--
Recover the checked lowering of a recursive suffix from the checked parent
lowering and the exact lowering of its emitted prefix.
-/
theorem afterPrefix
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState middleState : ToClight.State}
    {code next : Code .impure}
    (checked :
      CheckedBasicBlockLowering directContext clightContext initialState
        code)
    {surfacePrefix childSurface : List Surface.Statement}
    {clightPrefix : List Clight.Statement}
    (parentEmission :
      Direct.emitBasicBlock directContext code =
        .ok (surfacePrefix ++ childSurface))
    (childEmission :
      Direct.emitBasicBlock directContext next =
        .ok childSurface)
    (prefixLowering :
      (ToClight.lowerStatements clightContext surfacePrefix).run
          initialState =
        .ok (clightPrefix, middleState)) :
    CheckedBasicBlockLowering directContext clightContext middleState next := by
  rcases checked with ⟨checked⟩
  have surfaceShape :
      checked.surfaceStatements = surfacePrefix ++ childSurface :=
    Except.ok.inj (checked.emission.symm.trans parentEmission)
  have parentLowering :
      (ToClight.lowerStatements clightContext
        (surfacePrefix ++ childSurface)).run initialState =
          .ok (checked.clightStatements, checked.finalState) := by
    simpa only [surfaceShape] using checked.lowering
  obtain
      ⟨actualPrefix, actualMiddle, childClight, actualPrefixLowering,
        childLowering, _clightShape⟩ :=
    ToClight.lowerStatements_append_success parentLowering
  have prefixOutputShape :
      (clightPrefix, middleState) = (actualPrefix, actualMiddle) :=
    Except.ok.inj (prefixLowering.symm.trans actualPrefixLowering)
  have middleShape : middleState = actualMiddle :=
    congrArg Prod.snd prefixOutputShape
  subst actualMiddle
  exact ⟨
    {
      surfaceStatements := childSurface
      clightStatements := childClight
      finalState := checked.finalState
      emission := childEmission
      lowering := childLowering
    }⟩

/-- Join declarations emit no basic-block prefix. -/
theorem joinPoint
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    (checked :
      CheckedBasicBlockLowering directContext clightContext initialState
        (.jp declaration next)) :
    CheckedBasicBlockLowering directContext clightContext initialState next := by
  rcases checked with ⟨checked⟩
  exact ⟨{
    surfaceStatements := checked.surfaceStatements
    clightStatements := checked.clightStatements
    finalState := checked.finalState
    emission := by
      simpa only [Direct.emitBasicBlock] using checked.emission
    lowering := checked.lowering
  }⟩

/-- Persistent increments are suppressed by the emitter. -/
theorem persistentIncrement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {objectId : Lean.FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    (checked :
      CheckedBasicBlockLowering directContext clightContext initialState
        (.inc objectId count check true next)) :
    CheckedBasicBlockLowering directContext clightContext initialState next := by
  rcases checked with ⟨checked⟩
  exact ⟨{
    surfaceStatements := checked.surfaceStatements
    clightStatements := checked.clightStatements
    finalState := checked.finalState
    emission := by
      simpa only [Direct.emitBasicBlock, ite_true] using checked.emission
    lowering := checked.lowering
  }⟩

/-- Persistent decrements are suppressed by the emitter. -/
theorem persistentDecrement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {objectId : Lean.FVarId}
    {count : Nat}
    {check : Bool}
    {knownObjects : Option Nat}
    {next : Code .impure}
    (checked :
      CheckedBasicBlockLowering directContext clightContext initialState
        (.dec objectId count check true knownObjects next)) :
    CheckedBasicBlockLowering directContext clightContext initialState next := by
  rcases checked with ⟨checked⟩
  exact ⟨{
    surfaceStatements := checked.surfaceStatements
    clightStatements := checked.clightStatements
    finalState := checked.finalState
    emission := by
      simpa only [Direct.emitBasicBlock, ite_true] using checked.emission
    lowering := checked.lowering
  }⟩

end CheckedBasicBlockLowering

end CertiLean.EmitC.Simulation

/-!
## Compiler decomposition of generated code

`Direct.emitCode` wraps one basic block in an automatic-local
declaration prefix and a nested-join suffix. This module inverts one
successful lowering of the actual generated code block and records those
three exact lowering fragments.

The certificate in this module contains compiler computations only. Semantic
execution and recursive-entry transport are layered on top in
`CodeLowering`.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

/--
The exact declaration, basic-block, and nested-join lowering recovered from a
successful lowering of one actual `Direct.emitCode` result.
-/
structure EmittedCodeLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (code : Code .impure)
    (surfaceBody : Surface.Statement)
    (initialState finalState : ToClight.State)
    (clightBody : Clight.Statement) : Type where
  surfaceDeclarations : List Surface.Statement
  surfaceBasic : List Surface.Statement
  surfaceJoins : List Surface.Statement
  clightDeclarations : List Clight.Statement
  clightBasic : List Clight.Statement
  clightJoins : List Clight.Statement
  basicInitialState : ToClight.State
  basicFinalState : ToClight.State
  joinsFinalState : ToClight.State
  bodyEmission :
    Direct.emitCode directContext code = .ok surfaceBody
  declarationsEmission :
    Direct.declareVariables directContext code =
      .ok surfaceDeclarations
  basicEmission :
    Direct.emitBasicBlock directContext code =
      .ok surfaceBasic
  joinsEmission :
    Direct.emitJoinPoints directContext code =
      .ok surfaceJoins
  bodyShape :
    surfaceBody =
      .codeBlock (surfaceDeclarations ++ surfaceBasic ++ surfaceJoins)
  declarationsLowering :
    (ToClight.lowerStatements clightContext surfaceDeclarations).run
        initialState =
      .ok (clightDeclarations, basicInitialState)
  basicLowering :
    (ToClight.lowerStatements clightContext surfaceBasic).run
        basicInitialState =
      .ok (clightBasic, basicFinalState)
  joinsLowering :
    (ToClight.lowerStatements clightContext surfaceJoins).run
        basicFinalState =
      .ok (clightJoins, joinsFinalState)
  clightBodyShape :
    clightBody =
      Clight.Statement.sourceSeq (clightBasic ++ clightJoins)
  finalStateShape :
    finalState = { joinsFinalState with locals := initialState.locals }

/--
The exact statement selected from singleton-list lowering of one generated
body, together with its declaration/basic-block/join decomposition.
-/
structure SingletonEmittedCodeLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (code : Code .impure)
    (surfaceBody : Surface.Statement)
    (initialState finalState : ToClight.State)
    (clightBodies : List Clight.Statement) : Type where
  clightBody : Clight.Statement
  bodies_eq : clightBodies = [clightBody]
  lowering :
    EmittedCodeLowering directContext clightContext code surfaceBody
      initialState finalState clightBody

namespace EmittedCodeLowering

/--
Every automatic variable accumulated before a generated body
remains present after its declaration prefix, basic block, and nested joins
have all lowered.
-/
theorem variableMember_finalState
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBody : Clight.Statement}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        initialState finalState clightBody)
    {item : Clight.Ident × Clight.CType}
    (member : item ∈ initialState.variables) :
    item ∈ finalState.variables := by
  rw [lowering.finalStateShape]
  apply
    ToClight.lowerStatements_preservesVariable clightContext
      lowering.surfaceJoins lowering.basicFinalState lowering.clightJoins
      lowering.joinsFinalState item lowering.joinsLowering
  apply
    ToClight.lowerStatements_preservesVariable clightContext
      lowering.surfaceBasic lowering.basicInitialState lowering.clightBasic
      lowering.basicFinalState item lowering.basicLowering
  exact
    ToClight.lowerStatements_preservesVariable clightContext
      lowering.surfaceDeclarations initialState lowering.clightDeclarations
      lowering.basicInitialState item lowering.declarationsLowering member

/--
Every string registered before a generated body remains present
after its declaration prefix, basic block, and nested joins have lowered.
-/
theorem stringEntryMember_finalState
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBody : Clight.Statement}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        initialState finalState clightBody)
    {entry : String × Clight.Ident}
    (member : entry ∈ initialState.stringTable.entries) :
    entry ∈ finalState.stringTable.entries := by
  rw [lowering.finalStateShape]
  apply
    (ToClight.lowerStatements_preservesRelation (relation := ToClight.StringRegistryExtension)
      clightContext lowering.surfaceJoins
      lowering.basicFinalState lowering.clightJoins
      lowering.joinsFinalState lowering.joinsLowering).entries entry
  apply
    (ToClight.lowerStatements_preservesRelation (relation := ToClight.StringRegistryExtension)
      clightContext lowering.surfaceBasic
      lowering.basicInitialState lowering.clightBasic
      lowering.basicFinalState lowering.basicLowering).entries entry
  exact
    (ToClight.lowerStatements_preservesRelation (relation := ToClight.StringRegistryExtension)
      clightContext lowering.surfaceDeclarations
      initialState lowering.clightDeclarations
      lowering.basicInitialState lowering.declarationsLowering).entries
        entry member

/--
Recover the exact checked lowering certificate for the generated body's
basic block.
-/
theorem checkedBasic
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBody : Clight.Statement}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        initialState finalState clightBody) :
    CheckedBasicBlockLowering directContext clightContext
      lowering.basicInitialState code :=
  ⟨{
    surfaceStatements := lowering.surfaceBasic
    clightStatements := lowering.clightBasic
    finalState := lowering.basicFinalState
    emission := lowering.basicEmission
    lowering := lowering.basicLowering
  }⟩

/--
Invert one successful statement lowering of an actual generated code body.
-/
theorem ofStatement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBody : Clight.Statement}
    (bodyEmission :
      Direct.emitCode directContext code = .ok surfaceBody)
    (bodyLowering :
      (ToClight.lowerStatement clightContext surfaceBody).run
          initialState =
        .ok (clightBody, finalState)) :
    Nonempty
      (EmittedCodeLowering directContext clightContext code surfaceBody
        initialState finalState clightBody) := by
  cases declarationsEmission :
      Direct.declareVariables directContext code with
  | error error =>
      simp only [Direct.emitCode, declarationsEmission, Bind.bind,
        Except.bind] at bodyEmission
      cases bodyEmission
  | ok surfaceDeclarations =>
      cases basicEmission :
          Direct.emitBasicBlock directContext code with
      | error error =>
          simp only [Direct.emitCode, declarationsEmission, basicEmission,
            Bind.bind, Except.bind] at bodyEmission
          cases bodyEmission
      | ok surfaceBasic =>
          cases joinsEmission :
              Direct.emitJoinPoints directContext code with
          | error error =>
              simp only [Direct.emitCode, declarationsEmission,
                basicEmission, joinsEmission, Bind.bind, Except.bind] at bodyEmission
              cases bodyEmission
          | ok surfaceJoins =>
              have bodyShape :
                  surfaceBody =
                    .codeBlock
                      (surfaceDeclarations ++ surfaceBasic ++ surfaceJoins) := by
                simp only [Direct.emitCode, declarationsEmission,
                  basicEmission, joinsEmission, Bind.bind, Pure.pure,
                  Except.bind, Except.pure] at bodyEmission
                exact (Except.ok.inj bodyEmission).symm
              have codeBlockLowering :
                  (ToClight.lowerStatement clightContext
                    (.codeBlock
                      (surfaceDeclarations ++ surfaceBasic ++
                        surfaceJoins))).run initialState =
                    .ok (clightBody, finalState) := by
                simpa only [bodyShape] using bodyLowering
              obtain
                  ⟨clightContents, contentsFinalState, contentsLowering,
                    clightBodyRaw, finalStateShape⟩ :=
                ToClight.lower_codeBlock_success codeBlockLowering
              obtain
                  ⟨clightDeclarations, basicInitialState, clightRemainder,
                    declarationsLowering, remainderLowering,
                    clightContentsShape⟩ :=
                ToClight.lowerStatements_append_success
                  (initial := surfaceDeclarations)
                  (remainder := surfaceBasic ++ surfaceJoins)
                  (by
                    simpa only [List.append_assoc] using
                      contentsLowering)
              obtain
                  ⟨clightBasic, basicFinalState, clightJoins,
                    basicLowering, joinsLowering,
                    clightRemainderShape⟩ :=
                ToClight.lowerStatements_append_success remainderLowering
              have declarationsErased :
                  Clight.Statement.sourceSeq clightDeclarations =
                    .skip :=
                lower_declareVariables_erased declarationsEmission
                  declarationsLowering
              have clightBodyShape :
                  clightBody =
                    Clight.Statement.sourceSeq
                      (clightBasic ++ clightJoins) := by
                rw [clightBodyRaw, clightContentsShape,
                  clightRemainderShape]
                exact
                  Clight.Statement.sourceSeq_append_of_left_skip
                    clightDeclarations (clightBasic ++ clightJoins)
                    declarationsErased
              exact
                ⟨{
                  surfaceDeclarations := surfaceDeclarations
                  surfaceBasic := surfaceBasic
                  surfaceJoins := surfaceJoins
                  clightDeclarations := clightDeclarations
                  clightBasic := clightBasic
                  clightJoins := clightJoins
                  basicInitialState := basicInitialState
                  basicFinalState := basicFinalState
                  joinsFinalState := contentsFinalState
                  bodyEmission := bodyEmission
                  declarationsEmission := declarationsEmission
                  basicEmission := basicEmission
                  joinsEmission := joinsEmission
                  bodyShape := bodyShape
                  declarationsLowering := declarationsLowering
                  basicLowering := basicLowering
                  joinsLowering := joinsLowering
                  clightBodyShape := clightBodyShape
                  finalStateShape := finalStateShape
                }⟩

/--
Singleton-list form used by switch arms, which lower each emitted body as a
one-element Surface-C statement list.
-/
theorem ofSingleton
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBodies : List Clight.Statement}
    (bodyEmission :
      Direct.emitCode directContext code = .ok surfaceBody)
    (bodyLowering :
      (ToClight.lowerStatements clightContext [surfaceBody]).run
          initialState =
        .ok (clightBodies, finalState)) :
    ∃ clightBody,
      clightBodies = [clightBody] ∧
        Nonempty
          (EmittedCodeLowering directContext clightContext code surfaceBody
            initialState finalState clightBody) := by
  obtain ⟨clightBody, statementLowering, bodiesShape⟩ :=
    ToClight.lowerStatements_singleton_success bodyLowering
  exact
    ⟨clightBody, bodiesShape,
      ofStatement bodyEmission statementLowering⟩

end EmittedCodeLowering

namespace SingletonEmittedCodeLowering

/--
Recover the exact singleton generated-body certificate from successful
emission and checked list lowering.
-/
theorem ofLowering
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBodies : List Clight.Statement}
    (bodyEmission :
      Direct.emitCode directContext code = .ok surfaceBody)
    (bodyLowering :
      (ToClight.lowerStatements clightContext [surfaceBody]).run
          initialState =
        .ok (clightBodies, finalState)) :
    Nonempty
      (SingletonEmittedCodeLowering directContext clightContext code
        surfaceBody initialState finalState clightBodies) := by
  obtain ⟨clightBody, bodies_eq, ⟨lowering⟩⟩ :=
    EmittedCodeLowering.ofSingleton bodyEmission bodyLowering
  exact ⟨{
    clightBody := clightBody
    bodies_eq := bodies_eq
    lowering := lowering
  }⟩

end SingletonEmittedCodeLowering

end CertiLean.EmitC.Simulation

/-!
## Checked lowering of join tails

`Direct.emitJoinPoints` emits the lexical join declarations that follow one
basic block. Their lowering state is independent of the recursive
basic-block entry state: crossing one join declaration lowers its complete
body before lowering the remaining sibling declarations.

This module retains that exact compiler computation and provides the
decomposition needed at an LCNF `.jp` node. No execution semantics appear
here.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

/--
Successful emission and checked Clight lowering of the exact join
tail belonging to one LCNF code value.
-/
structure JoinTailLoweringCertificate
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialState : ToClight.State)
    (code : Code .impure) : Type where
  surfaceStatements : List Surface.Statement
  clightStatements : List Clight.Statement
  finalState : ToClight.State
  emission :
    Direct.emitJoinPoints directContext code =
      .ok surfaceStatements
  lowering :
    (ToClight.lowerStatements clightContext surfaceStatements).run
        initialState =
      .ok (clightStatements, finalState)

namespace JoinTailLoweringCertificate

/-- Select the exact nested-join lowering from a complete emitted-code split. -/
def ofEmittedCode
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBody : Clight.Statement}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        initialState finalState clightBody) :
    JoinTailLoweringCertificate directContext clightContext
      lowering.basicFinalState code where
  surfaceStatements := lowering.surfaceJoins
  clightStatements := lowering.clightJoins
  finalState := lowering.joinsFinalState
  emission := lowering.joinsEmission
  lowering := lowering.joinsLowering

/--
Reuse an unchanged checked join tail for another code value with the same
exact `emitJoinPoints` output.
-/
def retarget
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {code next : Code .impure}
    (lowering :
      JoinTailLoweringCertificate directContext clightContext
        initialState code)
    (emission :
      Direct.emitJoinPoints directContext next =
        .ok lowering.surfaceStatements) :
    JoinTailLoweringCertificate directContext clightContext
      initialState next where
  surfaceStatements := lowering.surfaceStatements
  clightStatements := lowering.clightStatements
  finalState := lowering.finalState
  emission := emission
  lowering := lowering.lowering

end JoinTailLoweringCertificate

/--
The exact compiler split at one join declaration.

The label body is a complete singleton `emitCode` lowering. The remaining
sibling join tail starts at the lowering state reached after that body.
-/
structure JoinPointLoweringDecomposition
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialState : ToClight.State)
    (declaration : FunDecl .impure)
    (next : Code .impure)
    (lowering :
      JoinTailLoweringCertificate directContext clightContext
        initialState (.jp declaration next)) : Type where
  surfaceBody : Surface.Statement
  identifier : Clight.Ident
  bodyFinalState : ToClight.State
  bodyStatements : List Clight.Statement
  body :
    SingletonEmittedCodeLowering directContext clightContext
      declaration.value surfaceBody initialState bodyFinalState
      bodyStatements
  tail :
    JoinTailLoweringCertificate directContext clightContext
      bodyFinalState next
  finalState_eq :
    tail.finalState = lowering.finalState
  identifierResolution :
    clightContext.identifier
        (Direct.binderName declaration.binderName) =
      some identifier
  surfaceShape :
    lowering.surfaceStatements =
      Surface.Statement.label
          (Direct.binderName declaration.binderName) [surfaceBody] ::
        tail.surfaceStatements
  clightShape :
    lowering.clightStatements =
      Clight.Statement.label identifier
          (Clight.Statement.sourceSeq bodyStatements) ::
        tail.clightStatements

namespace JoinTailLoweringCertificate

/--
Invert the exact emitted and lowered join tail at an LCNF `.jp` declaration.
-/
theorem joinPoint
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    (lowering :
      JoinTailLoweringCertificate directContext clightContext
        initialState (.jp declaration next)) :
    Nonempty
      (JoinPointLoweringDecomposition directContext clightContext
        initialState declaration next lowering) := by
  obtain
      ⟨declarationType, declarationName, declarationParams,
        declarationValue, bodyCode⟩ :=
    declaration
  have joinEmission := lowering.emission
  simp only [Direct.emitJoinPoints] at joinEmission
  generalize bodyEmission :
      Direct.emitCode directContext bodyCode = bodyResult at joinEmission
  cases bodyResult with
  | error error =>
      simp only [Bind.bind, Except.bind] at joinEmission
      cases joinEmission
  | ok surfaceBody =>
      simp only [Bind.bind, Except.bind] at joinEmission
      generalize tailEmission :
          Direct.emitJoinPoints directContext next = tailResult
            at joinEmission
      cases tailResult with
      | error error =>
          simp at joinEmission
      | ok surfaceTail =>
          have surfaceShape :
              lowering.surfaceStatements =
                Surface.Statement.label
                    (Direct.binderName declarationName)
                    [surfaceBody] ::
                  surfaceTail := by
            simp only [Pure.pure, Except.pure] at joinEmission
            exact (Except.ok.inj joinEmission).symm
          have parentLowering :
              (ToClight.lowerStatements clightContext
                (Surface.Statement.label
                    (Direct.binderName declarationName)
                    [surfaceBody] ::
                  surfaceTail)).run initialState =
                .ok
                  (lowering.clightStatements,
                    lowering.finalState) := by
            simpa only [surfaceShape] using lowering.lowering
          obtain
              ⟨clightLabelList, bodyFinalState, clightTail,
                labelListLowering, tailLowering, clightShapeRaw⟩ :=
            ToClight.lowerStatements_append_success
              (initial :=
                [Surface.Statement.label
                  (Direct.binderName declarationName)
                  [surfaceBody]])
              (remainder := surfaceTail)
              (by simpa only [List.singleton_append] using parentLowering)
          obtain
              ⟨clightLabel, labelLowering, clightLabelListShape⟩ :=
            ToClight.lowerStatements_singleton_success labelListLowering
          obtain
              ⟨identifier, bodyStatements, identifierResolution,
                bodyLowering, clightLabelShape⟩ :=
            lower_label_resolution_success labelLowering
          rcases
              SingletonEmittedCodeLowering.ofLowering
                bodyEmission bodyLowering with
            ⟨bodyCertificate⟩
          let tailCertificate :
              JoinTailLoweringCertificate directContext clightContext
                bodyFinalState next := {
            surfaceStatements := surfaceTail
            clightStatements := clightTail
            finalState := lowering.finalState
            emission := tailEmission
            lowering := tailLowering
          }
          have clightShape :
              lowering.clightStatements =
                Clight.Statement.label identifier
                    (Clight.Statement.sourceSeq bodyStatements) ::
                  clightTail := by
            rw [clightShapeRaw, clightLabelListShape,
              List.singleton_append, clightLabelShape]
          exact
            ⟨{
              surfaceBody := surfaceBody
              identifier := identifier
              bodyFinalState := bodyFinalState
              bodyStatements := bodyStatements
              body := bodyCertificate
              tail := tailCertificate
              finalState_eq := rfl
              identifierResolution := identifierResolution
              surfaceShape := by
                simpa [tailCertificate, FunDecl.binderName] using surfaceShape
              clightShape := by
                simpa only [tailCertificate] using clightShape
            }⟩

end JoinTailLoweringCertificate

end CertiLean.EmitC.Simulation

/-!
## Local-stack preservation for emitted let prefixes

Ordinary lets emit statements at the current C block scope. Most
forms contain no declaration. Large closure applications are the one
exception: they emit an argument-array declaration inside a nested C block,
whose lowering restores the enclosing local stack.

This module records that exact generated shape and derives local-stack
preservation from successful `emitLet` and Surface-C-to-Clight lowering.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF

namespace LetPrefix

open OwnershipIncrementGeneratedNames

/--
A generated statement preserves the surrounding Surface-C local stack.

Declaration-free syntax is admitted directly. Nested blocks are admitted
regardless of their body because the checked lowerer restores the saved outer
stack. Conditionals compose preserving branches.
-/
inductive PreservesOuterLocalsStatement :
    Surface.Statement → Prop where
  | declarationFree
      {statement : Surface.Statement}
      (free : ToClight.DeclarationFreeStatement statement) :
      PreservesOuterLocalsStatement statement
  | block (body : List Surface.Statement) :
      PreservesOuterLocalsStatement (.block body)
  | codeBlock (body : List Surface.Statement) :
      PreservesOuterLocalsStatement (.codeBlock body)
  | ifThenElse
      (style : Surface.IfStyle)
      (condition : Surface.Expr)
      (thenBranch elseBranch : Surface.Statement)
      (thenPreserves : PreservesOuterLocalsStatement thenBranch)
      (elsePreserves : PreservesOuterLocalsStatement elseBranch) :
      PreservesOuterLocalsStatement
        (.ifThenElse style condition thenBranch elseBranch)

/--
A generated statement list preserves the surrounding Surface-C local stack: each of its statements
satisfies `PreservesOuterLocalsStatement`.
-/
inductive PreservesOuterLocalsStatements :
    List Surface.Statement → Prop where
  | nil :
      PreservesOuterLocalsStatements []
  | cons
      {statement : Surface.Statement}
      {statements : List Surface.Statement}
      (headPreserves : PreservesOuterLocalsStatement statement)
      (tailPreserves : PreservesOuterLocalsStatements statements) :
      PreservesOuterLocalsStatements (statement :: statements)

/-- Declaration-free statement lists preserve the outer local stack. -/
theorem PreservesOuterLocalsStatements.ofDeclarationFree
    {statements : List Surface.Statement}
    (free : ToClight.DeclarationFreeStatements statements) :
    PreservesOuterLocalsStatements statements :=
  match free with
  | .nil =>
      .nil
  | .cons headFree tailFree =>
      .cons (.declarationFree headFree) (.ofDeclarationFree tailFree)

/-- The syntactic certificate implies exact local-stack preservation. -/
theorem PreservesOuterLocalsStatement.lowering_preservesLocals
    {statement : Surface.Statement}
    (preserves : PreservesOuterLocalsStatement statement)
    (context : ToClight.Context) :
    ToClight.PreservesLocals
      (ToClight.lowerStatement context statement) := by
  induction preserves with
  | declarationFree free =>
      exact free.lowering_preservesLocals context
  | block body =>
      rw [ToClight.lowerStatement]
      exact ToClight.scoped_preservesLocals
        (ToClight.lowerStatements context body)
        CompCert.V318.Clight.Statement.sourceSeq
  | codeBlock body =>
      rw [ToClight.lowerStatement]
      exact ToClight.scoped_preservesLocals
        (ToClight.lowerStatements context body)
        CompCert.V318.Clight.Statement.sourceSeq
  | ifThenElse style condition thenBranch elseBranch
      thenPreserves elsePreserves
      thenInduction elseInduction =>
      rw [ToClight.lowerStatement]
      exact
        (ToClight.lowerExpr_preservesLocals context condition).bind fun _ =>
          thenInduction.bind fun _ =>
            elseInduction.bind fun _ => by
              cases thenBranch <;> cases elseBranch <;>
                exact ToClight.PreservesLocals.pure _

/-- Statement-list certificates compose exact local-stack preservation. -/
theorem PreservesOuterLocalsStatements.lowering_preservesLocals
    {statements : List Surface.Statement}
    (preserves : PreservesOuterLocalsStatements statements)
    (context : ToClight.Context) :
    ToClight.PreservesLocals
      (ToClight.lowerStatements context statements) := by
  induction preserves with
  | nil =>
      rw [ToClight.lowerStatements]
      exact ToClight.PreservesLocals.pure _
  | cons headPreserves tailPreserves tailInduction =>
      rw [ToClight.lowerStatements]
      exact
        (headPreserves.lowering_preservesLocals context).bind fun _ =>
        tailInduction.bind fun _ =>
          ToClight.PreservesLocals.pure _

/--
Every successful ordinary-let emission preserves the surrounding C local
stack. The large closure-application array is scoped inside a nested block.
-/
theorem emitLet_preservesOuterLocals
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {statements : List Surface.Statement}
    (emitted :
      Direct.emitLet context declaration = .ok statements) :
    PreservesOuterLocalsStatements statements := by
  simp only [Direct.emitLet] at emitted
  repeat' first
    | split at emitted
    | simp_all [Direct.emitFullApplication, EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq,
        Direct.emitPartialApplication,
        Direct.emitClosureApplication,
        Direct.emitLiteral, Direct.assignment]
  all_goals
    simp only [Bind.bind, Except.bind, Functor.map, Except.map] at emitted
    repeat' first
      | split at emitted
      | simp_all
  all_goals
    subst statements
    first
    | exact .cons (.declarationFree (.assign _ _)) .nil
    | exact .cons (.declarationFree (.assign _ _))
        (PreservesOuterLocalsStatements.ofDeclarationFree
          (ctorSetStatements_declarationFree (by assumption)))
    | exact .cons (.declarationFree (.assign _ _))
        (PreservesOuterLocalsStatements.ofDeclarationFree
          (closureSetStatements_declarationFree (by assumption)))
    | exact .cons
        (.ifThenElse _ _ _ _
          (.block _)
          (.block _))
        .nil
    | have tailPreserves :=
        PreservesOuterLocalsStatements.ofDeclarationFree
          (ctorSetStatements_declarationFree (by assumption))
      exact .cons
        (.ifThenElse _ _ _ _
          (.block _)
          (.block _))
        tailPreserves
    | exact .cons (.block _) .nil

/-- Checked lowering of an exact emitted let prefix preserves locals. -/
theorem emitLet_lowering_preservesLocals
    {directContext : Direct.Context}
    {declaration : LetDecl .impure}
    {surfaceStatements : List Surface.Statement}
    (clightContext : ToClight.Context)
    (emitted :
      Direct.emitLet directContext declaration =
        .ok surfaceStatements) :
    ToClight.PreservesLocals
      (ToClight.lowerStatements clightContext surfaceStatements) :=
  (emitLet_preservesOuterLocals emitted).lowering_preservesLocals
    clightContext

/-- Successful exact emitted-prefix lowering retains the initial locals. -/
theorem emitLet_lowering_locals_eq
    {directContext : Direct.Context}
    {declaration : LetDecl .impure}
    {surfaceStatements : List Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatements : List CompCert.V318.Clight.Statement}
    (clightContext : ToClight.Context)
    (emitted :
      Direct.emitLet directContext declaration =
        .ok surfaceStatements)
    (lowered :
      (ToClight.lowerStatements clightContext surfaceStatements).run
          initialState =
        .ok (clightStatements, finalState)) :
    finalState.locals = initialState.locals :=
  emitLet_lowering_preservesLocals clightContext emitted
    initialState clightStatements finalState lowered

end LetPrefix

end CertiLean.EmitC.Simulation
