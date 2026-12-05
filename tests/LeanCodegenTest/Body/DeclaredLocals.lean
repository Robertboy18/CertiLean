/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Locals.Declared

/-!
# The retired restrictions of the declared-local providers

`DeclaredJoinParameterLocals` (`Simulation/Lexical/History.lean`) and `DeclaredLetLocals`
(`Simulation/Locals/Declared.lean`) give a generated local for every join and let declaration on
the declaration-producing spine of the current code. Each is a function of a spine membership, so
its restriction to a continuation is one application of a spine constructor. Neither provider has
per-node restriction theorems or an `ofLowering` constructor: `DeclaredLocals` restricts and builds
both providers itself. Each `example` below is the unchanged statement of one retired theorem,
proved by the spine constructor of its node or by the field of `DeclaredLocals.ofLowering`.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.EmitC.SemanticBridge

namespace DeclaredJoinParameterLocals


/--
The statement of the retired `DeclaredJoinParameterLocals.ofLowering`,
proved by the `joinParameters` field of
`DeclaredLocals.ofLowering`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBody : LeanCodegen.CompCert.V318.Clight.Statement}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        initialState finalState clightBody) :
    DeclaredJoinParameterLocals directContext clightContext
      lowering.basicInitialState code :=
  (DeclaredLocals.ofLowering lowering).joinParameters

/--
The statement of the retired `DeclaredJoinParameterLocals.joinPointNext`,
proved by the spine constructor
`DeclaredJoinOnSpine.joinNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        loweringState (.jp declaration next)) :
    DeclaredJoinParameterLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact locals (.joinNext declaration next spine)

/--
The statement of the retired `DeclaredJoinParameterLocals.letNext`,
proved by the spine constructor
`DeclaredJoinOnSpine.letNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        loweringState (.let declaration next))
    (notTail :
      ¬Direct.isTailCall directContext (.let declaration next)) :
    DeclaredJoinParameterLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact locals (.letNext declaration next notTail spine)

/--
The statement of the retired `DeclaredJoinParameterLocals.usizeSetNext`,
proved by the spine constructor
`DeclaredJoinOnSpine.usizeSetNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {index : Nat}
    {valueId : FVarId}
    {next : Code .impure}
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        loweringState (.uset objectId index valueId next)) :
    DeclaredJoinParameterLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact locals (.usizeSetNext objectId index valueId next spine)

/--
The statement of the retired `DeclaredJoinParameterLocals.scalarSetNext`,
proved by the spine constructor
`DeclaredJoinOnSpine.scalarSetNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {wordIndex offset : Nat}
    {valueId : FVarId}
    {type : Expr}
    {next : Code .impure}
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        loweringState
        (.sset objectId wordIndex offset valueId type next)) :
    DeclaredJoinParameterLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact
    locals
      (.scalarSetNext objectId wordIndex offset valueId type next spine)

/--
The statement of the retired `DeclaredJoinParameterLocals.incrementNext`,
proved by the spine constructor
`DeclaredJoinOnSpine.incrementNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {next : Code .impure}
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        loweringState (.inc objectId count check persistent next)) :
    DeclaredJoinParameterLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact locals (.incrementNext objectId count check persistent next spine)

/--
The statement of the retired `DeclaredJoinParameterLocals.decrementNext`,
proved by the spine constructor
`DeclaredJoinOnSpine.decrementNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        loweringState
        (.dec objectId count check persistent objects next)) :
    DeclaredJoinParameterLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact
    locals
      (.decrementNext objectId count check persistent objects next spine)

end DeclaredJoinParameterLocals

namespace DeclaredLetLocals

/--
The statement of the retired `DeclaredLetLocals.ofLowering`,
proved by the `lets` field of `DeclaredLocals.ofLowering`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBody : LeanCodegen.CompCert.V318.Clight.Statement}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        initialState finalState clightBody) :
    DeclaredLetLocals directContext clightContext
      lowering.basicInitialState code :=
  (DeclaredLocals.ofLowering lowering).lets

/--
The statement of the retired `DeclaredLetLocals.letNext`,
proved by the spine constructor `DeclaredLetOnSpine.letNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (locals :
      DeclaredLetLocals directContext clightContext
        loweringState (.let declaration next))
    (notTail :
      ¬Direct.isTailCall directContext (.let declaration next)) :
    DeclaredLetLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact locals (.letNext declaration next notTail spine)

/--
The statement of the retired `DeclaredLetLocals.joinPointNext`,
proved by the spine constructor `DeclaredLetOnSpine.joinNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    (locals :
      DeclaredLetLocals directContext clightContext
        loweringState (.jp declaration next)) :
    DeclaredLetLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact locals (.joinNext declaration next spine)

/--
The statement of the retired `DeclaredLetLocals.usizeSetNext`,
proved by the spine constructor `DeclaredLetOnSpine.usizeSetNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {index : Nat}
    {valueId : FVarId}
    {next : Code .impure}
    (locals :
      DeclaredLetLocals directContext clightContext loweringState
        (.uset objectId index valueId next)) :
    DeclaredLetLocals directContext clightContext loweringState
      next := by
  intro target spine
  exact locals (.usizeSetNext objectId index valueId next spine)

/--
The statement of the retired `DeclaredLetLocals.scalarSetNext`,
proved by the spine constructor `DeclaredLetOnSpine.scalarSetNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {wordIndex offset : Nat}
    {valueId : FVarId}
    {type : Expr}
    {next : Code .impure}
    (locals :
      DeclaredLetLocals directContext clightContext loweringState
        (.sset objectId wordIndex offset valueId type next)) :
    DeclaredLetLocals directContext clightContext loweringState
      next := by
  intro target spine
  exact
    locals (.scalarSetNext objectId wordIndex offset valueId type next spine)

/--
The statement of the retired `DeclaredLetLocals.incrementNext`,
proved by the spine constructor `DeclaredLetOnSpine.incrementNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {next : Code .impure}
    (locals :
      DeclaredLetLocals directContext clightContext loweringState
        (.inc objectId count check persistent next)) :
    DeclaredLetLocals directContext clightContext loweringState
      next := by
  intro target spine
  exact locals (.incrementNext objectId count check persistent next spine)

/--
The statement of the retired `DeclaredLetLocals.decrementNext`,
proved by the spine constructor `DeclaredLetOnSpine.decrementNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    (locals :
      DeclaredLetLocals directContext clightContext loweringState
        (.dec objectId count check persistent objects next)) :
    DeclaredLetLocals directContext clightContext loweringState
      next := by
  intro target spine
  exact
    locals
      (.decrementNext objectId count check persistent objects next spine)

end DeclaredLetLocals

end LeanCodegen.EmitC.Simulation
