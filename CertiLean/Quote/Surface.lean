/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Surface
public import Lean.Elab.Deriving.ToExpr
public import Lean.ToExpr

/-! # Quotation of the Surface C syntax emitted by the compiler model -/

@[expose] public section

namespace CertiLean.Tactic.Quote

open Lean CertiLean.EmitC

deriving instance ToExpr for CertiLean.CompCert.V318.Clight.Signedness
deriving instance ToExpr for Surface.CType
deriving instance ToExpr for Surface.IntegerSuffix
deriving instance ToExpr for Surface.UnaryOperation
deriving instance ToExpr for Surface.BinaryOperation
deriving instance ToExpr for Surface.Expr
deriving instance ToExpr for Surface.ListLayout
deriving instance ToExpr for Surface.Initializer
deriving instance ToExpr for Surface.StorageClass
deriving instance ToExpr for Surface.IfStyle
deriving instance ToExpr for Surface.Statement
deriving instance ToExpr for Surface.Parameter
deriving instance ToExpr for Surface.EmptyParameterStyle
deriving instance ToExpr for Surface.HeaderFunction
deriving instance ToExpr for Surface.Linkage
deriving instance ToExpr for Surface.FunctionDeclaration
deriving instance ToExpr for Surface.FunctionDefinition
deriving instance ToExpr for Surface.GlobalDefinition
deriving instance ToExpr for Surface.ExternalItem
deriving instance ToExpr for Surface.TranslationUnit

end CertiLean.Tactic.Quote
