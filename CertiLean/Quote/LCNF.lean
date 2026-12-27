/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean.Compiler.LCNF.Basic

/-!
# Quoting impure LCNF

`quoteDecl` turns an impure LCNF declaration, as Lean's compiler stores it,
into a closed `Expr` that elaborates back to the same declaration. Each
function returns `Except String`; the error names the construct that cannot be
quoted (metavariables and metadata in types). Constructor proofs that a
constructor is impure-only are quoted as `rfl`.

`certilean_record` uses it to store what the compiler computed as a definition the
kernel can reduce.
-/

@[expose] public section

namespace CertiLean.Tactic.Quote

open Lean
open Lean.Compiler.LCNF

/-- Quotation either succeeds or names the construct it cannot quote. -/
abbrev QuoteM := Except String

/-- The list `[xs]` of elements of `type`. -/
def mkList (type : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) type x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) type)

/-- The array `#[xs]` of elements of `type`, as `List.toArray`. -/
def mkArray (type : Expr) (xs : Array Expr) : Expr :=
  mkApp2 (mkConst ``List.toArray [Level.zero]) type (mkList type xs.toList)

/-- `none` or `some x` at `type`. -/
def mkOption (type : Expr) : Option Expr → Expr
  | none => mkApp (mkConst ``Option.none [Level.zero]) type
  | some x => mkApp2 (mkConst ``Option.some [Level.zero]) type x

/-- The pair `(a, b)` at `α × β`. -/
def mkPair (α β a b : Expr) : Expr :=
  mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) α β a b

/-- The product type `α × β`. -/
def mkProd (α β : Expr) : Expr :=
  mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) α β

/-- The purity `impure`. -/
def impure : Expr := mkConst ``Purity.impure

/-- The purity proofs of impure-only constructors, `rfl`. -/
def impureRfl : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Purity) impure

/-- The constant `n` applied to the purity `impure`. -/
def atImpure (n : Name) : Expr := mkApp (mkConst n) impure

/-- Quote a universe level; metavariables are rejected. -/
partial def quoteLevel : Level → QuoteM Expr
  | .zero => pure (mkConst ``Level.zero)
  | .succ l => return mkApp (mkConst ``Level.succ) (← quoteLevel l)
  | .max a b => return mkApp2 (mkConst ``Level.max) (← quoteLevel a) (← quoteLevel b)
  | .imax a b => return mkApp2 (mkConst ``Level.imax) (← quoteLevel a) (← quoteLevel b)
  | .param n => return mkApp (mkConst ``Level.param) (toExpr n)
  | .mvar _ => throw "a universe metavariable"

/-- Quote a binder annotation. -/
def quoteBinderInfo : BinderInfo → Expr
  | .default => mkConst ``BinderInfo.default
  | .implicit => mkConst ``BinderInfo.implicit
  | .strictImplicit => mkConst ``BinderInfo.strictImplicit
  | .instImplicit => mkConst ``BinderInfo.instImplicit

/-- Quote an LCNF type; metavariables and metadata are rejected. -/
partial def quoteExpr : Expr → QuoteM Expr
  | .bvar i => return mkApp (mkConst ``Expr.bvar) (toExpr i)
  | .fvar fvarId => return mkApp (mkConst ``Expr.fvar) (toExpr fvarId)
  | .sort u => return mkApp (mkConst ``Expr.sort) (← quoteLevel u)
  | .const n us =>
      return mkApp2 (mkConst ``Expr.const) (toExpr n)
        (mkList (mkConst ``Level) (← us.mapM quoteLevel))
  | .app f a => return mkApp2 (mkConst ``Expr.app) (← quoteExpr f) (← quoteExpr a)
  | .lam n t b bi =>
      return mkApp4 (mkConst ``Expr.lam) (toExpr n) (← quoteExpr t) (← quoteExpr b)
        (quoteBinderInfo bi)
  | .forallE n t b bi =>
      return mkApp4 (mkConst ``Expr.forallE) (toExpr n) (← quoteExpr t)
        (← quoteExpr b) (quoteBinderInfo bi)
  | .letE n t v b nondep =>
      return mkApp5 (mkConst ``Expr.letE) (toExpr n) (← quoteExpr t) (← quoteExpr v)
        (← quoteExpr b) (toExpr nondep)
  | .lit l => return mkApp (mkConst ``Expr.lit) (toExpr l)
  | .proj s i e => return mkApp3 (mkConst ``Expr.proj) (toExpr s) (toExpr i) (← quoteExpr e)
  | .mvar _ => throw "a metavariable in an LCNF type"
  | .mdata _ _ => throw "metadata in an LCNF type"

/-- Quote an LCNF literal. -/
def quoteLitValue : LitValue → Expr
  | .nat v => mkApp (mkConst ``LitValue.nat) (toExpr v)
  | .str v => mkApp (mkConst ``LitValue.str) (toExpr v)
  | .uint8 v => mkApp (mkConst ``LitValue.uint8) (toExpr v)
  | .uint16 v => mkApp (mkConst ``LitValue.uint16) (toExpr v)
  | .uint32 v => mkApp (mkConst ``LitValue.uint32) (toExpr v)
  | .uint64 v => mkApp (mkConst ``LitValue.uint64) (toExpr v)
  | .usize v => mkApp (mkConst ``LitValue.usize) (toExpr v)

/-- Quote constructor information. -/
def quoteCtorInfo (c : CtorInfo) : Expr :=
  mkApp5 (mkConst ``CtorInfo.mk) (toExpr c.name) (toExpr c.cidx) (toExpr c.size)
    (toExpr c.usize) (toExpr c.ssize)

/-- Quote an impure parameter. -/
def quoteParam (p : Param .impure) : QuoteM Expr :=
  return mkApp5 (mkConst ``Param.mk) impure (toExpr p.fvarId) (toExpr p.binderName)
    (← quoteExpr p.type) (toExpr p.borrow)

/-- Quote an array of impure parameters. -/
def quoteParams (ps : Array (Param .impure)) : QuoteM Expr :=
  return mkArray (atImpure ``Param) (← ps.mapM quoteParam)

/-- Quote an impure argument. -/
def quoteArg : Arg .impure → QuoteM Expr
  | .erased => return atImpure ``Arg.erased
  | .fvar fvarId => return mkApp2 (mkConst ``Arg.fvar) impure (toExpr fvarId)
  | .type _ h => nomatch h

/-- Quote an array of impure arguments. -/
def quoteArgs (args : Array (Arg .impure)) : QuoteM Expr :=
  return mkArray (atImpure ``Arg) (← args.mapM quoteArg)

/-- Quote an impure `let` value. -/
def quoteLetValue : LetValue .impure → QuoteM Expr
  | .lit v => return mkApp2 (mkConst ``LetValue.lit) impure (quoteLitValue v)
  | .erased => return atImpure ``LetValue.erased
  | .fvar f args => return mkApp3 (mkConst ``LetValue.fvar) impure (toExpr f) (← quoteArgs args)
  | .ctor i args _ =>
      return mkApp4 (mkConst ``LetValue.ctor) impure (quoteCtorInfo i) (← quoteArgs args)
        impureRfl
  | .oproj i v _ => return mkApp4 (mkConst ``LetValue.oproj) impure (toExpr i) (toExpr v) impureRfl
  | .uproj i v _ => return mkApp4 (mkConst ``LetValue.uproj) impure (toExpr i) (toExpr v) impureRfl
  | .sproj n o v _ =>
      return mkApp5 (mkConst ``LetValue.sproj) impure (toExpr n) (toExpr o) (toExpr v) impureRfl
  | .fap f args _ =>
      return mkApp4 (mkConst ``LetValue.fap) impure (toExpr f) (← quoteArgs args) impureRfl
  | .pap f args _ =>
      return mkApp4 (mkConst ``LetValue.pap) impure (toExpr f) (← quoteArgs args) impureRfl
  | .reset n v _ => return mkApp4 (mkConst ``LetValue.reset) impure (toExpr n) (toExpr v) impureRfl
  | .reuse v i u args _ =>
      return mkApp6 (mkConst ``LetValue.reuse) impure (toExpr v) (quoteCtorInfo i) (toExpr u)
        (← quoteArgs args) impureRfl
  | .box ty v _ => return mkApp4 (mkConst ``LetValue.box) impure (← quoteExpr ty) (toExpr v) impureRfl
  | .unbox v _ => return mkApp3 (mkConst ``LetValue.unbox) impure (toExpr v) impureRfl
  | .isShared v _ => return mkApp3 (mkConst ``LetValue.isShared) impure (toExpr v) impureRfl
  | .proj _ _ _ h => nomatch h
  | .const _ _ _ h => nomatch h

/-- Quote an impure `let` declaration. -/
def quoteLetDecl (d : LetDecl .impure) : QuoteM Expr :=
  return mkApp5 (mkConst ``LetDecl.mk) impure (toExpr d.fvarId) (toExpr d.binderName)
    (← quoteExpr d.type) (← quoteLetValue d.value)

mutual

/-- Quote impure code. -/
partial def quoteCode : Code .impure → QuoteM Expr
  | .let d k => return mkApp3 (mkConst ``Code.let) impure (← quoteLetDecl d) (← quoteCode k)
  | .jp d k => return mkApp3 (mkConst ``Code.jp) impure (← quoteFunDecl d) (← quoteCode k)
  | .jmp f args => return mkApp3 (mkConst ``Code.jmp) impure (toExpr f) (← quoteArgs args)
  | .cases c => return mkApp2 (mkConst ``Code.cases) impure (← quoteCases c)
  | .return f => return mkApp2 (mkConst ``Code.return) impure (toExpr f)
  | .unreach ty => return mkApp2 (mkConst ``Code.unreach) impure (← quoteExpr ty)
  | .oset f i y k _ =>
      return mkApp6 (mkConst ``Code.oset) impure (toExpr f) (toExpr i) (← quoteArg y)
        (← quoteCode k) impureRfl
  | .uset f i y k _ =>
      return mkApp6 (mkConst ``Code.uset) impure (toExpr f) (toExpr i) (toExpr y)
        (← quoteCode k) impureRfl
  | .sset f i o y ty k _ =>
      return mkAppN (mkConst ``Code.sset) #[impure, toExpr f, toExpr i, toExpr o, toExpr y,
        ← quoteExpr ty, ← quoteCode k, impureRfl]
  | .setTag f c k _ =>
      return mkApp5 (mkConst ``Code.setTag) impure (toExpr f) (toExpr c) (← quoteCode k) impureRfl
  | .inc f n c p k _ =>
      return mkAppN (mkConst ``Code.inc) #[impure, toExpr f, toExpr n, toExpr c, toExpr p,
        ← quoteCode k, impureRfl]
  | .dec f n c p o k _ =>
      return mkAppN (mkConst ``Code.dec) #[impure, toExpr f, toExpr n, toExpr c, toExpr p,
        toExpr o, ← quoteCode k, impureRfl]
  | .del f k _ => return mkApp4 (mkConst ``Code.del) impure (toExpr f) (← quoteCode k) impureRfl
  | .fun _ _ h => nomatch h

/-- Quote an impure local function declaration. -/
partial def quoteFunDecl : FunDecl .impure → QuoteM Expr
  | .mk f n ps ty v =>
      return mkAppN (mkConst ``FunDecl.mk) #[impure, toExpr f, toExpr n, ← quoteParams ps,
        ← quoteExpr ty, ← quoteCode v]

/-- Quote an impure `cases`. -/
partial def quoteCases : Cases .impure → QuoteM Expr
  | .mk n ty d alts =>
      return mkAppN (mkConst ``Cases.mk) #[impure, toExpr n, ← quoteExpr ty, toExpr d,
        mkArray (atImpure ``Alt) (← alts.mapM quoteAlt)]

/-- Quote an impure `cases` alternative. -/
partial def quoteAlt : Alt .impure → QuoteM Expr
  | .ctorAlt i c _ => return mkApp4 (mkConst ``Alt.ctorAlt) impure (quoteCtorInfo i) (← quoteCode c) impureRfl
  | .default c => return mkApp2 (mkConst ``Alt.default) impure (← quoteCode c)
  | .alt _ _ _ h => nomatch h

end

/-- Quote one `@[extern]` entry. -/
def quoteExternEntry : ExternEntry → Expr
  | .adhoc b => mkApp (mkConst ``ExternEntry.adhoc) (toExpr b)
  | .inline b p => mkApp2 (mkConst ``ExternEntry.inline) (toExpr b) (toExpr p)
  | .standard b f => mkApp2 (mkConst ``ExternEntry.standard) (toExpr b) (toExpr f)
  | .opaque => mkConst ``ExternEntry.opaque

/-- Quote `@[extern]` data. -/
def quoteExternAttrData (d : ExternAttrData) : Expr :=
  mkApp (mkConst ``ExternAttrData.mk) (mkList (mkConst ``ExternEntry) (d.entries.map quoteExternEntry))

/-- Quote an inline attribute kind. -/
def quoteInline : Lean.Compiler.InlineAttributeKind → Expr
  | .inline => mkConst ``Lean.Compiler.InlineAttributeKind.inline
  | .noinline => mkConst ``Lean.Compiler.InlineAttributeKind.noinline
  | .macroInline => mkConst ``Lean.Compiler.InlineAttributeKind.macroInline
  | .inlineIfReduce => mkConst ``Lean.Compiler.InlineAttributeKind.inlineIfReduce
  | .alwaysInline => mkConst ``Lean.Compiler.InlineAttributeKind.alwaysInline

/-- Quote an impure signature. -/
def quoteSignature (s : Signature .impure) : QuoteM Expr :=
  return mkAppN (mkConst ``Signature.mk) #[impure, toExpr s.name, toExpr s.levelParams,
    ← quoteExpr s.type, ← quoteParams s.params, toExpr s.safe]

/-- Quote an impure declaration value. -/
def quoteDeclValue : DeclValue .impure → QuoteM Expr
  | .code c => return mkApp2 (mkConst ``DeclValue.code) impure (← quoteCode c)
  | .extern e => return mkApp2 (mkConst ``DeclValue.extern) impure (quoteExternAttrData e)

/-- Quote an impure declaration. -/
def quoteDecl (d : Decl .impure) : QuoteM Expr :=
  return mkAppN (mkConst ``Decl.mk) #[impure, ← quoteSignature d.toSignature,
    ← quoteDeclValue d.value, toExpr d.recursive,
    mkOption (mkConst ``Lean.Compiler.InlineAttributeKind) (d.inlineAttr?.map quoteInline)]

/--
`toExpr d` is `quoteDecl d`. When `d` cannot be quoted it is the constant
`CertiLean.Tactic.Quote.unquotableDecl`, which is not declared, so a term
built from it does not elaborate.
-/
instance : ToExpr (Decl .impure) where
  toExpr d := match quoteDecl d with
    | .ok e => e
    | .error _ => mkConst `CertiLean.Tactic.Quote.unquotableDecl
  toTypeExpr := mkApp (mkConst ``Decl) impure

end CertiLean.Tactic.Quote
