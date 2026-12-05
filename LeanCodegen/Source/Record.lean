/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean
import LeanCodegen.Tactic.Quote.LCNF

/-!
# Recording compiled code as kernel constants

`#record_impure f as g` reads the final impure LCNF that Lean's compiler stored for the local
declaration `f` (`getLocalImpureDecl?`) and adds `g : Decl .impure` whose value is that
declaration as a kernel term. The quoter is untrusted: the kernel checks the added definition,
and every theorem is about the recorded term itself. `#list_impure` lists the local impure
declarations, including the ones the compiler made (`_redArg`, `_boxed`).
-/

open Lean Meta Elab Command Compiler LCNF

namespace LeanCodegen.Source.Record

/-- Quotes a level. -/
partial def qLevel : Level → Except String Expr
  | .zero => pure (mkConst ``Level.zero)
  | .succ l => return mkApp (mkConst ``Level.succ) (← qLevel l)
  | .param n => pure (mkApp (mkConst ``Level.param) (toExpr n))
  | l => throw s!"unsupported level {l}"

/-- Quotes a list. -/
def qList (ty : Expr) (xs : List Expr) : Expr := xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

/-- Quotes a binder annotation. -/
def qBI : BinderInfo → Expr
  | .default => mkConst ``BinderInfo.default
  | .implicit => mkConst ``BinderInfo.implicit
  | .strictImplicit => mkConst ``BinderInfo.strictImplicit
  | .instImplicit => mkConst ``BinderInfo.instImplicit

/-- Quotes an LCNF type (no metavariables, free variables or projections). -/
partial def qExpr : Expr → Except String Expr
  | .bvar i => pure (mkApp (mkConst ``Expr.bvar) (mkNatLit i))
  | .const n ls => return mkApp2 (mkConst ``Expr.const) (toExpr n) (qList (mkConst ``Level) (← ls.mapM qLevel))
  | .app f a => return mkApp2 (mkConst ``Expr.app) (← qExpr f) (← qExpr a)
  | .sort l => return mkApp (mkConst ``Expr.sort) (← qLevel l)
  | .forallE n t b bi => return mkApp4 (mkConst ``Expr.forallE) (toExpr n) (← qExpr t) (← qExpr b) (qBI bi)
  | .lam n t b bi => return mkApp4 (mkConst ``Expr.lam) (toExpr n) (← qExpr t) (← qExpr b) (qBI bi)
  | .lit (.natVal k) => pure (mkApp (mkConst ``Expr.lit) (mkApp (mkConst ``Literal.natVal) (mkNatLit k)))
  | .lit (.strVal s) => pure (mkApp (mkConst ``Expr.lit) (mkApp (mkConst ``Literal.strVal) (toExpr s)))
  | e => throw s!"unsupported expr {e}"

/-- Quotes a free variable. -/
def qFVar (x : FVarId) : Expr := toExpr x

/-- Quotes a literal. -/
def qLit : LitValue → Except String Expr
  | .nat n => pure (mkApp (mkConst ``LitValue.nat) (mkNatLit n))
  | .str s => pure (mkApp (mkConst ``LitValue.str) (toExpr s))
  | .uint8 v => pure (mkApp (mkConst ``LitValue.uint8) (toExpr v))
  | .uint16 v => pure (mkApp (mkConst ``LitValue.uint16) (toExpr v))
  | .uint32 v => pure (mkApp (mkConst ``LitValue.uint32) (toExpr v))
  | .uint64 v => pure (mkApp (mkConst ``LitValue.uint64) (toExpr v))
  | .usize v => pure (mkApp (mkConst ``LitValue.usize) (toExpr v))

/-- Quotes an argument. -/
def qArg : Arg .impure → Except String Expr
  | .erased => pure (mkApp (mkConst ``Arg.erased) Tactic.Quote.impure)
  | .fvar x => pure (mkApp2 (mkConst ``Arg.fvar) Tactic.Quote.impure (qFVar x))

/-- Quotes an argument array. -/
def qArgs (as : Array (Arg .impure)) : Except String Expr := do
  return mkApp2 (mkConst ``List.toArray [0]) (mkApp (mkConst ``Arg) Tactic.Quote.impure) (qList (mkApp (mkConst ``Arg) Tactic.Quote.impure) (← as.toList.mapM qArg))

/-- Quotes constructor information. -/
def qCtorInfo (i : CtorInfo) : Expr :=
  mkApp5 (mkConst ``CtorInfo.mk) (toExpr i.name) (mkNatLit i.cidx) (mkNatLit i.size) (mkNatLit i.usize) (mkNatLit i.ssize)

/-- Quotes a `let` value. -/
def qLetValue : LetValue .impure → Except String Expr
  | .lit l => return mkApp2 (mkConst ``LetValue.lit) Tactic.Quote.impure (← qLit l)
  | .erased => pure (mkApp (mkConst ``LetValue.erased) Tactic.Quote.impure)
  | .fvar f as => return mkApp3 (mkConst ``LetValue.fvar) Tactic.Quote.impure (qFVar f) (← qArgs as)
  | .ctor i as => return mkApp4 (mkConst ``LetValue.ctor) Tactic.Quote.impure (qCtorInfo i) (← qArgs as) Tactic.Quote.impureRfl
  | .oproj i x => return mkApp4 (mkConst ``LetValue.oproj) Tactic.Quote.impure (mkNatLit i) (qFVar x) Tactic.Quote.impureRfl
  | .uproj i x => return mkApp4 (mkConst ``LetValue.uproj) Tactic.Quote.impure (mkNatLit i) (qFVar x) Tactic.Quote.impureRfl
  | .sproj i o x => return mkApp5 (mkConst ``LetValue.sproj) Tactic.Quote.impure (mkNatLit i) (mkNatLit o) (qFVar x) Tactic.Quote.impureRfl
  | .fap n as => return mkApp4 (mkConst ``LetValue.fap) Tactic.Quote.impure (toExpr n) (← qArgs as) Tactic.Quote.impureRfl
  | .pap n as => return mkApp4 (mkConst ``LetValue.pap) Tactic.Quote.impure (toExpr n) (← qArgs as) Tactic.Quote.impureRfl
  | .reset n x => return mkApp4 (mkConst ``LetValue.reset) Tactic.Quote.impure (mkNatLit n) (qFVar x) Tactic.Quote.impureRfl
  | .reuse x i u as => return mkApp6 (mkConst ``LetValue.reuse) Tactic.Quote.impure (qFVar x) (qCtorInfo i) (toExpr u) (← qArgs as) Tactic.Quote.impureRfl
  | .box ty x => return mkApp4 (mkConst ``LetValue.box) Tactic.Quote.impure (← qExpr ty) (qFVar x) Tactic.Quote.impureRfl
  | .unbox x => return mkApp3 (mkConst ``LetValue.unbox) Tactic.Quote.impure (qFVar x) Tactic.Quote.impureRfl
  | .isShared x => return mkApp3 (mkConst ``LetValue.isShared) Tactic.Quote.impure (qFVar x) Tactic.Quote.impureRfl

/-- Quotes a parameter. -/
def qParam (p : Param .impure) : Except String Expr := do
  return mkApp5 (mkConst ``Param.mk) Tactic.Quote.impure (qFVar p.fvarId) (toExpr p.binderName) (← qExpr p.type) (toExpr p.borrow)

/-- Quotes a parameter array. -/
def qParams (ps : Array (Param .impure)) : Except String Expr := do
  return mkApp2 (mkConst ``List.toArray [0]) (mkApp (mkConst ``Param) Tactic.Quote.impure) (qList (mkApp (mkConst ``Param) Tactic.Quote.impure) (← ps.toList.mapM qParam))

mutual
/-- Quotes impure code. -/
partial def qCode : Code .impure → Except String Expr
  | .let d k => do
      let qd := mkApp5 (mkConst ``LetDecl.mk) Tactic.Quote.impure (qFVar d.fvarId) (toExpr d.binderName) (← qExpr d.type) (← qLetValue d.value)
      return mkApp3 (mkConst ``Code.let) Tactic.Quote.impure qd (← qCode k)
  | .jp fd k => return mkApp3 (mkConst ``Code.jp) Tactic.Quote.impure (← qFunDecl fd) (← qCode k)
  | .jmp f as => return mkApp3 (mkConst ``Code.jmp) Tactic.Quote.impure (qFVar f) (← qArgs as)
  | .cases c => do
      let alts ← c.alts.toList.mapM qAlt
      let altTy := mkApp (mkConst ``Alt) Tactic.Quote.impure
      let qc := mkApp5 (mkConst ``Cases.mk) Tactic.Quote.impure (toExpr c.typeName) (← qExpr c.resultType) (qFVar c.discr)
        (mkApp2 (mkConst ``List.toArray [0]) altTy (qList altTy alts))
      return mkApp2 (mkConst ``Code.cases) Tactic.Quote.impure qc
  | .return x => return mkApp2 (mkConst ``Code.return) Tactic.Quote.impure (qFVar x)
  | .unreach ty => return mkApp2 (mkConst ``Code.unreach) Tactic.Quote.impure (← qExpr ty)
  | .oset x i a k => return mkApp6 (mkConst ``Code.oset) Tactic.Quote.impure (qFVar x) (mkNatLit i) (← qArg a) (← qCode k) Tactic.Quote.impureRfl
  | .uset x i y k => return mkApp6 (mkConst ``Code.uset) Tactic.Quote.impure (qFVar x) (mkNatLit i) (qFVar y) (← qCode k) Tactic.Quote.impureRfl
  | .sset x i o y ty k => return mkAppN (mkConst ``Code.sset) #[Tactic.Quote.impure, qFVar x, mkNatLit i, mkNatLit o, qFVar y, ← qExpr ty, ← qCode k, Tactic.Quote.impureRfl]
  | .setTag x t k => return mkApp5 (mkConst ``Code.setTag) Tactic.Quote.impure (qFVar x) (mkNatLit t) (← qCode k) Tactic.Quote.impureRfl
  | .inc x n c p k => return mkAppN (mkConst ``Code.inc) #[Tactic.Quote.impure, qFVar x, mkNatLit n, toExpr c, toExpr p, ← qCode k, Tactic.Quote.impureRfl]
  | .dec x n c p o k => return mkAppN (mkConst ``Code.dec) #[Tactic.Quote.impure, qFVar x, mkNatLit n, toExpr c, toExpr p, toExpr o, ← qCode k, Tactic.Quote.impureRfl]
  | .del x k => return mkApp4 (mkConst ``Code.del) Tactic.Quote.impure (qFVar x) (← qCode k) Tactic.Quote.impureRfl
  | .fun .. => throw "local fun in impure code"
/-- Quotes a join-point declaration. -/
partial def qFunDecl (fd : FunDecl .impure) : Except String Expr := do
  return mkApp6 (mkConst ``FunDecl.mk) Tactic.Quote.impure (qFVar fd.fvarId) (toExpr fd.binderName) (← qParams fd.params) (← qExpr fd.type) (← qCode fd.value)
/-- Quotes an alternative. -/
partial def qAlt : Alt .impure → Except String Expr
  | .ctorAlt i k => return mkApp4 (mkConst ``Alt.ctorAlt) Tactic.Quote.impure (qCtorInfo i) (← qCode k) Tactic.Quote.impureRfl
  | .default k => return mkApp2 (mkConst ``Alt.default) Tactic.Quote.impure (← qCode k)
end

/-- Quotes an inline attribute. -/
def qInline : Option InlineAttributeKind → Expr
  | none => mkApp (mkConst ``Option.none [0]) (mkConst ``InlineAttributeKind)
  | some k =>
    let c := match k with
      | .inline => ``InlineAttributeKind.inline
      | .noinline => ``InlineAttributeKind.noinline
      | .macroInline => ``InlineAttributeKind.macroInline
      | .inlineIfReduce => ``InlineAttributeKind.inlineIfReduce
      | .alwaysInline => ``InlineAttributeKind.alwaysInline
    mkApp2 (mkConst ``Option.some [0]) (mkConst ``InlineAttributeKind) (mkConst c)

/-- Quotes a declaration with code. -/
def qDecl (d : Decl .impure) : Except String Expr := do
  let .code c := d.value | throw s!"{d.name}: extern decl"
  let sig := mkApp5 (mkConst ``Signature.mk) Tactic.Quote.impure (toExpr d.name) (toExpr d.levelParams) (← qExpr d.type) (← qParams d.params) |> (mkApp · (toExpr d.safe))
  return mkApp4 (mkConst ``Decl.mk) Tactic.Quote.impure sig (mkApp2 (mkConst ``DeclValue.code) Tactic.Quote.impure (← qCode c)) (toExpr d.recursive)
    |> (mkApp · (qInline d.inlineAttr?))

/-- `#record_impure f as g` adds `g : Decl .impure`, the final impure LCNF that Lean compiled for
the local declaration `f`, as a kernel term. Both names are resolved in the current namespace. -/
elab "#record_impure " src:ident " as " dst:ident : command => do
  let ns ← getCurrNamespace
  let srcName := ns ++ src.getId
  let dstName := ns ++ dst.getId
  let some d ← liftCoreM <| getLocalImpureDecl? srcName
    | throwError "no local impure decl for {srcName}"
  match qDecl d with
  | .error e => throwError e
  | .ok v =>
    liftCoreM <| addDecl <| .defnDecl { name := dstName, levelParams := [], type := mkApp (mkConst ``Decl) Tactic.Quote.impure, value := v, hints := .abbrev, safety := .safe }
    -- without this, `simp [g]` fails: realizing the equation lemmas of `g` needs it
    liftCoreM <| enableRealizationsForConst dstName
    addDocStringCore dstName s!"The final impure LCNF that Lean compiled for `{srcName}`, recorded by `#record_impure`."

/-- List the local impure declarations, including compiler-generated ones. -/
elab "#list_impure" : command => do
  let env ← getEnv
  let s := Lean.Compiler.LCNF.impureExt.getState env
  let names := s.toList.map (·.1)
  logInfo m!"{names}"

end LeanCodegen.Source.Record
