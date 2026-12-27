/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Quote.LCNF

/-!
# Compiling long lists of closed quotations

Lean's compiler puts constructor applications in let bindings. A list of
quoted declarations can produce too many bindings in one function, even
when each individual declaration is small. Each segment below builds a
prefix on an arbitrary tail. The thunk keeps the compiler from inlining
all the builders into the function that assembles the recording.

The kernel sees only applications of constructors after unfolding
`Thunk.get` and reducing the two lambdas. No append or traversal of the
tails is needed.
-/

@[expose] public section

namespace CertiLean.Tactic.Quote

open Lean

/-- Quote a list of closed expressions of `type : Type` in segments of
at most `width` entries. A width of zero selects singleton segments. -/
def mkSegmentedList (type : Expr) (xs : Array Expr) (width : Nat) : Expr := Id.run do
  let width := max width 1
  let list := mkApp (mkConst ``List [Level.zero]) type
  let cons := mkApp (mkConst ``List.cons [Level.zero]) type
  let prepend := Expr.forallE .anonymous list list .default
  let mut tail := mkApp (mkConst ``List.nil [Level.zero]) type
  for i in [0:(xs.size + width - 1) / width] do
    let stop := xs.size - i * width
    let group := xs.extract (stop - width) stop
    let body := group.foldr (fun x rest => mkApp2 cons x rest) (mkBVar 0)
    let build := mkLambda `tail .default list body
    let thunk := mkApp2 (mkConst ``Thunk.mk [Level.zero]) prepend
      (mkLambda .anonymous .default (mkConst ``Unit) build)
    tail := mkApp3 (mkConst ``Thunk.get [Level.zero]) prepend thunk tail
  return tail

end CertiLean.Tactic.Quote
