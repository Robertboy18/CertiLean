/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ForwardArithmetic
public import CertiLean.Tactic.Certify.Arithmetic
public import CertiLean.Tactic.Certify.Comparison
public import CertiLean.Tactic.Certify.NumericField

/-!
# Source proofs for calls on prepared natural numbers

The optimized declaration suggests the projected positions and operand
order. The proof checks the entire Clight caller and the actual operation
slice. An equation in the source telescope independently checks the
interpretation of both operands.
-/

public meta section

namespace CertiLean.Tactic.Certify.NaturalCall

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open Concrete.Runtime.Contract (NatComparison)
open CertiLean.Tactic.Header

/-- The last statement returns the result of this call. -/
inductive Operation
  | arithmetic (kind : NatArithClight.Kind)
  | comparison (test : NatComparison)

/-- The impure wrapper drops unused parameters and calls this worker
with the argument at the recorded source position. -/
structure Forward where
  worker : Name
  arity : Nat
  index : Nat

/-- Build the entire forwarding-call check, including the position of its
argument in the original parameter list. -/
def Forward.checks (w : Forward) (ns : Name) : TermElabM (Term × Term × Term × Term) := do
  let input := mkCIdent (ns ++ `input)
  let fn := mkCIdent (ns ++ `function)
  let a := Syntax.mkNumLit (toString w.arity)
  let pos := Syntax.mkNumLit (toString w.index)
  let slots ← `((⟨$a, [$pos], rfl, by decide +kernel, by decide +kernel⟩ : DirectCall.Slots 1))
  let layout ← `(((DirectCall.inspect $fn).get (by decide +kernel)))
  let ok ← `(⟨rfl, ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨rfl, rfl⟩, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩)
  return (input, layout, slots, ok)

/-- Zero, one or two projections from one input. If there are fewer than
two projections then the second operand is a natural literal. -/
private structure Site where
  arg : Nat
  fields : List Nat
  literal : Option Nat
  reverse : Bool
  operation : Operation

/-- Identify the two declarations of the call operands and ensure they are
used exactly as suggested. The C body is checked independently. -/
private def site? (d : Decl .impure) : Option Site := do
  let .code (.let first rest) := d.value | none
  let (object?, fields, literal, second, tail) ← match first.value with
    | .lit (.nat n) => pure (none, [], some n, first.fvarId, rest)
    | .oproj i src => do
      let .let other tail := rest | none
      match other.value with
      | .lit (.nat n) => pure (some src, [i], some n, other.fvarId, tail)
      | .oproj j src' =>
        guard (src == src' && i != j)
        pure (some src, [i, j], none, other.fvarId, tail)
      | _ => none
    | _ => none
  let .let call (.return out) := tail | none
  let .fap target #[.fvar x, .fvar y] := call.value | none
  guard (out == call.fvarId)
  let reverse := x == second
  guard (reverse || y == second)
  let operand := if reverse then y else x
  guard (object?.isNone || operand == first.fvarId)
  let arg ← d.params.findIdx? (·.fvarId == object?.getD operand)
  if let some (k, _) := Calls.natArithCall? tail then
    guard (Inline.NatArith.unrestricted k || (!reverse && literal.isSome))
    return ⟨arg, fields, literal, reverse, .arithmetic k⟩
  let test ← NatComparison.ofSource? target
  let .nat := test.domain | none
  return ⟨arg, fields, literal, reverse, .comparison test⟩

/-- Recover the arithmetic slice in the actual evaluated program. The
returned terms are the operation, internal helpers, slice and callee proof. -/
def select (ns : Name) (recording : Recording) (k : NatArithClight.Kind) :
    TermElabM (Term × Term × Term × Term) := do
  let name := ns ++ `total
  let input := mkCIdent (ns ++ `input)
  let inline ← Direct.inlineHelpers ns
  let config := if inline then Config.lp64InlineClosure else Config.lp64
  let .ok e := evaluate config recording | throwError "could not lower the arithmetic call"
  let nd ← elabClosed name (← `(($input).programCertificate.definitionNamesNodup))
  let some node ← Calls.natArithNode? e (mkConst (ns ++ `input)) nd inline k
    | throwError "no arithmetic slice"
  let unbox := LP64ClightContext.sourceIdentifier NatCompareClight.unboxName
  let internal := (Inline.NatArith.code k).internal.filter fun id => inline || id != unbox
  let helpers ← exprToSyntax (Calls.quote internal)
  let slice ← exprToSyntax node.slice
  let member ← exprToSyntax node.member
  let kind ← exprToSyntax (Calls.quoteKind k)
  return (kind, helpers, slice, member)

/-- Check the caller layout once for either kind of operation. The two
direct local assignments precede the final result local when a field
is projected. -/
private def checks (ns : Name) (recording : Recording) (q : Site) :
    TermElabM Expr := do
  let name := ns ++ `total
  let input := mkCIdent (ns ++ `input)
  let fn ← `(($input).function)
  let arg := Syntax.mkNumLit (toString q.arg)
  let indices ← exprToSyntax (toExpr q.fields)
  let reverse ← exprToSyntax (toExpr q.reverse)
  let caller ← `(((NaturalOperands.inspect $fn $arg $indices $reverse).get (by decide +kernel)))
  let (ready, second, initial, dst) ← if q.fields.isEmpty then
      pure (← `(True.intro), ← `(List.mem_append_right _ (.head _)), ← `(True.intro),
        ← `(List.mem_append_right _ (.tail _ (.head _))))
    else
      pure (← `(rfl), ← `(List.mem_append_right _ (.tail _ (.head _))),
        ← `(⟨List.mem_append_right _ (.head _), by decide +kernel⟩),
        ← `(List.mem_append_right _ (.tail _ (.tail _ (.head _)))))
  let checked ← `(⟨rfl, by decide +kernel, by decide +kernel, $ready,
    ⟨by decide +kernel, $second, by decide +kernel, by decide +kernel⟩, $initial,
    by decide +kernel, by decide +kernel⟩)
  match q.operation with
  | .arithmetic k =>
    let (kind, helpers, slice, member) ← select ns recording k
    let guard ← if Inline.NatArith.unrestricted k then `(Or.inl rfl) else `(Or.inr ⟨rfl, rfl⟩)
    elabClosed name (← `((⟨$checked, $slice, $member, by decide +kernel, $dst, $guard⟩ :
      NaturalOperands.Operation $input $caller $kind $helpers)))
  | .comparison c =>
    let ([⟨n, proof⟩], _) ← Comparison.select ns recording [c]
      | throwError "expected one comparison"
    let slice ← exprToSyntax proof
    let member ← exprToSyntax n.member
    let ce ← exprToSyntax (Calls.quoteComparison c)
    let ids ← exprToSyntax (Calls.quoteIdentifiers n.ids)
    elabClosed name (← `((⟨$checked, rfl, ⟨by decide +kernel, $dst, $slice, $member⟩⟩ :
      NaturalOperands.Comparison $input $caller $ce $ids)))

/-- Preserve erased parameters and check each projected slot at its source
type. The equation for a literal is discharged by kernel reduction. -/
private def add (spec : Name) (arity : Nat) (recording : Recording) (q : Site)
    (wrapper : Option Forward) :
    TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let source := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let ns := spec ++ `certified
  let checked ← checks (wrapper.elim ns fun w => ns ++ `callee ++ w.worker) recording q
  let forward ← wrapper.mapM fun w => do
    let (input, layout, slots, ok) ← w.checks ns
    let ready ← exprToSyntax checked
    match q.operation with
    | .comparison _ =>
      elabClosed name (← `(NaturalOperands.forward (i := $input) (outer := $layout)
        (s := $slots) $ready rfl rfl $ok))
    | .arithmetic _ =>
      elabClosed name (← `(fun {B : Type} =>
        NaturalOperands.forwardArithmetic (i := $input) (outer := $layout)
          (s := $slots) (B := B) $ready rfl rfl $ok))
  let proof ← forallTelescopeReducing (← inferType source) fun xs result => do
    unless xs.size == arity do throwError "parameter lists differ"
    let answer := mkAppN source xs
    let arg := xs[wrapper.elim q.arg (·.index)]!
    let type := mkConst ``Nat
    let field (i : Nat) := NumericFieldCall.field arg i type answer
    let a ← match q.fields with
      | [] => Direct.payload arg type
      | i :: _ => field i
    let b ← match q.literal, q.fields with
      | some n, _ => pure (mkRawNatLit n)
      | none, [_, j] => field j
      | _, _ => throwError "missing second operand"
    let value ← mkEqRefl b
    let applied ← match q.operation with
      | .arithmetic _ => do
        let (view, inj) ← Direct.resultView type answer
        if let some lemma := forward then
          pure (mkAppN lemma #[result, a, b, value, view, inj, answer])
        else mkAppM ``NaturalOperands.arithmetic #[checked, a, b, value, view, inj, answer]
      | .comparison _ => do
        unless ← isDefEq result (mkConst ``Bool) do throwError "expected a Boolean predicate"
        if let some lemma := forward then pure (mkAppN lemma #[a, b, value, answer])
        else mkAppM ``NaturalOperands.comparison #[checked, a, b, value, answer]
    mkLambdaFVars xs (← Direct.agree applied)
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The compiled operation on natural operands returns the Lean result of {spec}."

/-- Both the selected operand words and any arithmetic result can be MPZ
pointers. The source argument may supply both words in a single object. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified)
    (wrapper : Option Forward := none) : DecisionM Certified := do
  let some q := site? d | return result
  let input := if q.fields.isEmpty then TotalRepresentation.natural else .naturalField
  let output := match q.operation with
    | .arithmetic _ => TotalRepresentation.natural
    | .comparison _ => .scalar
  let (arity, arg) := wrapper.elim (d.params.size, q.arg) fun w => (w.arity, w.index)
  withObjectTotal spec result "naturalOperationTotal"
    { runtime := .chosen, inputs := Direct.inputScope arity [(arg, input)], output }
    (add spec arity recording q wrapper)

end CertiLean.Tactic.Certify.NaturalCall
