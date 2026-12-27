/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.ArrayPersistent.Boxed
public import CertiLean.Tactic.Certify.ArrayPersistent.Forwarded
public import CertiLean.Tactic.Certify.Initializer

/-! # Closing a reader whose initializer forwards a record containing a replicated array -/

public meta section

namespace CertiLean.Tactic.Certify.Once

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- Locate the scalar constructor, literal size and replicate call before checking the modules. -/
def replicatedRecord? (evaluation : Evaluation) (i : Nat) : Option (Nat × Nat × Nat) := do
  let some (.let _ (.let size (.inc _ _ _ true (.let _ (.return _)) _))) :=
    WarmModule.codeAt evaluation i | none
  let .lit (.nat k) := size.value | none
  let some body := WarmModule.codeAt evaluation i | none
  let [read] := codeReads evaluation.functions body | none
  let j ← evaluation.definitions.findIdx? (·.declaration.name == read.name)
  let some (.let first (.let count (.let call (.return _)))) := WarmModule.codeAt evaluation j
    | none
  let .ctor .. := first.value | none
  let .lit (.nat n) := count.value | none
  let .fap fn _ := call.value | none
  guard (fn == ``Array.replicate)
  return (j, n, k)

private def constructorInfo (decl : Expr) : MetaM Expr := do
  let value := mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) decl
  let (``LetValue.ctor, #[_, info, _, _]) := (← Body.kernelWhnf value).getAppFnArgs
    | throwError "expected a constructor"
  return info

private def equations (head : Expr) (args : Array Expr) (count : Nat) : MetaM (Array Expr) := do
  let mut args := args
  for _ in [0:count] do
    args := args.push (← Place.evaluatedE (← nextBinder head args))
  return args

private def finishSource (head : Expr) (args : Array Expr) : MetaM Expr := do
  let mut args ← equations head args 5
  for _ in [0:2] do
    args := args.push (← mkDecideProof (← nextBinder head args))
  return mkAppN head args

private def arraySource (input n : Expr) : MetaM (Expr × Expr) := do
  let some (first, next) ← letParts? (mkApp (mkConst ``Closing.Input.code) input)
    | throwError "expected an element"
  let some (size, next) ← letParts? next | throwError "expected an array size"
  let some (call, _) ← letParts? next | throwError "expected a replicate call"
  let info ← constructorInfo first
  let proof ← finishSource (mkConst ``Closing.Replicated.literal)
    #[input, first, size, call, info, n]
  return (mkApp (mkConst ``CtorInfo.cidx) info, proof)

private def recordSource (input read n tag k tail : Expr) : MetaM (Expr × Expr) := do
  let some (size, next) ← letParts? tail | throwError "expected a scalar field"
  let (``Code.inc, #[_, _, amount, check, _, after, _]) := (← Body.kernelWhnf next).getAppFnArgs
    | throwError "expected persistent increment"
  let some (result, _) ← letParts? after | throwError "expected a record"
  let info ← constructorInfo result
  let proof ← finishSource (mkConst ``Closing.Replicated.wrap)
    #[input, read, n, tag, size, result, info, k, amount, check]
  return (info, proof)

private def readAndTail (evaluation : Evaluation) (body : Code .impure) (input init : Expr) :
    MetaM (Expr × Expr) := do
  let some (read, letE, _, tail) ← headObjectRead? evaluation.functions body
      (mkApp (mkConst ``Closing.Input.code) input)
    | throwError "expected an object read"
  return (← objectReadAt input letE read (mkApp (mkConst ``Closing.Input.function) init), tail)

/-- Check the array and record modules and instantiate the source executions and the
publication stages at the actual emitted functions. -/
def addArrayPublication (root : Name) (evaluation : Evaluation) (recording : Recording)
    (recordE evaluationE validE checksE : Expr) (partsOf : Expr → TermElabM (Array Expr))
    (i j n k : Nat) (forward? : Option (Expr × Expr × Name × Code .impure) := none) :
    TermElabM KernelCost := do
  let some middleCode := WarmModule.codeAt evaluation i | throwError "missing record body"
  let (middle, recordClaim, recordCost) ← certifyInitializer (root ++ `recordInit)
    evaluation recording recordE evaluationE validE checksE i
  let (array, arrayClaim, arrayCost) ← certifyInitializer (root ++ `arrayInit)
    evaluation recording recordE evaluationE validE checksE j (array := true)
  let (deep, middleTail) ← readAndTail evaluation middleCode middle array
  let (tag, literal) ← arraySource array (mkNatLit n)
  let (info, record) ← recordSource middle deep (mkNatLit n) tag (mkNatLit k) middleTail
  let chain := #[middle, deep, middleTail, array, mkNatLit n, tag, info, mkNatLit k]
  let calls := #[literal, record, mkConst arrayClaim, mkConst recordClaim]
  let reader := mkConst (root ++ `refines)
  let proof ← match forward? with
    | some (init, helper, refined, body) => do
      let parts ← partsOf init
      let (prior, helperTail) ← readAndTail evaluation body helper middle
      let head := mkConst ``Closing.Replicated.of_checked
      let args ← equations head (#[parts[0]!, parts[5]!, parts[6]!, parts[7]!, init, helper,
        prior, helperTail] ++ chain) 25
      pure (mkAppN head (args ++ calls ++ #[mkConst refined, reader]))
    | none => do
      let parts ← partsOf middle
      let head := mkConst ``Closing.Replicated.recordDirect
      let args ← equations head (#[parts[0]!, parts[5]!, parts[6]!, parts[7]!] ++ chain) 13
      pure (mkAppN head (args ++ calls ++ #[reader]))
  let stage := if forward?.isSome then "record and forwarding initializers" else "record initializer"
  let claim ← addTheorem (root ++ `refines_published_array) (← inferType proof) proof
    s!"From program entry the array initializer replicates a tagged element {n} times at \
      the array contract runtime. The dispatcher runs the {stage} and the reader uses the \
      published record after all marking walks and releases."
  return { claim with heartbeats := arrayCost + recordCost + claim.heartbeats }

/-- A call of replicate on a boxed scalar literal. The source proof checks every binding,
argument and the returned variable, including the precise width and payload of the box. -/
def directArray? (evaluation : Evaluation) (j : Nat) : Option (Nat × Expr) := do
  let some (.let first (.let size (.let box (.let call (.return _))))) :=
    WarmModule.codeAt evaluation j | none
  let .lit value := first.value | none
  let .lit (.nat n) := size.value | none
  let .box .. := box.value | none
  let .fap fn _ := call.value | none
  guard (fn == ``Array.replicate)
  let immediate ← match value with
    | .uint8 v => some (mkApp (mkConst ``Closing.Replicated.Immediate.byte) (toExpr v))
    | .uint16 v => some (mkApp (mkConst ``Closing.Replicated.Immediate.short) (toExpr v))
    | .uint32 v => some (mkApp (mkConst ``Closing.Replicated.Immediate.word) (toExpr v))
    | _ => none
  return (n, immediate)

/-- The tagged element of a call of replicate on a boxed scalar literal in the body of `input`,
with the proof of its source execution. -/
def boxedSource (input : Expr) (n : Nat) (immediate : Expr) : MetaM (Expr × Expr) := do
  let some (first, next) ← letParts? (mkApp (mkConst ``Closing.Input.code) input)
    | throwError "expected a literal"
  let some (size, next) ← letParts? next | throwError "expected a size"
  let some (box, next) ← letParts? next | throwError "expected a box"
  let some (call, _) ← letParts? next | throwError "expected a replicate call"
  let #[lit, ty, tag] := (← inferType immediate).getAppArgs | throwError "expected an immediate"
  let source := mkConst ``Closing.Replicated.boxedLiteral
  let mut args ← equations source #[input, first, size, box, call, lit, ty, mkNatLit n, tag,
    immediate] 5
  for _ in [0:3] do
    args := args.push (← mkDecideProof (← nextBinder source args))
  return (tag, mkAppN source args)

/-- The length and the element of an initializer that replicates a scalar constructor. -/
private def constructorArray? (evaluation : Evaluation) (j : Nat) : Option Nat := do
  let some (.let first (.let size (.let call (.return _)))) := WarmModule.codeAt evaluation j | none
  let .ctor info _ := first.value | none
  let .lit (.nat n) := size.value | none
  let .fap fn _ := call.value | none
  guard (info.isScalar && fn == ``Array.replicate)
  return n

/-- Whether the initializer at `j` is a call of replicate on a boxed scalar or on a scalar
constructor. -/
def replicates (evaluation : Evaluation) (j : Nat) : Bool :=
  (directArray? evaluation j).isSome || (constructorArray? evaluation j).isSome

/-- The length, the tagged element and the source execution of an initializer that passes
`replicates`, whose input is `input`. -/
def replicateSource (evaluation : Evaluation) (j : Nat) (input : Expr) :
    MetaM (Nat × Expr × Expr) := do
  if let some (n, immediate) := directArray? evaluation j then
    return (n, ← boxedSource input n immediate)
  let some n := constructorArray? evaluation j | throwError "expected a call of replicate"
  return (n, ← arraySource input (mkNatLit n))

/-- The reader takes the array directly from its cell. -/
def addDirectArrayPublication (root : Name) (parts : Array Expr) (input : Expr)
    (arrayClaim : Name) (n : Nat) (immediate : Expr) : TermElabM KernelCost := do
  let (tag, literal) ← boxedSource input n immediate
  let head := mkConst ``Closing.Replicated.direct
  let inputs ← equations head #[parts[0]!, parts[5]!, parts[6]!, parts[7]!, input, mkNatLit n,
    tag] 6
  let proof := mkAppN head (inputs ++ #[literal, mkConst arrayClaim, mkConst (root ++ `refines)])
  addTheorem (root ++ `refines_published_array) (← inferType proof) proof
    s!"From program entry the array initializer replicates a boxed scalar {n} times. The \
      reader uses the published array after the mark walk and release."

end CertiLean.Tactic.Certify.Once
