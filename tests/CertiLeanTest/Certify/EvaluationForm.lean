/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify

/-!
# The evaluation of a certificate in its form for the kernel

The kernel checks the evaluation of a certificate as `evaluateInKernel`, and `evaluation_eq`, the equation of
`evaluate`, follows from this check (`equation_of`). `measures_of` lists the recursions by a measure
that the form still reaches. The form falls back to the seven checks of the readiness when the pass over the bodies
(`FunctionSectionReadiness.OnePass.sectionOk`) rejects a section, so a pass that rejects too much changes no verdict
and only costs time. `accepted` therefore asks the pass itself, for functions that together have every node of impure
code (`nodes_of`). It rejects a body with two equal labels, one that returns a local of another C type, and one whose
locals are recorded under other names. The form has no code: when the evaluation fails, the reason in the error is that
of `evaluate` (`failure_of`). The functions that a unit takes from the integer table of `lean.h` are the same by the
index of the table and by the comparison of the names (`taken`).
-/

namespace CertiLeanTest.Certify.EvaluationForm

open Lean Elab Command Term Compiler.LCNF CertiLean CertiLean.EmitC CertiLean.EndToEnd CertiLean.Tactic.Certify

/-! ## The equation -/

/-- Two constructors with the same fields. -/
inductive Side where
  | left (first second : Nat)
  | right (first second : Nat)

/-- The other constructor, in the memory of `side` when it is not shared. -/
def Side.turn (side : Side) : Side :=
  match side with
  | .left first second => .right second first
  | .right first second => .left second first

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Side.turn

/-- The terms that `f.certified.evaluation_eq` and the check of the kernel in its proof evaluate. -/
elab "equation_of " id:ident : command => liftTermElabM do
  let name := (← realizeGlobalConstNoOverload id) ++ `certified.evaluation_eq
  let evaluated (name : Name) : MetaM Expr := do
    let some (_, left, _) := (← getConstInfo name).type.eq? | throwError "{name} is not an equation"
    return left.getAppFn
  let some proof := (← getConstInfo name).value? (allowOpaque := true) | throwError "{name} has no proof"
  unless proof.getUsedConstants.contains (name ++ `_proof_1) do throwError "{name} does not use its check"
  logInfo m!"{← evaluated name}, from {← evaluated (name ++ `_proof_1)}"

/-- info: evaluate, from evaluateInKernel -/
#guard_msgs in
equation_of Side.turn

/-- The definitions of this library that `root` reaches and that recurse by a measure. -/
elab "measures_of " root:ident : command => liftTermElabM do
  let mut seen : NameSet := {}
  let mut open_ := [← realizeGlobalConstNoOverload root]
  let mut found := #[]
  repeat
    let c :: rest := open_ | break
    open_ := rest
    if seen.contains c then continue
    seen := seen.insert c
    if (`CertiLean).isPrefixOf c && (WF.eqnInfoExt.find? (← getEnv) c).isSome then found := found.push c
    if let some (.defnInfo d) := (← getEnv).find? c then open_ := d.value.getUsedConstants.toList ++ open_
  logInfo m!"{(found.qsort Name.lt).toList.map MessageData.ofConstName}"

-- The emission of a body, and what only the seven checks of the readiness and the text of a file use.
/--
info: [Direct.declareVariables, Direct.emitCode, GeneratedLabelReadiness.Code.emittedLabels, Surface.CType.render,
 Surface.Expr.render]
-/
#guard_msgs (whitespace := lax) in
measures_of evaluateInKernel

/-! ## The functions of the integer table -/

open ToClight in
/-- The functions that a unit takes from the integer table when it declares `declared` and defines `defined`: by the
index of the table, and by the bytes of the names. -/
noncomputable def taken (declared defined : List String) : List String × List String :=
  let by_ (select : List (List UInt8) → List (List UInt8) → List UIntHeaderClight.Definition) :=
    (select (declared.map Utf8.bytes) (defined.map Utf8.bytes)).map (·.symbol)
  (by_ (selectIndexed headerSymbolIndex headerSymbolNumbers UIntHeaderClight.definitions),
    by_ (Utf8.selectByBytes headerSymbolBytes UIntHeaderClight.definitions))

-- In the order of the table, each once, and no name that begins one of the table or that one begins.
example : taken ["lean_uint8_land", "lean_uint8_ad", "lean_uint8_add", "lean_uint8_addx", "", "lean_uint8_add"] [] =
    (["lean_uint8_add", "lean_uint8_land"], ["lean_uint8_add", "lean_uint8_land"]) := by decide +kernel
-- Not the one that the unit defines itself.
example : taken ["lean_uint8_land", "lean_uint8_add"] ["lean_uint8_add", "lean_uint8_lan"] =
    (["lean_uint8_land"], ["lean_uint8_land"]) := by decide +kernel
-- None of the table.
example : taken ["lean_uint8_ad", "lean_uint8_addx"] ["lean_uint8_add"] = ([], []) := by decide +kernel

/-! ## What the pass accepts -/

/-- An object, a `USize`, a float and a byte. -/
structure Mixed where
  name : String
  size : USize
  weight : Float
  level : UInt8

/-- Reads and writes the scalar fields. -/
def Mixed.raise (m : Mixed) (more : USize) : Mixed :=
  { m with size := m.size + more, weight := m.weight + 1, level := m.level + 1 }

/-- Keeps some numbers, so that one path does not use the memory of the cell again. -/
def keep (bound : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x < bound then (x + 1) :: keep bound xs else keep bound xs

/-- Reads boxed bytes. -/
def sum : List UInt8 → UInt8
  | [] => 0
  | x :: xs => x + sum xs

/-- Boxes a byte. -/
def single (x : UInt8) : List UInt8 := [x]

/-- Makes a closure and applies another. -/
def later (f : Nat → Nat) (n : Nat) : List (Nat → Nat) :=
  let start := f n
  [fun m => f (start + m)]

/-- A body that is never reached. -/
def never (h : False) : Nat := nomatch h

certilean_record Mixed.raise
certilean_record keep
certilean_record sum
certilean_record single
certilean_record later
certilean_record never

/-- The node of a value. -/
def valueNode : LetValue .impure → String
  | .lit _ => "lit"
  | .erased => "erased"
  | .fvar .. => "fvar"
  | .ctor .. => "ctor"
  | .oproj .. => "oproj"
  | .uproj .. => "uproj"
  | .sproj .. => "sproj"
  | .fap .. => "fap"
  | .pap .. => "pap"
  | .reset .. => "reset"
  | .reuse .. => "reuse"
  | .box .. => "box"
  | .unbox .. => "unbox"
  | .isShared .. => "isShared"

/-- The nodes of a body, with repetitions. -/
partial def nodes : Code .impure → List String
  | .let d next => valueNode d.value :: nodes next
  | .jp d next => "jp" :: (nodes d.value ++ nodes next)
  | .jmp .. => ["jmp"]
  | .cases c => "cases" :: c.alts.toList.flatMap fun arm => nodes arm.getCode
  | .return _ => ["return"]
  | .unreach _ => ["unreach"]
  | .oset _ _ _ next => "oset" :: nodes next
  | .uset _ _ _ next => "uset" :: nodes next
  | .sset _ _ _ _ _ next => "sset" :: nodes next
  | .setTag _ _ next => "setTag" :: nodes next
  | .inc _ _ _ _ next => "inc" :: nodes next
  | .dec _ _ _ _ _ next => "dec" :: nodes next
  | .del _ next => "del" :: nodes next

/-- The nodes in the bodies of the recordings of some functions. -/
elab "nodes_of " ids:ident* : command => liftTermElabM do
  let mut found := #[]
  for id in ids do
    let record := (← realizeGlobalConstNoOverload id) ++ `certified.record
    let recording ← unsafe evalConstCheck Recording ``Recording record
    for d in recording.localDeclarations do
      if let .code code := d.value then found := found ++ (nodes code).toArray
  logInfo m!"{found.toList.eraseDups.mergeSort}"

/--
info: [box, cases, ctor, dec, del, fap, fvar, inc, isShared, jmp, jp, lit, oproj, oset, pap, return, setTag, sproj,
 sset, unbox, unreach, uproj, uset]
-/
#guard_msgs (whitespace := lax) in
nodes_of Side.turn Mixed.raise keep sum single later never

/-- Whether the pass accepts the function section of the recording. -/
noncomputable def accepted (r : Recording) : Bool :=
  match r.resolved with
  | .ok resolved => FunctionSectionReadiness.OnePass.sectionOk resolved r.runtime
  | .error _ => false

example : accepted Side.turn.certified.record = true := by decide +kernel
example : accepted Mixed.raise.certified.record = true := by decide +kernel
example : accepted keep.certified.record = true := by decide +kernel
example : accepted sum.certified.record = true := by decide +kernel
example : accepted single.certified.record = true := by decide +kernel
example : accepted later.certified.record = true := by decide +kernel
example : accepted never.certified.record = true := by decide +kernel

/-! ## What it rejects -/

/-- The parameter `x_index`. -/
def local_ (index : Nat) (type : Expr := uint8) : Param .impure where
  fvarId := uniqFVarId index
  binderName := .num `x index
  type := type
  borrow := false

/-- A join point with the parameter `parameter`. -/
def join (index : Nat) (name : Name) (parameter : Param .impure) (body : Code .impure) : FunDecl .impure :=
  .mk (uniqFVarId index) name #[parameter] uint8 body

/-- `jp first x_2 := return x_2; jp second x_3 := jmp first x_3; jmp second x_1`, for the parameter `x_1`. The
function has the result type `result`, and its locals are recorded with the parameter `recorded`. -/
def jumps (first second : Name) (result : Expr := uint8) (recorded : Param .impure := local_ 1) : Recording :=
  let inner := join 4 first (local_ 2) (.return (uniqFVarId 2))
  let outer := join 5 second (local_ 3) (.jmp (uniqFVarId 4) #[.fvar (uniqFVarId 3)])
  let declaration : Decl .impure := {
    name := `jumps, levelParams := [], type := result, params := #[local_ 1], inlineAttr? := none
    value := .code (.jp inner (.jp outer (.jmp (uniqFVarId 5) #[.fvar (uniqFVarId 1)]))) }
  { Side.turn.certified.record with
    localDeclarations := #[declaration], otherModuleDeclarations := #[]
    internalized := {
      declarations := #[declaration]
      locals := {
        params := [(uniqFVarId 1, recorded), (uniqFVarId 2, local_ 2), (uniqFVarId 3, local_ 3)]
        funDecls := [(uniqFVarId 4, inner), (uniqFVarId 5, outer)] } } }

example : accepted (jumps `first `second) = true := by decide +kernel
-- Two equal labels.
example : accepted (jumps `first `first) = false := by decide +kernel
-- A result of another C type.
example : accepted (jumps `first `second (result := uint32)) = false := by decide +kernel
-- A parameter that is recorded under another name, and one with another C type.
example : accepted (jumps `first `second (recorded := { local_ 1 with binderName := `y })) = false := by
  decide +kernel
example : accepted (jumps `first `second (recorded := local_ 1 uint32)) = false := by decide +kernel

/-! ## An evaluation that fails -/

/-- The recording of a body with two equal labels, under the name that certify gives it. -/
def twice.certified.record : Recording := jumps `first `first

/-- The rejection of step K on the recording of `f`, whose evaluation fails. -/
elab "failure_of " f:ident : command => liftTermElabM do
  let record ← realizeGlobalConstNoOverload f
  let recording ← unsafe evalConstCheck Recording ``Recording record
  let ns := record.getPrefix
  match ← (checkEvaluation (← IO.mkRef (0, #[])) ns.getPrefix ns false (evaluate Config.lp64 recording)).run with
  | .ok _ => throwError "the evaluation of {record} succeeds"
  | .error rejection => logInfo m!"{rejection.phase}: {rejection.reason}"

/--
info: K (kernel evaluation): kernel_eval: the computation failed: CertiLean.EndToEnd.Evaluation.Error.notReady
-/
#guard_msgs in
failure_of twice.certified.record

end CertiLeanTest.Certify.EvaluationForm
