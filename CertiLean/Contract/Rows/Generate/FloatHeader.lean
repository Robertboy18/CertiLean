/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Generate.Float
public meta import Lean

public import CertiLean.Contract.Rows.Claim
public import CertiLean.Contract.Rows.Generate.FloatModel
public import CertiLean.Simulation.Rows.Basic

/-!
# The header theorems of the floating-point operations of `lean.h`, from one text per format

`float_computes_theorems F W V B ty` and `float_header_theorems F V B "ctype"` declare, for the
Lean float type `F` (`Float` or `Float32`) whose bits are the words `W` (`UInt64` or `UInt32`), the
concrete values `Concrete.Value.V` (`float` or `single`) of the C type `ctype` (`double` or
`float`) and the binary operations `Concrete.B` (`Binary64` or `Binary32`) of the concrete model,
the theorems of the arithmetic, the negation and the comparisons of `lean.h` (`lean_float32_add`,
…), whose Clight bodies are `EmitC.FHeaderClight.add` and the others (`Runtime.Header.Inline.Float`,
`Runtime.Header.Inline.Float32`; `ty` is the name of the Clight type there), for every program,
runtime, distinct parameter identifiers and argument values:

* `float_computes_theorems`, in the namespace `Tactic.Header.F`: `computes_add`, `computes_sub`,
  `computes_mul`, `computes_div`, `computes_negate` (the call of the body returns `B.add a b`, …,
  `B.neg a`) and `computes_beq`, `computes_decLe`, `computes_decLt` (the Boolean of `B.equal`,
  `B.lessEqual` and `B.less` as a `uint8_t`), each by `header_computes` (`Simulation.Rows.Basic`);
* `float_header_theorems`, in the namespace `Tactic.Header.F`: `computes_beq_bits`,
  `computes_lt_bits`, `computes_decLt_bits`, `computes_le_bits` and `computes_decLe_bits` (the
  comparison of the floats that `F.ofBits` reads from two bit patterns), and from them the header
  rows (`@[header_row]`,
  `Tactic.Header.Row`) on the bits `F.toBits` of the arguments `computes_beq_toBits`,
  `computes_lt_toBits`, `computes_decLt_toBits`, `computes_le_toBits` and `computes_decLe_toBits`
  of `F.beq`, `F.lt`, `F.decLt`, `F.le` and `F.decLe`; and, in the namespace `Tactic.Header.LeanF`,
  the relations `FRep` (a `ctype` whose bits `F.ofBits` reads as the float), `FPairRep` and
  `FArgRep` of the results and the arguments, with `fRep_distinguishes`, `fPairRep_covers` and
  `fArgRep_covers`; the total correctness header rows (`@[header_total]`, `Contract.Rows.Claim`)
  `totalCorrect_add`, `totalCorrect_sub`, `totalCorrect_mul`, `totalCorrect_div` and
  `totalCorrect_neg` of `F.add`, …, `F.neg`; and the total correctness theorems `totalCorrect_beq`,
  `totalCorrect_lt` and `totalCorrect_le` of the comparisons.

The proofs use the lemmas of `Tactic.Header.LeanF` and `B` that `float_model_theorems` and
`binary_word_theorems` (`Contract.Rows.Generate.FloatModel`) declare (`ofBits_toBits`,
`B.ofBits_add`, `B.equal_eq_beq`, …). The generated text names the constants of the concrete model
by their full names and is not hygienic.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Header.Generate

open Lean Elab Command

/-- `x + y`, `x - y`, `x * y` or `x / y` for the operation `op` of `floatOperations`. -/
def floatOperationTerm (op : String) (x y : Term) : MacroM Term :=
  match op with
  | "add" => `($x + $y)
  | "sub" => `($x - $y)
  | "mul" => `($x * $y)
  | _ => `($x / $y)

/-- The C operator of the operation `op` of `floatOperations`. -/
def floatOperator (op : String) : String :=
  match op with
  | "add" => "+"
  | "sub" => "-"
  | "mul" => "*"
  | _ => "/"

/-- The comparisons of `lean.h`: the suffix of the C function and of the `Computes` theorem, the
operation of the concrete model, its equation lemma with the Lean comparison, and that
comparison. -/
def floatComparisons : List (String × String × String × String) :=
  [("beq", "equal", "equal_eq_beq", "beq"), ("decLe", "lessEqual", "lessEqual_eq_le", "le"),
    ("decLt", "less", "less_eq_lt", "lt")]

/-- The names that the generated text of one format uses (module docstring): the float type, the
prefix of its C functions, the C type, the namespaces of the `Computes` theorems, of the lemmas and
of the Clight bodies, the binary operations of the concrete model, its value constructor, and the
names of the relations of the total correctness rows. -/
structure FloatNames where
  /-- The float type, `Float` or `Float32`. -/
  f : String
  /-- The prefix of its C functions, `lean_float` or `lean_float32`. -/
  sym : String
  /-- The namespace of the binary operations of the concrete model, `Binary64` or `Binary32`. -/
  binary : String
  /-- The namespace of the `Computes` theorems, `Tactic.Header.Float` or `Tactic.Header.Float32`. -/
  H : Ident
  /-- The namespace of the lemmas and the total correctness theorems, `Tactic.Header.LeanFloat` or
  `Tactic.Header.LeanFloat32`. -/
  L : Ident
  /-- The namespace of the Clight bodies, `EmitC.FloatHeaderClight` or
  `EmitC.Float32HeaderClight`. -/
  C : Ident
  /-- The binary operations of the concrete model, `Concrete.Binary64` or `Concrete.Binary32`. -/
  B : Ident
  /-- The float type at the root. -/
  T : Ident
  /-- The value constructor, `Concrete.Value.float` or `Concrete.Value.single`. -/
  V : Ident
  /-- The relation of a value and the float it represents. -/
  rep : Ident
  /-- The relation of two arguments and the pair of floats they represent. -/
  pairRep : Ident
  /-- The relation of one argument and the float it represents. -/
  argRep : Ident
  /-- The theorem that a value represents at most one float. -/
  distinguishes : Ident
  /-- The theorem that every pair of floats is represented. -/
  pairCovers : Ident
  /-- The theorem that every float is represented. -/
  argCovers : Ident
  /-- The lemma `ofBits_toBits` of the float type. -/
  ofBitsToBits : Ident

/-- The names of the format of the float type `F` with the value constructor `V` and the binary
operations `B` of the concrete model. -/
def floatNames (F V B : Ident) : FloatNames :=
  let f := F.getId.toString
  let L := mkIdent (`CertiLean.Tactic.Header ++ s!"Lean{f}".toName)
  { f, sym := s!"lean_{f.toLower}", binary := B.getId.toString,
    H := mkIdent (`CertiLean.Tactic.Header ++ F.getId), L,
    C := mkIdent (`CertiLean.EmitC ++ s!"{f}HeaderClight".toName),
    B := mkIdent (`CertiLean.CompCert.V318.Concrete ++ B.getId),
    T := mkIdent (`_root_ ++ F.getId),
    V := mkIdent (`CertiLean.CompCert.V318.Concrete.Value ++ V.getId),
    rep := nsIdent L s!"{f}Rep", pairRep := nsIdent L s!"{f}PairRep",
    argRep := nsIdent L s!"{f}ArgRep",
    distinguishes := nsIdent L s!"{f.decapitalize}Rep_distinguishes",
    pairCovers := nsIdent L s!"{f.decapitalize}PairRep_covers",
    argCovers := nsIdent L s!"{f.decapitalize}ArgRep_covers",
    ofBitsToBits := nsIdent L "ofBits_toBits" }

/-- Elaborates the generated commands, each with the namespaces of the concrete model, the Clight
bodies and the claims open. -/
def elabFloatCommands (cmds : Array Command) : CommandElabM Unit := do
  for cmd in cmds do
    elabCommand (← `(
      open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
        CertiLean.Runtime.Header.Inline CertiLean.EmitC CertiLean.Source.Claim in
        $cmd:command))

set_option hygiene false in
/-- `float_computes_theorems F W V B ty` declares the `Computes` theorems of the floating-point
operations of `lean.h` at the float type `F` (module docstring). -/
elab "float_computes_theorems " F:ident W:ident V:ident B:ident ty:ident : command => do
  let ⟨_, sym, binary, H, _, C, _, _, V, _, _, _, _, _, _, _⟩ := floatNames F V B
  let scalar := `CertiLean.CompCert.V318.Concrete.Scalar
  let FF := mkIdent `CertiLean.CompCert.V318.Concrete.FloatFormat
  let evaluate := mkIdent (scalar ++ `evaluateFloat)
  let compare := mkIdent (scalar ++ `compareFloat)
  let mut cmds : Array Command := #[]
  for (op, _) in floatOperations do
    cmds := cmds.push (← `(
      $(docComment s!"`{sym}_{op}` on `a` and `b` returns `FloatFormat.{op} a b`."):docComment
      theorem $(nsIdent H s!"computes_{op}") {program : CheckedProgram}
          {runtime : Concrete.Runtime.Interface} {first second : Clight.Ident}
          (distinct : first ≠ second) (a b : $W) :
          Computes program runtime ($(nsIdent C op) first second) [$V a, $V b]
            ($V ($(nsIdent FF op) a b)) := by
        header_computes [$(nsIdent C op):ident, $(nsIdent C ty.getId.toString):ident,
          $evaluate:ident, FloatHeaderClight.arithmetic, FloatHeaderClight.binaryFunction, distinct,
          Ne.symm distinct]))
  cmds := cmds.push (← `(
    $(docComment (s!"`{sym}_negate` on `a` returns `FloatFormat.neg a`, `a` with its sign bit " ++
        s!"flipped.")):docComment
    theorem $(nsIdent H "computes_negate") {program : CheckedProgram}
        {runtime : Concrete.Runtime.Interface} {first : Clight.Ident} (a : $W) :
        Computes program runtime ($(nsIdent C "negate") first) [$V a]
          ($V ($(nsIdent FF "neg") a)) := by
      header_computes [$(nsIdent C "negate"):ident, $(nsIdent C ty.getId.toString):ident,
        UIntHeaderClight.unaryFunction]))
  for (suffix, operation, _, _) in floatComparisons do
    let o := nsIdent FF operation
    cmds := cmds.push (← `(
      $(docComment (s!"`{sym}_{suffix}` on `a` and `b` returns " ++
          s!"`FloatFormat.{operation} a b` as a `uint8_t`.")):docComment
      theorem $(nsIdent H s!"computes_{suffix}") {program : CheckedProgram}
          {runtime : Concrete.Runtime.Interface} {first second : Clight.Ident}
          (distinct : first ≠ second) (a b : $W) :
          Computes program runtime ($(nsIdent C suffix) first second) [$V a, $V b]
            (.int ($o a b).toUInt8.toUInt32) := by
        cases h : $o a b <;>
          header_computes [$(nsIdent C suffix):ident, $(nsIdent C ty.getId.toString):ident,
            $evaluate:ident, $compare:ident, FloatHeaderClight.comparison,
            FloatHeaderClight.binaryFunction, distinct, Ne.symm distinct, h]))
  elabFloatCommands cmds

set_option hygiene false in
/-- `float_header_theorems F V B "ctype"` declares the header rows, the relations and the total correctness
theorems of the floating-point operations of `lean.h` at the float type `F` (module docstring). -/
elab "float_header_theorems " F:ident V:ident B:ident ctype:str : command => do
  let ⟨f, sym, _, H, L, C, B, T, V, rep, pairRep, argRep, distinguishes, pairCovers, argCovers,
    ofBitsToBits⟩ := floatNames F V B
  let ctype := ctype.getString
  let Fn := fun (s : String) => mkIdent (F.getId ++ s.toName)
  let mut cmds : Array Command := #[]
  let W := mkIdent (if f == "Float32" then `UInt32 else `UInt64)
  let ofBits := Fn "ofBits"
  for (suffix, _, lemma, lean) in floatComparisons do
    cmds := cmds.push (← `(
      $(docComment (s!"`{sym}_{suffix}` on every two bit patterns returns `{f}.{lean}` of the " ++
          s!"floats that `{f}.ofBits` reads from them, as a `uint8_t`.")):docComment
      theorem $(nsIdent H s!"computes_{lean}_bits") {program : CheckedProgram}
          {runtime : Concrete.Runtime.Interface} {first second : Clight.Ident}
          (distinct : first ≠ second) (a b : $W) :
          Computes program runtime ($(nsIdent C suffix) first second) [$V a, $V b]
            (.int ($(Fn lean) ($ofBits a) ($ofBits b)).toUInt8.toUInt32) := by
        have h := $(nsIdent H s!"computes_{suffix}") (program := program) (runtime := runtime)
          distinct a b
        rwa [$(nsIdent B lemma):ident] at h))
    cmds := cmds.push (← `(
      $(docComment (s!"`{sym}_{suffix}` on the bits of `a` and `b` returns `{f}.{lean} a b` as " ++
          s!"a `uint8_t`.")):docComment
      @[header_row $(Fn lean):ident $(Syntax.mkStrLit s!"{sym}_{suffix}"):str]
      theorem $(nsIdent H s!"computes_{lean}_toBits") {program : CheckedProgram}
          {runtime : Concrete.Runtime.Interface} {first second : Clight.Ident}
          (distinct : first ≠ second) (a b : $T) :
          Computes program runtime ($(nsIdent C suffix) first second) [$V a.toBits, $V b.toBits]
            (.int ($(Fn lean) a b).toUInt8.toUInt32) := by
        have h := $(nsIdent H s!"computes_{lean}_bits") (program := program) (runtime := runtime)
          distinct a.toBits b.toBits
        rwa [$ofBitsToBits:ident, $ofBitsToBits:ident] at h))
  for (suffix, lean, decide, relation) in
      [("decLt", "lt", "decide_lt", "<"), ("decLe", "le", "decide_le", "≤")] do
    let statement ← if relation == "<" then `(decide (a < b)) else `(decide (a ≤ b))
    let onBits ← if relation == "<" then `(decide ($ofBits a < $ofBits b))
      else `(decide ($ofBits a ≤ $ofBits b))
    cmds := cmds.push (← `(
      $(docComment (s!"`{sym}_{suffix}` on every two bit patterns returns the decision of " ++
          s!"`{relation}` (`{f}.{suffix}`) on the floats that `{f}.ofBits` reads from them, as a " ++
          s!"`uint8_t`.")):docComment
      theorem $(nsIdent H s!"computes_{suffix}_bits") {program : CheckedProgram}
          {runtime : Concrete.Runtime.Interface} {first second : Clight.Ident}
          (distinct : first ≠ second) (a b : $W) :
          Computes program runtime ($(nsIdent C suffix) first second) [$V a, $V b]
            (.int ($onBits).toUInt8.toUInt32) := by
        rw [$(nsIdent L decide):ident]
        exact $(nsIdent H s!"computes_{lean}_bits") distinct a b))
    cmds := cmds.push (← `(
      $(docComment (s!"`{sym}_{suffix}` on the bits of `a` and `b` returns `decide (a " ++
          s!"{relation} b)` (`{f}.{suffix}`) as a `uint8_t`.")):docComment
      @[header_row $(Fn suffix):ident $(Syntax.mkStrLit s!"{sym}_{suffix}"):str]
      theorem $(nsIdent H s!"computes_{suffix}_toBits") {program : CheckedProgram}
          {runtime : Concrete.Runtime.Interface} {first second : Clight.Ident}
          (distinct : first ≠ second) (a b : $T) :
          Computes program runtime ($(nsIdent C suffix) first second) [$V a.toBits, $V b.toBits]
            (.int ($statement).toUInt8.toUInt32) := by
        rw [$(nsIdent L decide):ident]
        exact $(nsIdent H s!"computes_{lean}_toBits") distinct a b))
  cmds := cmds.push (← `(
    $(docComment (s!"A Clight value represents the float `a` when it is a `{ctype}` whose bits " ++
        s!"`{f}.ofBits` reads as `a`.")):docComment
    def $rep (a : $T) (v : Concrete.Value) : Prop :=
      ∃ bits, v = $V bits ∧ $(Fn "ofBits") bits = a))
  cmds := cmds.push (← `(
    /-- A Clight value represents at most one float. -/
    theorem $distinguishes (a a' : $T) (v : Concrete.Value) : $rep a v → $rep a' v → a = a' := by
      rintro ⟨bits, rfl, rfl⟩ ⟨bits', h, rfl⟩
      cases h
      rfl))
  cmds := cmds.push (← `(
    $(docComment (s!"Two `{ctype}` arguments represent the pair of floats their bits read " ++
        s!"as.")):docComment
    def $pairRep (a : $T × $T) (vs : List Concrete.Value) : Prop :=
      ∃ x y, vs = [$V x, $V y] ∧ $(Fn "ofBits") x = a.1 ∧ $(Fn "ofBits") y = a.2))
  cmds := cmds.push (← `(
    $(docComment (s!"Every pair of floats is represented, by the bits `{f}.toBits` of its " ++
        s!"components.")):docComment
    theorem $pairCovers (a : $T × $T) : ∃ vs, $pairRep a vs :=
      ⟨_, a.1.toBits, a.2.toBits, rfl, $ofBitsToBits a.1, $ofBitsToBits a.2⟩))
  cmds := cmds.push (← `(
    $(docComment s!"One `{ctype}` argument represents the float its bits read as."):docComment
    def $argRep (a : $T) (vs : List Concrete.Value) : Prop :=
      ∃ x, vs = [$V x] ∧ $(Fn "ofBits") x = a))
  cmds := cmds.push (← `(
    $(docComment s!"Every float is represented, by its bits `{f}.toBits`."):docComment
    theorem $argCovers (a : $T) : ∃ vs, $argRep a vs :=
      ⟨_, a.toBits, rfl, $ofBitsToBits a⟩))
  let x ← `(a.1)
  let y ← `(a.2)
  for (op, _) in floatOperations do
    let result ← liftMacroM (floatOperationTerm op x y)
    let shown := s!"a.1 {floatOperator op} a.2"
    cmds := cmds.push (← `(
      $(docComment (s!"**Total correctness of `{sym}_{op}` at `{f}.{op}`.** Every execution of the call " ++
          s!"of its Clight body on two `{ctype}`s that read as `a.1` and `a.2`, with a call " ++
          s!"continuation, from every memory, ends, and it ends with a `{ctype}` that reads " ++
          s!"as `{shown}`.")):docComment
      @[header_total $(Fn op):ident $(Syntax.mkStrLit s!"{sym}_{op}"):str]
      theorem $(nsIdent L s!"totalCorrect_{op}") {program : CheckedProgram}
          {runtime : Concrete.Runtime.Interface} {first second : Clight.Ident}
          (distinct : first ≠ second) :
          TotalCorrect (clightSystem program runtime ($(nsIdent C op) first second))
            ((clightValueInputs program runtime $pairRep $pairCovers).atCalls
              fun _ _ h => h)
            (clightValueOutputs program runtime $rep $distinguishes)
            (fun a : $T × $T => $result) :=
        CertiLean.Tactic.Header.totalCorrect_of_computes_values $pairCovers $distinguishes rfl
          fun _ _ ⟨x, y, hvs, hx, hy⟩ =>
            ⟨_, ⟨_, rfl, by rw [$(nsIdent B s!"ofBits_{op}"):ident, hx, hy]⟩,
              hvs ▸ $(nsIdent H s!"computes_{op}") distinct x y⟩))
  cmds := cmds.push (← `(
    $(docComment (s!"**Total correctness of `{sym}_negate` at `{f}.neg`.** Every execution of the call " ++
        s!"of its Clight body on a `{ctype}` that reads as `a`, with a call continuation, " ++
        s!"from every memory, ends, and it ends with a `{ctype}` that reads as `-a`.")):docComment
    @[header_total $(Fn "neg"):ident $(Syntax.mkStrLit s!"{sym}_negate"):str]
    theorem $(nsIdent L "totalCorrect_neg") {program : CheckedProgram}
        {runtime : Concrete.Runtime.Interface} {first : Clight.Ident} :
        TotalCorrect (clightSystem program runtime ($(nsIdent C "negate") first))
          ((clightValueInputs program runtime $argRep $argCovers).atCalls fun _ _ h => h)
          (clightValueOutputs program runtime $rep $distinguishes)
          (fun a : $T => -a) :=
      CertiLean.Tactic.Header.totalCorrect_of_computes_values $argCovers $distinguishes rfl
        fun _ _ ⟨x, hvs, hx⟩ =>
          ⟨_, ⟨_, rfl, by rw [$(nsIdent B "ofBits_neg"):ident, hx]⟩,
            hvs ▸ $(nsIdent H "computes_negate") x⟩))
  for (suffix, _, lemma, lean) in floatComparisons do
    let result ← if lean == "beq" then `(a.1 == a.2) else `($(Fn lean) a.1 a.2)
    let shown := if lean == "beq" then "the Boolean `a.1 == a.2`" else
      let relation := if lean == "lt" then "<" else "≤"
      s!"the Boolean `{f}.{lean} a.1 a.2`, which is `decide (a.1 {relation} a.2)` " ++
        s!"(`decide_{lean}`),"
    cmds := cmds.push (← `(
      $(docComment (s!"**Total correctness of `{sym}_{suffix}` at `{f}.{lean}`.** Every execution of the " ++
          s!"call of its Clight body on two `{ctype}`s that read as `a.1` and `a.2`, with a " ++
          s!"call continuation, from every memory, ends, and it ends with {shown} as a " ++
          s!"`uint8_t`.")):docComment
      theorem $(nsIdent L s!"totalCorrect_{lean}") {program : CheckedProgram}
          {runtime : Concrete.Runtime.Interface} {first second : Clight.Ident}
          (distinct : first ≠ second) :
          TotalCorrect (clightSystem program runtime ($(nsIdent C suffix) first second))
            ((clightValueInputs program runtime $pairRep $pairCovers).atCalls
              fun _ _ h => h)
            (clightOutputs program runtime (fun b : Bool => .int b.toUInt8.toUInt32)
              boolValue_injective)
            (fun a : $T × $T => $result) :=
        CertiLean.Tactic.Header.totalCorrect_of_computes_values
          (OutRep := fun b v => v = .int b.toUInt8.toUInt32)
          $pairCovers (fun b b' _ h h' => boolValue_injective b b' (h.symm.trans h')) rfl
          fun _ _ ⟨x, y, hvs, hx, hy⟩ =>
            ⟨_, by rw [$(nsIdent B lemma):ident, hx, hy],
              hvs ▸ $(nsIdent H s!"computes_{suffix}") distinct x y⟩))
  elabFloatCommands cmds

end CertiLean.Tactic.Header.Generate
