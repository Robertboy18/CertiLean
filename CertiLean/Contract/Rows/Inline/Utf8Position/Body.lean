/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Position.Lead
public import CertiLean.Contract.Rows.Inline.NatWord.Tag

/-!
# Access to a string and a tagged byte position

The string accessors and the three tagging helpers are inlined. The
low-bit test and unboxing operate on immediate positions, so the
pointer-to-integer cast has its CompCert meaning. The other branch is
retained in the body. Only the advance operation fetches the data
pointer before its bounds check.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Position

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr CType Statement noAttr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (stringObjectRep)
open ObjectBody (object sizeTemp size Shape char characters t1 t2 t3 t4 t5)

local notation "cName" => LP64ClightContext.sourceIdentifier

def params : List (Clight.Ident × CType) :=
  [(cName "s", object), (cName "i0", object)]

def source : Expr := .variable (cName "s") object
def position : Expr := .variable (cName "i0") object
def current : Expr := sizeTemp t2
def stop : Expr := sizeTemp t3
def data : Expr := .tempVariable t4 characters

def record : Expr :=
  .dereference (.cast source Shape.string.pointer) Shape.string.type

def length : Expr :=
  .binary .sub (.field record (cName "m_size") size) (.constInt 1 signedIntType) size

def base : Expr :=
  .field record (cName "m_data") (.array char 0 noAttr)

def byteAt : Expr :=
  .cast (ObjectBody.index data current char) uint8Type

def Input.prepare (k : Input) (small : Statement) : Statement :=
  let after := Statement.sequence (.setTemp t3 length) small
  match k with
  | .byte => after
  | .unsigned => .sequence (.setTemp t4 base) after

def Input.resultType : Input → CType
  | .byte => uint8Type
  | .unsigned => object

/-- The branch for a heap position is present, but the machine execution
is only claimed for tagged positions. -/
def make (k : Input) (symbol : _root_.String) (large small : Statement)
    (resultType : CType := k.resultType) (firstTemp : CType := object)
    (extra : List (Clight.Ident × CType) := []) : Code where
  symbol
  function := {
    returnType := resultType
    callingConvention := Clight.defaultCallingConvention
    parameters := params
    variables := []
    temporaries := [(t1, firstTemp), (t2, size), (t3, size), (t4, characters), (t5, k.type)] ++ extra
    body := .ifThenElse (.unary .notBool (NatWord.scalar position) signedIntType) large
      (.sequence (.setTemp t2 (NatWord.unboxed position)) (k.prepare small)) }
  fields := [String.field "m_size" 8, String.field "m_data" 32]

def args (block : Block) (n : Nat) : List Value :=
  [.pointer block Offset.zero, .long (taggedWord n)]

def vars (block : Block) (n : Nat) : Reader := declaredParameterValue? params (args block n)

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)} {block : Block} {n : Nat} {text : _root_.String}
    {k : Input} {symbol : _root_.String} {large small : Statement}

theorem source_value :
    HasValue p rt m (vars block n) t source (.pointer block Offset.zero) :=
  .first ObjectBody.object_same

theorem position_value :
    HasValue p rt m (vars block n) t position (.long (taggedWord n)) :=
  .second (by decide +kernel) ObjectBody.object_same

theorem scalar_value :
    HasValue p rt m (vars block n) t (NatWord.scalar position) (.int 1) := by
  have bit : HasValue p rt m (vars block n) t
      (.binary .and (.cast position size) one size) (.long (taggedWord n &&& 1)) :=
    .binary (.cast position_value (fun _ => rfl)) (.int 1 _) (fun _ => rfl)
  rw [NatWord.lowBit] at bit
  exact .cast (u := Value.int 1) (.binary bit (.int 1 _) (fun _ => rfl)) (fun _ => rfl)

theorem length_value {ret first : CType} {extra : List (Clight.Ident × CType)}
    (within : (make k symbol large small ret first extra).In p)
    (valid : m.validBlock block) (holds : stringObjectRep.holds m text (.pointer block Offset.zero)) :
    HasValue p rt m (vars block n) t length (.long (UInt64.ofNat text.utf8ByteSize)) :=
  .binary (.field (byte := 8)
    (.cast source_value (fun _ => rfl)) (within.offsets _ (.head _))
    (by decide) rfl valid (ObjectBody.size_load holds).1)
    (.int 1 _) (ObjectBody.size_sub _)

theorem base_value {ret first : CType} {extra : List (Clight.Ident × CType)}
    (within : (make k symbol large small ret first extra).In p) :
    HasValue p rt m (vars block n) t base (.pointer block (Offset.ofInt 32)) :=
  .table (.cast source_value (fun _ => rfl)) (within.offsets _ (.tail _ (.head _)))

theorem byte_value {v : Reader}
    (addr : t t4 = some (.pointer block (Offset.ofInt 32)))
    (idx : t t2 = some (.long (UInt64.ofNat n)))
    (valid : m.validBlock block) (holds : stringObjectRep.holds m text (.pointer block Offset.zero))
    (before : n < text.toByteArray.size) :
    HasValue p rt m v t byteAt (.int text.toByteArray[n].toUInt32) :=
  .cast (ObjectBody.char_value (e := data) (i := current)
    (.temporary addr) (.temporary idx) rfl valid holds before) (ObjectBody.char_casts _)

/-- After the inlined scalar test, read the position and the UTF-8 byte
count. The continuation handles the bounds tests and optional byte read. -/
theorem reads {ret first : CType} {extra : List (Clight.Ident × CType)} {out : Value}
    (within : (make k symbol large small ret first extra).In p)
    (valid : m.validBlock block) (holds : stringObjectRep.holds m text (.pointer block Offset.zero))
    (fits : n < Source.Model.bound)
    (body : ∀ t : TempEnvironment (clightModel p rt),
      t t2 = some (.long (UInt64.ofNat n)) →
      t t3 = some (.long (UInt64.ofNat text.utf8ByteSize)) →
      (k = .unsigned → t t4 = some (.pointer block (Offset.ofInt 32))) →
      BodyUpdates p rt (make k symbol large small ret first extra).function m out small [] m
        (vars block n) t) :
    Reads p rt m (make k symbol large small ret first extra).function (args block n) out := by
  refine .of_body (show (params.map Prod.fst).Nodup by decide +kernel) rfl rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ fun t =>
    .ifThenElse false (.unary scalar_value (fun _ => rfl)) (fun _ => rfl) <|
    .sequence <| .setTemp (.binary (.cast position_value (fun _ => rfl)) (.int 1 _)
      (fun mem => IsScalarRuntimeLayer.shift_taggedWord p rt mem n fits)) <| .next ?_
  cases k with
  | byte =>
    exact .sequence <| .setTemp (length_value within valid holds) <| .next <|
      body _ rfl rfl nofun
  | unsigned =>
    exact .sequence <| .setTemp (base_value within) <| .next <|
      .sequence <| .setTemp (length_value within valid holds) <| .next <|
      body _ rfl rfl (fun _ => rfl)

end CertiLean.Tactic.Header.Inline.Utf8Position
