/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim
import CertiLeanCertify.Extern

/-!
# Programs that call the runtime for files, processes, sockets, locks and the clock

One function for each family of the table `Source.Model.foreignCalls`, with the error of the call
released where it has one. Every claim holds for all relations between a call and its answers. The
report names the external C functions that a claim relies on, and its text says which runs the claim
covers.
-/

namespace CertiLeanTest.Certify.CountedForeign

open Lean
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify (Answers.quantified Answers.emptyE Answers.typeE Answers.tablesOn Answers.fixed)

/-! ## The environment and the clock -/

/-- The value of a variable of the environment, or a default. -/
def variableOr (key other : String) : BaseIO String := do
  match ← IO.getEnv key with
  | some value => return value
  | none => return other

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean variableOr

/-- The milliseconds since `start`. The C function has no parameters. -/
def elapsed (start : Nat) : BaseIO Nat := return (← IO.monoMsNow) - start

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean elapsed

/-! ## Files and directories -/

/-- Writes a line to a file that the caller keeps, and says whether that worked. -/
def log (file : IO.FS.Handle) (line : String) : BaseIO Bool := do
  match ← (file.putStr line).toBaseIO with
  | .ok _ => return true
  | .error _ => return false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean log

/-- Opens a file, writes a text and closes the file: the last reference to a handle is released. -/
def save (path : System.FilePath) (text : String) : IO Unit := do
  let file ← IO.FS.Handle.mk path .write
  file.putStr text

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean save

/-- Makes a directory. -/
def makeDir (path : System.FilePath) : BaseIO Bool := do
  match ← (IO.FS.createDir path).toBaseIO with
  | .ok _ => return true
  | .error _ => return false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean makeDir

/-- Removes files, the last one first. The function calls itself before it calls the runtime, so the
call is no tail call, and C has no argument for the world that it passes. -/
def removeAll : List System.FilePath → IO Unit
  | [] => return ()
  | path :: paths => do
    removeAll paths
    IO.FS.removeFile path

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean removeAll

/-! ## The process, the system and random bytes -/

/-- Whether the process has this number. -/
def isSelf (number : UInt32) : BaseIO Bool := return (← IO.Process.getPID) == number

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isSelf

/-- The name of the machine, or a default. -/
def hostOr (other : String) : BaseIO String := do
  match ← Std.Internal.UV.System.osGetHostname.toBaseIO with
  | .ok name => return name
  | .error _ => return other

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hostOr

/-- Adds random bytes to a list of byte arrays. -/
def withNonce (size : USize) (nonces : List ByteArray) : IO (List ByteArray) :=
  return (← IO.getRandomBytes size) :: nonces

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean withNonce

/-! ## Locks -/

/-- Enters and leaves a lock. The claim says nothing about other threads. -/
def visit (lock : Std.BaseMutex) : BaseIO Unit := do
  lock.lock
  lock.unlock

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean visit

/-- Drops a lock and makes another one. -/
def renew (_old : Std.BaseMutex) : BaseIO Std.BaseMutex := Std.BaseMutex.new

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean renew

/-- Makes two locks and keeps both. An answer has the class of a new lock and not its C++ object, so the two
calls can have the same answer. -/
def twoLocks : BaseIO (Std.BaseMutex × Std.BaseMutex) := do
  let one ← Std.BaseMutex.new
  let two ← Std.BaseMutex.new
  return (one, two)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean twoLocks

/-! ## Sockets -/

/-- The address of the other side of a connection, when there is one. A socket has an atomic count, and this
function also releases objects: it takes the answer of the call apart. -/
def peer (socket : Std.Internal.UV.TCP.Socket) : BaseIO (Option Std.Net.SocketAddress) := do
  match ← socket.getPeerName.toBaseIO with
  | .ok address => return some address
  | .error _ => return none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean peer

/-! ## Claims and reports -/

example := (log.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

example := (visit.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

/-- A switch whose relation gives no answer, behind a name. -/
def silent : CertiLean.Source.Model.Externs := .tables .none

/-- What the report says about the runs that a claim with foreign calls covers, at every relation of answers. -/
def everyCoverage : String :=
  "; the claim holds for every relation between a foreign call and its answers: it covers the runs in \
    which each foreign call returns a value of its declared result type and changes nothing else that \
    Lean code reads"

/-- What it says of a claim about one relation. -/
def oneCoverage : String :=
  "; the claim is about one relation between the foreign calls and their answers: it covers the runs in \
    which each foreign call returns an answer of this relation and changes nothing else that Lean code \
    reads"

run_meta do
  let env ← getEnv
  let functions : List (Name × String) := [(``variableOr, "lean_io_getenv"),
    (``elapsed, "lean_io_mono_ms_now"), (``log, "lean_io_prim_handle_put_str"),
    (``save, "lean_io_prim_handle_mk"), (``makeDir, "lean_io_create_dir"),
    (``removeAll, "lean_io_remove_file"),
    (``isSelf, "lean_io_process_get_pid"), (``hostOr, "lean_uv_os_gethostname"),
    (``withNonce, "lean_io_get_random_bytes"), (``visit, "lean_io_basemutex_lock"),
    (``renew, "lean_io_basemutex_new"), (``twoLocks, "lean_io_basemutex_new"),
    (``peer, "lean_uv_tcp_getpeername")]
  for (function, symbol) in functions do
    -- The report names the C function among the trusted ones.
    let (externs, _, _) ← CertiLeanCertify.implementationCallees function
    unless externs.any (·.2 == some symbol) do
      throwError "{function}: {symbol} is not among the external functions"
    -- It states the coverage, and no premise names the relation of the answers.
    let claim := function ++ `certified.refines
    let some info := env.find? claim | throwError "{claim} is missing"
    let (premises?, scope) := CertiLeanCertify.claimReport env claim
    let says (scope text : String) : Bool := (scope.splitOn text).length == 2
    unless says scope everyCoverage && !says scope oneCoverage do throwError "{claim}: {scope}"
    if (premises?.getD #[]).contains CertiLeanCertify.fixedAnswersPremise then
      throwError "{claim}: {premises?}"
    unless (CertiLeanCertify.unlistedPremises env claim info.type).isEmpty do
      throwError "{claim}: {CertiLeanCertify.unlistedPremises env claim info.type}"
    -- The same statement about the relation without answers says nothing about these calls. The report
    -- lists that, also under a quantifier that it does not use, and with the relation behind a name.
    unless Answers.quantified info.type do throwError "{claim} is not about every relation of answers"
    let alone := info.type.bindingBody!.instantiate1 Answers.emptyE
    let unused := Expr.forallE `gives Answers.typeE alone .default
    let named := info.type.replace fun e => if Answers.tablesOn e then some (mkConst ``silent) else none
    let one := mkApp (mkConst claim) Answers.emptyE
    let under := mkLambda `gives .default Answers.typeE one
    for (changed, proof) in [(alone, one), (unused, under), (named, under)] do
      let premises := CertiLeanCertify.unlistedPremises env claim changed
      unless premises == #[CertiLeanCertify.fixedAnswersPremise] do
        throwError "{claim} about one relation of answers is reported with {premises}"
      -- The report of this theorem has the premise, and its scope does not speak of every relation.
      let single := function ++ `certified.single
      withoutModifyingEnv do
        addDecl <| .thmDecl { name := single, levelParams := [], type := changed, value := proof }
        let (premises?, scope) := CertiLeanCertify.claimReport (← getEnv) single
        unless (premises?.getD #[]).contains CertiLeanCertify.fixedAnswersPremise do
          throwError "{single}: {premises?}"
        unless says scope oneCoverage && !says scope everyCoverage do throwError "{single}: {scope}"
    -- So does a definition of certify with such a relation in its value.
    let inner := function ++ `certified.oneRelation
    withoutModifyingEnv do
      addDecl <| .defnDecl { name := inner, levelParams := [], type := mkSort .zero, value := alone,
                             hints := .abbrev, safety := .safe }
      unless Answers.fixed (← getEnv) (mkConst inner) do
        throwError "the relation of answers in the value of {inner} is not seen"
    -- At the memories of the program nothing is left to ask of a caller.
    let reached := (CertiLeanCertify.claimReport env (function ++ `certified.refines_reached)).1
    unless reached == some #[] do throwError "{function}, reached: {reached}"

end CertiLeanTest.Certify.CountedForeign
