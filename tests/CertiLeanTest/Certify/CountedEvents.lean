/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim
import CertiLeanCertify.Extern

/-!
# Programs that wait for the event loop

Timers, signals, sockets, name lookups and random bytes of the event loop. A call that starts work of the loop
returns a promise, and the thread of the loop gives it a value later. One function here starts each kind of work,
some of them wait for the value, and others end the work.

The claims hold for every interleaving with the other threads, and the loop is one of them. They say nothing about the
value that the loop gives, and none about a run where `next` returns the same promise twice.
-/

namespace CertiLeanTest.Certify.CountedEvents

open Lean
open Std.Internal.UV

/-! ## Timers and signals -/

/-- The task that has a value when the time is over. -/
def alarm (milliseconds : UInt64) : IO (Task (Option Unit)) := do
  let timer ← Timer.mk milliseconds false
  return (← timer.next).result?

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean alarm

/-- Waits until the time is over. -/
def pause (milliseconds : UInt64) : IO Unit := do
  let timer ← Timer.mk milliseconds false
  let promise ← timer.next
  discard <| IO.wait promise.result?

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pause

/-- Starts the time of a timer again and says whether that worked. -/
def restarted (timer : Timer) : BaseIO Bool := do
  match ← timer.reset.toBaseIO with
  | .ok _ => return true
  | .error _ => return false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean restarted

/-- Ends a timer. The task of its promise gets the value `none` when nothing else has the promise. -/
def silenced (timer : Timer) (forGood : Bool) : IO Unit := if forGood then timer.stop else timer.cancel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean silenced

/-- The promise that gets a value when the user interrupts the program. -/
def interrupted : IO (IO.Promise Int) := do
  let signal ← Signal.mk 2 false
  signal.next

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean interrupted

/-- Ends the wait for a signal. -/
def ignored (signal : Signal) : IO Unit := do
  signal.cancel
  signal.stop

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ignored

/-! ## Sockets -/

/-- Connects a new socket to an address and shuts it down again. -/
def visited (address : Std.Net.SocketAddress) : IO (IO.Promise (Except IO.Error Unit)) := do
  let socket ← TCP.Socket.new
  discard <| socket.connect address
  socket.shutdown

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean visited

/-- Asks whether a socket has bytes, and for the bytes. The task gets them when some arrive. -/
def received (socket : TCP.Socket) (size : UInt64) : IO (Task (Option (Except IO.Error (Option ByteArray)))) := do
  discard <| socket.waitReadable
  return (← socket.recv? size).result?

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean received

/-- Sends two buffers over a connection. -/
def told (socket : TCP.Socket) (head body : ByteArray) : IO (IO.Promise (Except IO.Error Unit)) :=
  socket.send #[head, body]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean told

/-- Sends a datagram to an address, or to the peer of the socket, and waits until the loop has sent it. -/
def posted (socket : UDP.Socket) (data : Array ByteArray) (address : Option Std.Net.SocketAddress) : IO Unit := do
  let promise ← socket.send data address
  discard <| IO.wait promise.result?

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean posted

/-- Asks a socket that listens for its next connection. -/
def guest (socket : TCP.Socket) : IO (IO.Promise (Except IO.Error TCP.Socket)) := do
  discard <| socket.waitAcceptable
  socket.accept

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean guest

/-- Ends all work on a socket and closes it. -/
def hungUp (socket : TCP.Socket) : IO Unit := do
  socket.cancelRecv
  socket.cancelAccept
  socket.close

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hungUp

/-- Asks for a datagram, or ends such a request. -/
def datagram (socket : UDP.Socket) (size : UInt64) (wait : Bool) : IO Unit := do
  if wait then
    discard <| socket.waitReadable
    discard <| socket.recv size
  else socket.cancelRecv

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean datagram

/-! ## Names and random bytes -/

/-- The addresses of a host, for any service and family. -/
def addresses (host : String) : IO (IO.Promise (Except IO.Error (Array Std.Net.IPAddr))) :=
  DNS.getAddrInfo host "" 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addresses

/-- The name of a host. The caller keeps the address. -/
def nameOf (address : @& Std.Net.SocketAddress) : IO (IO.Promise (Except IO.Error (String × String))) :=
  DNS.getNameInfo address

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nameOf

/-- Random bytes that arrive later. -/
def nonce : IO (Task (Option (Except IO.Error ByteArray))) := return (← System.random 16).result?

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nonce

/-! ## Reports -/

run_meta do
  let env ← getEnv
  let functions : List (Name × List String) := [
    (``alarm, ["lean_uv_timer_mk", "lean_uv_timer_next"]), (``pause, ["lean_uv_timer_next", "lean_io_wait"]),
    (``restarted, ["lean_uv_timer_reset"]), (``silenced, ["lean_uv_timer_stop", "lean_uv_timer_cancel"]),
    (``interrupted, ["lean_uv_signal_mk", "lean_uv_signal_next"]),
    (``ignored, ["lean_uv_signal_cancel", "lean_uv_signal_stop"]),
    (``visited, ["lean_uv_tcp_connect", "lean_uv_tcp_shutdown"]), (``told, ["lean_uv_tcp_send"]),
    (``posted, ["lean_uv_udp_send"]),
    (``received, ["lean_uv_tcp_wait_readable", "lean_uv_tcp_recv"]),
    (``guest, ["lean_uv_tcp_wait_acceptable", "lean_uv_tcp_accept"]),
    (``hungUp, ["lean_uv_tcp_cancel_recv", "lean_uv_tcp_cancel_accept", "lean_uv_tcp_close"]),
    (``datagram, ["lean_uv_udp_wait_readable", "lean_uv_udp_recv", "lean_uv_udp_cancel_recv"]),
    (``addresses, ["lean_uv_dns_get_info"]), (``nameOf, ["lean_uv_dns_get_name"]), (``nonce, ["lean_uv_random"])]
  for (function, symbols) in functions do
    -- The report names the C functions among the trusted ones.
    let (externs, _, _) ← CertiLeanCertify.implementationCallees function
    for symbol in symbols do
      unless externs.any (·.2 == some symbol) do
        throwError "{function}: {symbol} is not among the external functions"
    let claim := function ++ `certified.refines
    let some info := env.find? claim | throwError "{claim} is missing"
    unless (CertiLeanCertify.unlistedPremises env claim info.type).isEmpty do
      throwError "{claim}: {CertiLeanCertify.unlistedPremises env claim info.type}"

end CertiLeanTest.Certify.CountedEvents
