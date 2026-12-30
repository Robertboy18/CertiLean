/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.CallTable
public import CertiLean.Source.Claim.ForeignTable
public import Init.Data.UInt.Modular

/-! # The table of foreign calls that only allocate their answer

`foreignCalls` lists the functions of Lean 4.37.0's runtime whose C text does only this to the heap:
it reads the arguments, allocates the answer, takes one reference to each string that the answer
shares, and releases an owned argument, or gives it to the task that it starts or to the event loop. The
rows come from the `extern` declarations (`foreign_calls%`). The list itself comes from reading each C
function, in `src/runtime`:

* io.cpp: `lean_io_initializing` 90, `lean_chmod` 399, `lean_io_prim_handle_mk` 412, the locks of a
  file 509, 519, 533, `lean_io_prim_handle_is_tty` 545, `flush` 573, `rewind` 583, `truncate` 593,
  `read` 607, `write` 632, `get_line` 658, `put_str` 684, `lean_get_current_time` 696, the Windows time
  zones 713, 830, the monotonic clocks 869, 877, `lean_io_get_random_bytes` 885, the heartbeats 983, 988,
  `lean_io_getenv` 1005, `lean_io_realpath` 1043, `lean_io_metadata` 1172, `lean_io_symlink_metadata`
  1189, `lean_io_create_dir` 1210, `lean_io_remove_dir` 1226, `lean_io_rename` 1238,
  `lean_io_rename_if_new` 1269, `lean_io_hard_link` 1303, `lean_io_create_tempfile` 1323,
  `lean_io_create_tempdir` 1378, `lean_io_remove_file` 1422, `lean_io_app_path` 1437,
  `lean_io_current_dir` 1489, and `lean_io_check_canceled` 1648, which reads the cancel flag of the task that
  runs and whether the task manager shuts down (object.cpp:1305).
* process.cpp: the current directory 59, 68, the process and thread numbers 76, 81.
* mutex.cpp: `new`, `lock`, `try_lock` and `unlock` of each lock 25-145, and the condition variables
  54-75. A lock changes only the C++ object behind the handle.
* uv/system.cpp 30-477; uv/event_loop.cpp 90, 118; uv/net_addr.cpp 212; uv/dns.cpp 52, 129; uv/timer.cpp 88-227;
  uv/signal.cpp 96-248.
* uv/tcp.cpp 73-776 and uv/udp.cpp 57-499.
* tasks: `lean_io_as_task` io.cpp:1619, `lean_io_map_task` 1633 and `lean_io_bind_task` 1641, the inline
  functions `lean_task_spawn` lean.h:1626, `lean_task_bind` 1631 and `lean_task_map` 1634,
  `lean_io_promise_new` object.cpp:1358, `lean_io_cancel` io.cpp:1652, which sets a flag of the task manager
  (object.cpp:1095), and `lean_io_get_task_state` io.cpp:1657, which reads its data under its lock (object.cpp:1106).

**A function that starts a task** (`lean_task_spawn_core` object.cpp:1210, `lean_task_map_core` 1232,
`lean_task_bind_core` 1294) puts its owned arguments into a closure, gives all that they reach thread-shared counts
(`lean_mark_mt`, `alloc_task` 1190) and returns a new task without a value. The closure and the data of the task manager
are not in the heap of the model. The rows cover only the calls that do this. A call has another effect, and no step
here, when the program has no task manager, or when `sync` is set and the task that it waits for has a value: then the
closure runs before the call returns.

**A function that starts work of the event loop** returns a new promise with an atomic count (`mk_mt_promise`,
uv/util.h:76). It also takes references for the loop, one to the promise and often one to the handle, and the thread of
the loop gives the promise its value later. A few functions do so themselves when the value is there: `accept`
uv/tcp.cpp:424 and `waitAcceptable` 533. The step of a row is the new promise with its task. The references that the
loop takes and the value are changes of other threads after it (`CallFamily.concurrent`), and so is what a function
that ends such work drops (`ForeignCall.endsWork`).

`Timer.next` and `Signal.next` can also return the promise that the loop already has. This is no new object, so no
row has this answer, and a claim says nothing about a run with such a call.

**`send`** of a socket (uv/tcp.cpp:136, uv/udp.cpp:125) takes over an array of byte arrays. An empty one it
releases, and it gives the promise its value itself. Another array goes to the loop with thread-shared counts, and
the loop releases it when the bytes are sent, or the function does so at once when that cannot start. Without memory
for the request, or at a buffer of 4 GiB or more, the array is released and keeps the kind of its counts. So the
inputs of an answer say which of the two the call does with the array (`ForeignParam.sent`), and a release after the
array went to the loop is a change of another thread.

The standard streams are not in the table. The functions that resolve a promise, return its task or wait for a task
have exact steps of their own (`PromiseOp`, `WaitOp`).
`lean_io_read_dir` (io.cpp:1105) is not in the table because of its answer for an empty directory: the
empty array that the runtime stores (object.cpp:512, 2976), a persistent object, where a row allocates
a new object with one owner.

The arithmetic and kernel rows read their arguments and return an unboxed
word or a fresh string. See lean.h:1889, 2376 and 3724, kernel/expr.cpp:96,
110 and 368, kernel/expr_eq_fn.cpp:115 and 119, kernel/level.cpp:42 and 145,
library/expr_lt.cpp:75 and 79 and library/print.cpp:304. A normal return
from either metadata constructor requires a small range or depth. The
argument is then immediate. Budgeted equality can observe sharing and is
excluded. The answer relation specifies the results of opaque operations.

A row does not say in which order the function allocates the objects of its answer, or what it allocates for
its own use and frees again, such as the C++ string of a path. The contract of the C function leaves both open
(`Contract.foreignEntry`).
-/

@[expose] public section

namespace CertiLean.Source.Model

open CertiLean.Runtime

/-- The error values of `IO`: the path of a file error may be a string of the caller. -/
def Shape.ioError : Shape := foreign_shape% IO.Error

/-- **The rows**, from the extern declarations of the toolchain. The C types of a row are those with which the C
code of a module declares the function (`Contract.foreignSpec`). They fit the runtime's definition in one of two
ways:

* **The types are the same** except for the following two signedness differences.
* **Two rows fit only by the ABI**: the runtime has the signed type of the same width. They are the priority of
  `Std.Internal.UV.System.osSetPriority`, which is `uint64_t` here and `int64_t` at uv/system.cpp:334, and the
  backlog of `Std.Internal.UV.TCP.Socket.listen`, which is `uint32_t` here and `int32_t` at uv/tcp.cpp:364. That the
  function reads the same bits is an assumption about the calling convention of Linux x86-64 (docs/TRUST.md). In
  CompCert's semantics the two types of such a function differ.

`audit/runtime/sources.py` compares the types with the sources. -/
def foreignCalls : List ForeignCall := foreign_calls% [
  IO.getEnv, Std.Time.Timestamp.now, System.FilePath.metadata, IO.FS.realPath,
  System.FilePath.symlinkMetadata, IO.Prim.setAccessRights,
  IO.FS.createDir, IO.FS.removeDir, IO.FS.removeFile, IO.FS.rename, IO.FS.renameIfNew,
  IO.FS.hardLink, IO.FS.createTempFile, IO.FS.createTempDir, IO.appPath, IO.currentDir,
  IO.Process.getCurrentDir, IO.Process.setCurrentDir, IO.Process.getPID, IO.getTID,
  IO.initializing, IO.checkCanceled, IO.monoMsNow, IO.monoNanosNow,
  IO.getNumHeartbeats, IO.setNumHeartbeats, IO.getRandomBytes,
  Std.Time.Database.Windows.getNextTransition,
  Std.Time.Database.Windows.getLocalTimeZoneIdentifierAt, IO.FS.Handle.mk, IO.FS.Handle.lock,
  IO.FS.Handle.tryLock, IO.FS.Handle.unlock, IO.FS.Handle.isTty, IO.FS.Handle.flush,
  IO.FS.Handle.rewind, IO.FS.Handle.truncate, IO.FS.Handle.read, IO.FS.Handle.write,
  IO.FS.Handle.getLine, IO.FS.Handle.putStr, Std.BaseMutex.new, Std.BaseMutex.lock,
  Std.BaseMutex.tryLock, Std.BaseMutex.unlock, Std.Condvar.new, Std.Condvar.wait,
  Std.Condvar.notifyOne, Std.Condvar.notifyAll, Std.BaseRecursiveMutex.new,
  Std.BaseRecursiveMutex.lock, Std.BaseRecursiveMutex.tryLock, Std.BaseRecursiveMutex.unlock,
  Std.BaseSharedMutex.new, Std.BaseSharedMutex.write, Std.BaseSharedMutex.tryWrite,
  Std.BaseSharedMutex.unlockWrite, Std.BaseSharedMutex.read, Std.BaseSharedMutex.tryRead,
  Std.BaseSharedMutex.unlockRead, Std.Internal.UV.Loop.configure, Std.Internal.UV.Loop.alive,
  Std.Net.interfaceAddresses, Std.Internal.UV.System.getProcessTitle,
  Std.Internal.UV.System.setProcessTitle, Std.Internal.UV.System.uptime,
  Std.Internal.UV.System.osGetPid, Std.Internal.UV.System.osGetPpid,
  Std.Internal.UV.System.cpuInfo, Std.Internal.UV.System.cwd, Std.Internal.UV.System.chdir,
  Std.Internal.UV.System.osHomedir, Std.Internal.UV.System.osTmpdir,
  Std.Internal.UV.System.osGetPasswd, Std.Internal.UV.System.osGetGroup,
  Std.Internal.UV.System.osEnviron, Std.Internal.UV.System.osGetenv,
  Std.Internal.UV.System.osSetenv, Std.Internal.UV.System.osUnsetenv,
  Std.Internal.UV.System.osGetHostname, Std.Internal.UV.System.osGetPriority,
  -- fits only by the ABI: the runtime has a signed priority
  Std.Internal.UV.System.osSetPriority,
  Std.Internal.UV.System.osUname,
  Std.Internal.UV.System.hrtime, Std.Internal.UV.System.getrusage, Std.Internal.UV.System.exePath,
  Std.Internal.UV.System.freeMemory, Std.Internal.UV.System.totalMemory,
  Std.Internal.UV.System.constrainedMemory, Std.Internal.UV.System.availableMemory,
  Std.Internal.UV.TCP.Socket.new, Std.Internal.UV.TCP.Socket.bind,
  -- fits only by the ABI: the runtime has a signed backlog
  Std.Internal.UV.TCP.Socket.listen,
  Std.Internal.UV.TCP.Socket.tryAccept,
  Std.Internal.UV.TCP.Socket.getPeerName, Std.Internal.UV.TCP.Socket.getSockName,
  Std.Internal.UV.TCP.Socket.noDelay, Std.Internal.UV.TCP.Socket.keepAlive,
  Std.Internal.UV.UDP.Socket.new, Std.Internal.UV.UDP.Socket.bind,
  Std.Internal.UV.UDP.Socket.connect, Std.Internal.UV.UDP.Socket.getPeerName,
  Std.Internal.UV.UDP.Socket.getSockName, Std.Internal.UV.UDP.Socket.setBroadcast,
  Std.Internal.UV.UDP.Socket.setMulticastLoop, Std.Internal.UV.UDP.Socket.setMulticastTTL,
  Std.Internal.UV.UDP.Socket.setMembership, Std.Internal.UV.UDP.Socket.setMulticastInterface,
  Std.Internal.UV.UDP.Socket.setTTL,
  Task.spawn, Task.map, Task.bind, BaseIO.asTask, BaseIO.mapTask, BaseIO.bindTask, IO.Promise.new,
  IO.cancel, IO.getTaskState,
  Std.Internal.UV.System.random, Std.Internal.UV.DNS.getAddrInfo, Std.Internal.UV.DNS.getNameInfo,
  Std.Internal.UV.Timer.mk, Std.Internal.UV.Timer.next, Std.Internal.UV.Timer.reset,
  Std.Internal.UV.Timer.stop, Std.Internal.UV.Timer.cancel, Std.Internal.UV.Signal.mk,
  Std.Internal.UV.Signal.next, Std.Internal.UV.Signal.stop, Std.Internal.UV.Signal.cancel,
  Std.Internal.UV.TCP.Socket.connect, Std.Internal.UV.TCP.Socket.send, Std.Internal.UV.TCP.Socket.recv?,
  Std.Internal.UV.TCP.Socket.waitReadable, Std.Internal.UV.TCP.Socket.cancelRecv,
  Std.Internal.UV.TCP.Socket.accept, Std.Internal.UV.TCP.Socket.waitAcceptable,
  Std.Internal.UV.TCP.Socket.cancelAccept, Std.Internal.UV.TCP.Socket.shutdown,
  Std.Internal.UV.TCP.Socket.close, Std.Internal.UV.UDP.Socket.send, Std.Internal.UV.UDP.Socket.recv,
  Std.Internal.UV.UDP.Socket.waitReadable, Std.Internal.UV.UDP.Socket.cancelRecv,
  UInt64.mulMod, Lean.Literal.natHash, Lean.Expr.data, Lean.Expr.mkData, Lean.Expr.mkAppData,
  Lean.Expr.dbgToString, Lean.Expr.eqv, Lean.Expr.equal, Lean.Expr.hasLooseBVar, Lean.Expr.lt, Lean.Expr.quickLt,
  Lean.Level.mkData, Lean.Level.beq]

end CertiLean.Source.Model
