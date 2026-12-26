/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Source.Claim.ForeignTable
import CertiLean.Source.Claim.CallTable

/-! # The table of foreign calls that only allocate their answer

`foreignCalls` lists the functions of Lean 4.37.0's runtime whose C text does only this to the heap:
it reads the arguments, allocates the answer, takes one reference to each string that the answer
shares, and releases an owned argument. The rows come from the `extern` declarations
(`foreign_calls%`). The list itself comes from reading each C function, in `src/runtime`:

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
* uv/system.cpp 30-477, except `lean_uv_random`, which returns a promise; uv/event_loop.cpp 90, 118;
  uv/net_addr.cpp 212.
* uv/tcp.cpp: `new` 73, `bind` 343, `listen` 364, `try_accept` 483, `getpeername` 716, `getsockname` 738,
  `nodelay` 759, `keepalive` 776. uv/udp.cpp: `new` 57, `bind` 85, `connect` 105, `getpeername` 357,
  `getsockname` 379, and the options 400-499.

The other functions of the sockets, and those of timers and signals, start or stop work of the event
loop: they change the count of a borrowed handle or return a promise. They are not in the table, and
neither are the functions on tasks, promises and the standard streams: the model has no name for the
private part of a task that is not finished, which `lean_io_get_task_state` (io.cpp:1657) reads.
`lean_io_read_dir` (io.cpp:1105) is not in the table because of its answer for an empty directory: the
empty array that the runtime stores (object.cpp:512, 2976), a persistent object, where a row allocates
a new object with one owner.

A row does not say in which order the function allocates the objects of its answer, or what it allocates for
its own use and frees again, such as the C++ string of a path. The contract of the C function leaves both open
(`Contract.foreignEntry`).
-/

namespace CertiLean.Source.Model

open CertiLean.Runtime

/-- The error values of `IO`: the path of a file error may be a string of the caller. -/
def Shape.ioError : Shape := foreign_shape% IO.Error

/-- **The rows**, from the extern declarations of the toolchain. The C types of a row are those with which the C
code of a module declares the function (`Contract.foreignSpec`). They fit the runtime's definition in one of two
ways:

* **The types are the same** in 107 of the 109 rows.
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
  Std.Internal.UV.UDP.Socket.setTTL]

end CertiLean.Source.Model
