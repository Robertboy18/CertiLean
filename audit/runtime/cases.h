// The cases of calls.c: the branches of the C text that a normal user can reach without opening a port.
// Every case starts from the same files, in the new directory of the program and nowhere else.
#define PRE "cd \"${CMPDIR:?}\" || exit 9 ; case \"$PWD\" in */certilean-calls.*) ;; *) exit 9 ;; esac ; chmod -R u+rwx . ; rm -rf ./* ; mkdir t d e full ; echo x > full/f ; printf 'hello\\nworld' > a ; : > empty ; ln -s a l ; ln -s loop loop ; mkdir shut ; chmod 000 shut ; touch no ; chmod 000 no"
#define R(f, note, want, ...) run(f, note, PRE, want, ##__VA_ARGS__, END)
#define N(f, note, want, ...) run(f, note, 0, want, ##__VA_ARGS__, END)
static void files(void) {
  R("IO.getEnv", "present", "any", "s:HOME");
  R("IO.getEnv", "absent", "any", "s:NO_SUCH_NAME");
  R("IO.getEnv", "empty key", "any", "s:");
  R("IO.getEnv", "key with =", "any", "s:HO=ME");
  R("IO.getEnv", "key with NUL", "any", "z:HOME|x");
  R("IO.getEnv", "value that is not UTF-8", "any", "s:BADTEXT");
  R("Std.Time.Timestamp.now", "", "ok");
  const char *stats[] = {"System.FilePath.metadata", "System.FilePath.symlinkMetadata"};
  for (int i = 0; i < 2; i++) {
    R(stats[i], "file", "ok", "s:a"); R(stats[i], "directory", "ok", "s:d"); R(stats[i], "link", "ok", "s:l");
    R(stats[i], "device", "ok", "s:/dev/null"); R(stats[i], "no such file", "err", "s:none");
    R(stats[i], "NUL", "err", "z:a|b"); R(stats[i], "through a file", "err", "s:a/b");
    R(stats[i], "no permission", "err", "s:shut/x"); R(stats[i], "loop", "any", "s:loop");
    R(stats[i], "loop of links", "err", "s:loop/x");
  }
  R("IO.FS.realPath", "file", "ok", "s:a"); R("IO.FS.realPath", "link", "ok", "s:l");
  R("IO.FS.realPath", "no such file", "err", "s:none"); R("IO.FS.realPath", "NUL", "err", "z:a|b");
  R("IO.Prim.setAccessRights", "file", "ok", "s:a", "u:384"); R("IO.Prim.setAccessRights", "no such file", "err", "s:none", "u:0");
  R("IO.Prim.setAccessRights", "NUL", "err", "z:a|", "u:0");
  R("IO.FS.createDir", "new", "ok", "s:new"); R("IO.FS.createDir", "exists", "err", "s:d");
  R("IO.FS.createDir", "no parent", "err", "s:none/x"); R("IO.FS.createDir", "NUL", "err", "z:x|");
  R("IO.FS.createDir", "read only file system", "err", "s:/proc/x");
  R("IO.FS.removeDir", "empty", "ok", "s:d"); R("IO.FS.removeDir", "not empty", "err", "s:full");
  R("IO.FS.removeDir", "a file", "err", "s:a"); R("IO.FS.removeDir", "NUL", "err", "z:d|"); R("IO.FS.removeDir", "itself", "err", "s:.");
  R("IO.FS.removeFile", "file", "ok", "s:a"); R("IO.FS.removeFile", "a directory", "err", "s:d");
  R("IO.FS.removeFile", "no such file", "err", "s:none"); R("IO.FS.removeFile", "NUL", "err", "z:a|");
  const char *moves[] = {"IO.FS.rename", "IO.FS.renameIfNew", "IO.FS.hardLink"};
  for (int i = 0; i < 3; i++) {
    R(moves[i], "new name", "ok", "s:a", "s:b"); R(moves[i], "no such file", "err", "s:none", "s:b");
    R(moves[i], "name in use", i == 0 ? "ok" : "err", "s:a", "s:empty"); R(moves[i], "NUL first", "err", "z:a|", "s:b");
    R(moves[i], "NUL second", "err", "s:a", "z:b|"); R(moves[i], "over a directory", "err", "s:a", "s:d");
    R(moves[i], "other device", "err", "s:a", "s:/dev/shm/none/x");
  }
  run("IO.FS.createTempFile", "", PRE, "ok", END);
  R("IO.FS.createTempDir", "", "ok");
  R("IO.appPath", "", "ok"); R("IO.currentDir", "", "ok"); R("IO.Process.getCurrentDir", "", "ok");
  R("IO.Process.setCurrentDir", "here", "ok", "s:."); R("IO.Process.setCurrentDir", "no such directory", "err", "s:none");
  R("IO.Process.setCurrentDir", "a file", "err", "s:a"); R("IO.Process.setCurrentDir", "NUL is not checked", "ok", "z:.|x");
}
static void system_(void) {
  N("IO.Process.getPID", "", "ok"); N("IO.getTID", "", "ok"); N("IO.initializing", "", "ok"); N("IO.checkCanceled", "", "ok");
  N("IO.monoMsNow", "", "ok"); N("IO.monoNanosNow", "", "ok");
  N("IO.getNumHeartbeats", "", "ok"); N("IO.setNumHeartbeats", "small", "ok", "n:5"); N("IO.setNumHeartbeats", "zero", "ok", "n:0");
  N("IO.getRandomBytes", "none", "ok", "u:0"); N("IO.getRandomBytes", "some", "ok", "u:100");
  N("IO.getRandomBytes", "too many", "err", "u:0xffffffffffffffff");
  N("Std.Time.Database.Windows.getNextTransition", "not on Windows", "err", "s:Europe/Paris", "u:0", "u:1");
  N("Std.Time.Database.Windows.getLocalTimeZoneIdentifierAt", "not on Windows", "err", "u:0");
}
static void handles(void) {
  const char *mk = "IO.FS.Handle.mk";
  R(mk, "read", "ok", "s:a", "u:0"); R(mk, "write", "ok", "s:b", "u:1"); R(mk, "write new", "ok", "s:b", "u:2");
  R(mk, "read and write", "ok", "s:a", "u:3"); R(mk, "append", "ok", "s:a", "u:4");
  R(mk, "write new on a file", "err", "s:a", "u:2"); R(mk, "no such file", "err", "s:none", "u:0"); R(mk, "NUL", "err", "z:a|", "u:0");
  R(mk, "no permission", "err", "s:no", "u:0"); R(mk, "a directory", "err", "s:d", "u:1");
  R("IO.FS.Handle.lock", "shared", "ok", "h:0,a", "u:0"); R("IO.FS.Handle.lock", "exclusive", "ok", "h:3,a", "u:1");
  R("IO.FS.Handle.tryLock", "free", "ok", "h:3,a", "u:1"); R("IO.FS.Handle.tryLock", "shared", "ok", "h:0,a", "u:0");
  R("IO.FS.Handle.unlock", "", "ok", "h:3,a");
  R("IO.FS.Handle.isTty", "file", "ok", "h:0,a");
  R("IO.FS.Handle.flush", "file", "ok", "h:1,b"); R("IO.FS.Handle.flush", "read only", "any", "h:0,a");
  R("IO.FS.Handle.rewind", "file", "ok", "h:0,a");
  R("IO.FS.Handle.truncate", "file", "ok", "h:3,a"); R("IO.FS.Handle.truncate", "read only", "err", "h:0,a");
  R("IO.FS.Handle.read", "some", "ok", "h:0,a", "u:4"); R("IO.FS.Handle.read", "past the end", "ok", "h:0,a", "u:100");
  R("IO.FS.Handle.read", "end of file", "ok", "h:0,empty", "u:4"); R("IO.FS.Handle.read", "zero", "any", "h:0,a", "u:0");
  R("IO.FS.Handle.read", "write only", "err", "h:1,b", "u:4"); R("IO.FS.Handle.read", "a directory", "err", "h:0,d", "u:4");
  R("IO.FS.Handle.write", "bytes", "ok", "h:1,b", "b:data"); R("IO.FS.Handle.write", "read only", "err", "h:0,a", "b:data");
  R("IO.FS.Handle.write", "none", "ok", "h:1,b", "b:");
  R("IO.FS.Handle.getLine", "line", "ok", "h:0,a"); R("IO.FS.Handle.getLine", "end of file", "ok", "h:0,empty");
  R("IO.FS.Handle.getLine", "write only", "err", "h:1,b"); R("IO.FS.Handle.getLine", "a directory", "err", "h:0,d");
  run("IO.FS.Handle.getLine", "text that is not UTF-8", PRE " ; printf '\\377\\376x\\n' > bad", "ok", "h:0,bad", END);
  R("IO.FS.Handle.putStr", "text", "ok", "h:1,b", "s:text"); R("IO.FS.Handle.putStr", "read only", "err", "h:0,a", "s:text");
  R("IO.FS.Handle.putStr", "empty", "ok", "h:1,b", "s:");
}
static void locks(void) {
  N("Std.BaseMutex.new", "", "ok"); N("Std.BaseMutex.lock", "free", "ok", "m:f");
  N("Std.BaseMutex.tryLock", "free", "ok", "m:f"); N("Std.BaseMutex.tryLock", "locked", "ok", "m:l"); N("Std.BaseMutex.unlock", "", "ok", "m:l");
  N("Std.Condvar.new", "", "ok"); N("Std.Condvar.notifyOne", "no waiter", "ok", "c:"); N("Std.Condvar.notifyAll", "no waiter", "ok", "c:");
  N("Std.BaseRecursiveMutex.new", "", "ok"); N("Std.BaseRecursiveMutex.lock", "free", "ok", "r:f"); N("Std.BaseRecursiveMutex.lock", "again", "ok", "r:l");
  N("Std.BaseRecursiveMutex.tryLock", "free", "ok", "r:f"); N("Std.BaseRecursiveMutex.tryLock", "again", "ok", "r:l"); N("Std.BaseRecursiveMutex.unlock", "", "ok", "r:l");
  N("Std.BaseSharedMutex.new", "", "ok"); N("Std.BaseSharedMutex.write", "free", "ok", "q:f"); N("Std.BaseSharedMutex.tryWrite", "free", "ok", "q:f");
  N("Std.BaseSharedMutex.tryWrite", "read by one", "ok", "q:r"); N("Std.BaseSharedMutex.unlockWrite", "", "ok", "q:w");
  N("Std.BaseSharedMutex.read", "free", "ok", "q:f"); N("Std.BaseSharedMutex.tryRead", "free", "ok", "q:f"); N("Std.BaseSharedMutex.tryRead", "written", "ok", "q:w");
  N("Std.BaseSharedMutex.unlockRead", "", "ok", "q:r");
}
static void uv(void) {
#define P "Std.Internal.UV.System."
  N("Std.Internal.UV.Loop.configure", "plain", "ok", "L:00"); N("Std.Internal.UV.Loop.alive", "", "ok");
  N("Std.Net.interfaceAddresses", "", "ok");
  N(P "getProcessTitle", "", "any"); N(P "setProcessTitle", "", "any", "s:compare"); N(P "setProcessTitle", "NUL", "any", "z:a|b");
  N(P "uptime", "", "ok"); N(P "osGetPid", "", "ok"); N(P "osGetPpid", "", "ok"); N(P "cpuInfo", "", "ok"); N(P "cwd", "", "ok");
  R(P "chdir", "here", "ok", "s:."); R(P "chdir", "no such directory", "err", "s:none"); R(P "chdir", "NUL", "any", "z:.|x");
  N(P "osHomedir", "", "ok"); N(P "osTmpdir", "", "ok"); N(P "osGetPasswd", "", "ok");
  N(P "osGetGroup", "known", "ok", "n:0"); N(P "osGetGroup", "unknown", "any", "n:4000000000"); N(P "osGetGroup", "too large", "err", "n:123456789012345678901234567890");
  N(P "osEnviron", "", "ok"); N(P "osGetenv", "present", "ok", "s:HOME"); N(P "osGetenv", "absent", "ok", "s:NO_SUCH_NAME");
  N(P "osGetenv", "empty key", "any", "s:"); N(P "osGetenv", "NUL", "any", "z:HOME|x");
  N(P "osSetenv", "", "ok", "s:COMPARE", "s:1"); N(P "osSetenv", "bad key", "err", "s:A=B", "s:1"); N(P "osSetenv", "NUL", "any", "s:A", "z:1|2");
  N(P "osUnsetenv", "", "ok", "s:COMPARE"); N(P "osUnsetenv", "bad key", "err", "s:A=B"); N(P "osUnsetenv", "NUL", "any", "z:A|");
  N(P "osGetHostname", "", "ok"); N(P "osGetPriority", "self", "ok", "u:0"); N(P "osGetPriority", "no such process", "err", "u:4000000");
  N(P "osGetPriority", "out of range", "err", "u:0xffffffffffff"); N(P "osSetPriority", "own priority", "ok", "u:0", "u:19");
  N(P "osSetPriority", "out of range", "err", "u:0", "u:1000"); N(P "osSetPriority", "process out of range", "err", "u:0xffffffffffff", "u:0");
  N(P "osSetPriority", "higher", "err", "u:0", "u:0xffffffffffffffec");
  N(P "osUname", "", "ok"); N(P "hrtime", "", "ok"); N(P "getrusage", "", "ok"); N(P "exePath", "", "ok"); N(P "freeMemory", "", "ok");
  N(P "totalMemory", "", "ok"); N(P "constrainedMemory", "", "ok"); N(P "availableMemory", "", "ok");
#define TCP "Std.Internal.UV.TCP.Socket."
#define UDP "Std.Internal.UV.UDP.Socket."
  N("Std.Internal.UV.Timer.mk", "once", "ok", "u:1000", "u:0"); N("Std.Internal.UV.Timer.mk", "again and again", "ok", "u:1000", "u:1");
  N("Std.Internal.UV.Timer.reset", "not running", "ok", "t:m");
  N("Std.Internal.UV.Signal.mk", "once", "ok", "u:12", "u:0"); N("Std.Internal.UV.Signal.mk", "again and again", "ok", "u:12", "u:1");
  N(TCP "new", "", "ok"); N(TCP "tryAccept", "not listening", "err", "t:t"); N(TCP "getPeerName", "not connected", "err", "t:t");
  N(TCP "getSockName", "not bound", "err", "t:t"); N(TCP "noDelay", "", "ok", "t:t"); N(TCP "keepAlive", "off", "ok", "t:t", "u:0", "u:0");
  N(TCP "keepAlive", "on", "any", "t:t", "u:1", "u:60"); N(TCP "keepAlive", "on without delay", "any", "t:t", "u:1", "u:0");
  N(UDP "new", "", "ok"); N(UDP "getPeerName", "not connected", "err", "t:u"); N(UDP "getSockName", "not bound", "err", "t:u");
  N(UDP "setBroadcast", "no descriptor", "err", "t:u", "u:1"); N(UDP "setMulticastLoop", "no descriptor", "err", "t:u", "u:1");
  N(UDP "setMulticastTTL", "no descriptor", "err", "t:u", "u:3"); N(UDP "setTTL", "no descriptor", "err", "t:u", "u:3");
  N(UDP "setMulticastTTL", "out of range", "err", "t:u", "u:300"); N(UDP "setTTL", "out of range", "err", "t:u", "u:300");
  N(UDP "setMulticastInterface", "no descriptor", "err", "t:u", "I:4:127.0.0.1");
}
static void cases(void) {
  setenv("BADTEXT", "a\377b", 1);
  char here[4096], temp[4200]; if (!getcwd(here, sizeof here)) exit(5);
  setenv("CMPDIR", here, 1); snprintf(temp, sizeof temp, "%s/t", here); setenv("TMPDIR", temp, 1);
  if (strchr(part, 'f')) files();
  if (strchr(part, 'h')) handles();
  if (strchr(part, 's')) { system_(); locks(); }
  if (strchr(part, 'u')) uv();
}
