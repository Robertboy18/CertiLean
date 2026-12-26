# The runtime library beside its contracts

The claims of CertiLean assume contracts for the functions of Lean's runtime ([TRUST.md](../../docs/TRUST.md)). These
programs compare some of the contracts with the library that the Lean toolchain ships and with its C++ sources. They are
tests: they can find an error in a contract, and they prove nothing. Run them from the root of a built repository, on
Linux x86-64:

    bash audit/runtime/run.sh [SRC_RUNTIME]

`SRC_RUNTIME` is the folder `src/runtime` of a checkout of Lean at the revision of the toolchain. Without it the last
comparison is left out. A run takes about a minute and replaces the files in `results`, which name the version of Lean.

- [`calls.c`](calls.c) with the cases of [`cases.h`](cases.h) calls the C functions of the table of foreign calls
  (`Source.Model.foreignCalls`, printed by [`Rows.lean`](Rows.lean)). It takes object arguments at the counts 1, 2 and 0
  (persistent). It checks that the answer is a tree of new objects of the declared shape, each with count 1, or a string
  argument with one more reference. A borrowed argument must keep its count and its contents, an owned one must lose one
  reference, and no other live object may change. The result is [`results/calls.txt`](results/calls.txt).
- [`references.c`](references.c) does the same for the reads and writes of references, and for the last release of a
  reference, a file and each kind of lock, at the counts 1, 2 and 3, for persistent and for thread-shared objects, with
  and without the task manager. The result is [`results/references.txt`](results/references.txt).
- [`sources.py`](sources.py) reads the sources. It compares the C types of each function with those of its contract, and
  it lists the global and thread-local variables that each function can reach. It follows calls by name, so a chain of
  calls in its list is a possible one. The result is [`results/sources.txt`](results/sources.txt).

What the programs do not compare:

- Six functions have no call: `Std.Condvar.wait` waits for another thread, and `bind`, `listen` and `connect` of the
  sockets and `setMembership` would open a port or join a group.
- The answers are compared with the declared shape, and not with the state of the system. The contracts do not say which
  answers a system gives.
- No call runs beside another thread, and none is made in a callback of the event loop.
