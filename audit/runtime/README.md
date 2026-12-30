# The runtime library beside its contracts

The claims of CertiLean assume contracts for the functions of Lean's runtime ([TRUST.md](../../docs/TRUST.md)). These
programs compare some of the contracts with the library that the Lean toolchain ships and with its C++ sources. They are
tests: they can find an error in a contract, and they prove nothing. Run them from the root of a built repository, on
Linux x86-64:

    bash audit/runtime/run.sh [SRC_RUNTIME]
    bash audit/runtime/run.sh --headers

The second command runs only the header comparison. [HeaderBodies.lean](HeaderBodies.lean)
renders integer-only Clight functions from the header definitions. [headers.c](headers.c) checks
their C signatures and compares their outputs with the installed `lean.h`. It exhausts byte inputs
and samples wider words at sign and shift boundaries. Both sides run under the same compiler
with `-fwrapv`. Seven object accessors check array, scalar array and string field offsets
from the inline rows against C `offsetof` and the contents or addresses returned by `lean.h`.
See [results/headers.txt](results/headers.txt).

`SRC_RUNTIME` is the folder `src/runtime` of a checkout of Lean at the revision of the toolchain. Without it the last
comparison is left out. A run takes about a minute and replaces the files in `results`, which name the version of Lean.

- [`calls.c`](calls.c) with the cases of [`cases.h`](cases.h) calls the C functions of the table of foreign calls
  (`Source.Model.foreignCalls`, printed by [`Rows.lean`](Rows.lean)), except the entries checked by `tasks.c` and `values.c`. It takes
  object arguments at the counts 1, 2 and 0 (persistent). It checks that the answer is a tree of new objects of the
  declared shape, each with count 1, or a string argument with one more reference. A borrowed argument must keep its
  count and its contents, an owned one must lose one reference, and no other live object may change. The result is
  [`results/calls.txt`](results/calls.txt).
- [`references.c`](references.c) does the same for the reads and writes of references, and for the last release of a
  reference, a file and each kind of lock, at the counts 1, 2 and 3, for persistent and for thread-shared objects, with
  and without the task manager. The result is [`results/references.txt`](results/references.txt).
- [`tasks.c`](tasks.c) calls the nine functions of the table on tasks and promises, `IO.Promise.resolve`,
  `Promise.result?`, and the four functions that return the value of a task, with captured values and results of each
  kind of count. It checks the counts, the new task and the value that a promise gives its task. While it reads the
  counts, one of its tasks holds the only worker thread. The functions that wait are called at tasks that have their
  value and at some that the worker thread finishes after a short sleep, so that the call has mostly begun to wait. It
  also starts and ends work of the event loop: timers, signals, random bytes, the names and addresses of this machine,
  and sockets that have no connection. It checks the counts of the handle and of the promise, and the value that the
  loop gives. At last it runs `lean_mark_mt` and `lean_mark_persistent`, each on 20,000 random graphs of objects with
  finished tasks among them, and the calls that no contract describes because they run the closure at once. The result
  is [`results/tasks.txt`](results/tasks.txt).
- [`values.c`](values.c) checks modular products, including zero moduli and products above the word bound.
  It also checks expression and level metadata against Lean's object layout and calls the comparison, hashing
  and printing functions on these objects. See [`results/values.txt`](results/values.txt).
- [`sources.py`](sources.py) reads the sources. It compares the C types of each function with those of its contract, and
  it lists the global and thread-local variables that each function can reach. It follows calls by name, so a chain of
  calls in its list is a possible one. The result is [`results/sources.txt`](results/sources.txt).

What the programs do not compare:

- Eight functions have no call. `Std.Condvar.wait` waits for another thread, `bind` and `listen` of a TCP socket and
  `bind`, `connect`, `recv` and `waitReadable` of a UDP socket would open a port, and `setMembership` would join a group.
- `accept`, `waitAcceptable`, `recv?`, `waitReadable` and `shutdown` of a TCP socket are compared at their errors alone,
  and `send` of both sockets at its errors and at an empty array. Another promise of theirs needs a connection or a port.
- The answers are compared with the declared shape, and not with the state of the system. The contracts do not say which
  answers a system gives.
- Except for the calls that wait for a task and those on the event loop, none runs beside another thread that changes the
  same objects. No call is made in a callback of the event loop.
