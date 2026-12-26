// Compare the contracts of tasks and promises with the runtime library of the Lean toolchain: the loops of
// `lean_mark_mt` (Contract.MarkRun) and `lean_mark_persistent` (MarkPersistentMemoryStep), the calls that start a task,
// make a promise or read the state of a task (Contract.foreignEntry), `resolve` and `result?` (Contract.PromiseCall), the
// calls that wait for a task (Contract.WaitCall), and the calls that start or end work of the event loop
// (Contract.foreignEntry). Prints a line for each check that fails and a summary.
// Usage: tasks DIR MANAGER, with LEAN_NUM_THREADS=1: one worker thread, which a task of this program holds while the
// counts are read. With MANAGER = managed the program starts the task manager of the runtime first. DIR is not used.
#include <lean/lean.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

extern lean_object *lean_st_mk_ref(lean_object *);
extern lean_object *lean_io_promise_new(), *lean_io_promise_resolve(lean_object *, lean_object *),
  *lean_io_promise_result_opt(lean_object *);
extern lean_object *lean_io_as_task(lean_object *, lean_object *),
  *lean_io_map_task(lean_object *, lean_object *, lean_object *, uint8_t),
  *lean_io_bind_task(lean_object *, lean_object *, lean_object *, uint8_t);
extern lean_object *lean_io_cancel(lean_object *), *lean_io_wait(lean_object *), *lean_io_wait_any(lean_object *),
  *lean_option_get_or_block(lean_object *);
extern uint8_t lean_io_get_task_state(lean_object *);
extern lean_object *lean_uv_timer_mk(uint64_t, uint8_t), *lean_uv_timer_next(lean_object *), *lean_uv_timer_reset(lean_object *),
  *lean_uv_timer_stop(lean_object *), *lean_uv_timer_cancel(lean_object *);
extern lean_object *lean_uv_signal_mk(uint32_t, uint8_t), *lean_uv_signal_next(lean_object *),
  *lean_uv_signal_stop(lean_object *), *lean_uv_signal_cancel(lean_object *);
extern lean_object *lean_uv_random(uint64_t), *lean_uv_dns_get_info(lean_object *, lean_object *, uint8_t),
  *lean_uv_dns_get_name(lean_object *);
extern lean_object *lean_uv_tcp_new(), *lean_uv_tcp_connect(lean_object *, lean_object *), *lean_uv_tcp_recv(lean_object *, uint64_t),
  *lean_uv_tcp_wait_readable(lean_object *), *lean_uv_tcp_cancel_recv(lean_object *), *lean_uv_tcp_accept(lean_object *),
  *lean_uv_tcp_wait_acceptable(lean_object *), *lean_uv_tcp_cancel_accept(lean_object *), *lean_uv_tcp_shutdown(lean_object *),
  *lean_uv_tcp_close(lean_object *), *lean_uv_udp_new(), *lean_uv_udp_cancel_recv(lean_object *),
  *lean_uv_tcp_send(lean_object *, lean_object *), *lean_uv_udp_send(lean_object *, lean_object *, lean_object *);
extern lean_object *initialize_Init(uint8_t);
extern void lean_initialize_runtime_module(), lean_io_mark_end_initialization(), lean_init_task_manager();

static int checks = 0, bad = 0;
static char where[200];
#define CHECK(c) do { checks++; if (!(c)) { bad++; if (bad < 60) printf("MISMATCH %s: %s\n", where, #c); } } while (0)

// Objects of a class of this program: every final release is counted, also one on the worker thread.
static int gone = 0;
static void probe_finalize(void *p) { (void)p; __atomic_add_fetch(&gone, 1, __ATOMIC_SEQ_CST); }
static void probe_foreach(void *p, lean_object *f) { (void)p; (void)f; }
static lean_external_class *probe;
static int box5;
static lean_object *object(void) { return lean_alloc_external(probe, &box5); }

// ---- the two loops that mark, on random graphs, also with counts that no program makes ----
#define MAX 40
typedef struct { lean_object *o; int rc; int n; lean_object *kid[8]; size_t bytes; unsigned char old[160]; } Node;
static Node node[MAX]; static int count;
static unsigned seed = 1;
static unsigned rnd(unsigned n) { seed = seed * 1103515245u + 12345u; return (seed >> 16) % n; }
static lean_object *same(lean_object *a) { return a; }
static lean_object *pick(void) { return count == 0 || rnd(4) == 0 ? lean_box(rnd(100)) : node[rnd(count)].o; }
static lean_object *kid(Node *k) { lean_object *o = pick(); k->kid[k->n++] = o; return o; }
static void add(void) {
  static const int counts[] = {1, 1, 2, 3, 0, -1, -2, 7, 0x5fffffff, 0x60000000, 0x7fffffff, LEAN_RC_STICKY,
    LEAN_RC_STUCK_ST, LEAN_RC_STUCK_ST + 1, LEAN_RC_STUCK_ST - 1, -0x7fffffff - 1};
  Node *k = &node[count]; lean_object *o; int n = rnd(5);
  k->n = 0;
  switch (rnd(12)) {
  case 0: case 1:
    o = lean_alloc_ctor(rnd(3), n + 1, 8);
    for (int i = 0; i <= n; i++) lean_ctor_set(o, i, kid(k));
    lean_ctor_set_uint64(o, (n + 1) * 8, 77); k->bytes = 24 + 8 * n; break;
  case 2:
    o = lean_alloc_closure((void *)same, n + 1, n);
    for (int i = 0; i < n; i++) lean_closure_set(o, i, kid(k));
    k->bytes = 24 + 8 * n; break;
  case 3:
    o = lean_mk_empty_array_with_capacity(lean_box(6));
    for (int i = 0; i < n; i++) o = lean_array_push(o, kid(k));
    k->bytes = 24 + 8 * n; break;
  case 4: o = lean_mk_thunk(kid(k)); k->bytes = 24; break;
  case 5: o = lean_thunk_pure(kid(k)); k->bytes = 24; break;
  case 6: o = lean_st_mk_ref(kid(k)); k->bytes = 16; break;
  case 7: o = lean_task_pure(kid(k)); k->bytes = 24; break;
  case 8: o = lean_mk_string("text"); k->bytes = 37; break;
  case 9: o = lean_cstr_to_nat("123456789012345678901234567890"); k->bytes = 8; break;
  case 10: o = lean_mk_empty_byte_array(lean_box(8)); k->bytes = 24; break;
  default: o = object(); k->bytes = 24; break;
  }
  o->m_rc = counts[rnd(16)]; k->o = o; k->rc = o->m_rc; count++;
}
static int find(lean_object *o) { for (int i = 0; i < count; i++) if (node[i].o == o) return i; return -1; }
static int one_thread(int n) { return n > 0 || n <= LEAN_RC_STUCK_ST; }
static int shared(int n) { return n < 0 || -n <= -0x60000000 ? LEAN_RC_STICKY : -n; }
// The counts that the loop leaves, from the recorded children.
static void mark(int persistent, int root, int *want) {
  int todo[4 * MAX * 8], n = 0; todo[n++] = root;
  while (n) {
    int i = todo[--n];
    if (i < 0 || !(persistent ? want[i] != 0 : one_thread(want[i]))) continue;
    want[i] = persistent ? 0 : shared(want[i]);
    for (int j = 0; j < node[i].n; j++) if (!lean_is_scalar(node[i].kid[j])) todo[n++] = find(node[i].kid[j]);
  }
}
static void marking(int persistent) {
  void (*loop)(lean_object *) = persistent ? lean_mark_persistent : lean_mark_mt;
  const char *name = persistent ? "lean_mark_persistent" : "lean_mark_mt"; int before = checks;
  for (int round = 0; round < 20000; round++) {
    int want[MAX], n = 1 + rnd(MAX - 1);
    snprintf(where, sizeof where, "%s, graph %d", name, round);
    for (count = 0; count < n;) add();
    for (int i = 0; i < count; i++) { want[i] = node[i].rc; memcpy(node[i].old, node[i].o, node[i].bytes); }
    int root = rnd(3) ? count - 1 : (int)rnd(count);
    mark(persistent, root, want); loop(node[root].o);
    for (int i = 0; i < count; i++) {
      CHECK(node[i].o->m_rc == want[i]);
      CHECK(memcmp(node[i].old + 4, (char *)node[i].o + 4, node[i].bytes - 4) == 0);
    }
    loop(lean_box(3)); // a tagged value: nothing. The graphs are not freed, since their counts are made up.
  }
  printf("%s: %d checks\n", name, checks - before);
}

// ---- tasks and promises ----
// A value of kind k: a boxed number, or an object of count 1, 2, 0 (persistent), -1 or -2 (thread-shared).
enum { TAGGED, ONE, TWO, PERSISTENT, SHARED1, SHARED2, KINDS };
static const char *kind_name[] = {"tagged", "1", "2", "0", "-1", "-2"};
static lean_object *value(int k) {
  if (k == TAGGED) return lean_box(5);
  lean_object *o = object();
  if (k == TWO || k == SHARED2) lean_inc(o);
  if (k == PERSISTENT) lean_mark_persistent(o);
  if (k == SHARED1 || k == SHARED2) lean_mark_mt(o);
  return o;
}
// The count, read once and atomically: another thread can change it.
static int rc(lean_object *o) { return lean_is_scalar(o) ? 0 : atomic_load(lean_get_rc_mt_addr(o)); }
static int marked(int n) { return n > 0 ? -n : n; }
static void *data(lean_object *t) { return lean_to_task(t)->m_imp; }
static lean_object *result(lean_object *t) { return lean_to_task(t)->m_value; }
// The new task of the contract: a thread-shared count, no value, and data of the task manager.
static void new_task(lean_object *t, int count) {
  CHECK(t->m_rc == count); CHECK(lean_ptr_tag(t) == 252); CHECK(t->m_other == 0); CHECK(result(t) == 0); CHECK(data(t) != 0);
}

static __thread int main_thread; static int ran_here;
static atomic_int started, go;
static lean_object *hold(lean_object *w) { (void)w; started = 1; while (!go) usleep(200); return lean_box(0); }
static lean_object *held(lean_object *v, lean_object *w) { (void)w; return v; }
static lean_object *map_fn(lean_object *v, lean_object *a) { if (main_thread) ran_here++; lean_dec(a); return v; }
static lean_object *bind_fn(lean_object *v, lean_object *a) { lean_dec(a); return lean_task_pure(v); }
static lean_object *map_io(lean_object *v, lean_object *a, lean_object *w) { (void)w; return map_fn(v, a); }
static lean_object *bind_io(lean_object *v, lean_object *a, lean_object *w) { (void)w; return bind_fn(v, a); }
// A closure over v with a second owner, so that its count can be read after the call.
static lean_object *closure(void *f, int arity, lean_object *v) {
  lean_object *c = lean_alloc_closure(f, arity, 1); lean_closure_set(c, 0, v); lean_inc(c); return c;
}
// A task that holds the only worker thread.
static lean_object *block(void) {
  started = go = 0; lean_object *t = lean_task_spawn(lean_alloc_closure((void *)hold, 1, 0), lean_box(0));
  while (!started) usleep(200);
  return t;
}

static void promises(void) {
  for (int k = 0; k < KINDS; k++) for (int more = 0; more < 2; more++) for (int seen = 0; seen < 2; seen++) {
    snprintf(where, sizeof where, "promise of count %d, value %s, task %s", more + 1, kind_name[k], seen ? "taken" : "not taken");
    int mine = seen ? -2 : -1, last = k == ONE || k == SHARED1;
    gone = 0; lean_object *p = lean_io_promise_new();
    CHECK(p->m_rc == 1); CHECK(lean_ptr_tag(p) == LeanPromise); CHECK(p->m_other == 0);
    lean_object *t = (lean_object *)((void **)p)[1]; new_task(t, -1);
    if (more) lean_inc(p);
    // result?: the task with one more reference
    if (seen) { CHECK(lean_io_promise_result_opt(p) == t); new_task(t, -2); CHECK(p->m_rc == more + 1); }
    // the first resolve: `some v` with thread-shared counts is the value, and the task manager's data is gone
    lean_object *v = value(k); int was = rc(v);
    CHECK(lean_io_promise_resolve(v, p) == lean_box(0));
    CHECK(p->m_rc == more + 1); CHECK((lean_object *)((void **)p)[1] == t); CHECK(t->m_rc == mine); CHECK(data(t) == 0);
    lean_object *s = result(t);
    CHECK(s && !lean_is_scalar(s) && lean_ptr_tag(s) == 1 && lean_ctor_num_objs(s) == 1 && s->m_rc == -1);
    CHECK(lean_ctor_get(s, 0) == v); CHECK(rc(v) == marked(was)); CHECK(gone == 0);
    // a later one releases its value and changes nothing else
    CHECK(lean_io_promise_resolve(value(ONE), p) == lean_box(0));
    CHECK(gone == 1); CHECK(result(t) == s); CHECK(s->m_rc == -1); CHECK(t->m_rc == mine); CHECK(rc(v) == marked(was));
    if (more) { lean_dec(p); CHECK(p->m_rc == 1); }
    lean_dec(p); CHECK(gone == 1 + (!seen && last));
    if (seen) { CHECK(t->m_rc == -1); CHECK(result(t) == s); lean_dec(t); CHECK(gone == 1 + last); }
  }
}

static void new_tasks(void) {
  for (int k = 0; k < KINDS; k++) for (int sync = 0; sync < 2; sync++) {
    lean_object *v[6], *f[6], *t[6]; int was = 0;
    static const char *names[] = {"Task.spawn", "BaseIO.asTask", "Task.map", "BaseIO.mapTask", "Task.bind", "BaseIO.bindTask"};
    void *run[] = {(void *)held, (void *)held, (void *)map_fn, (void *)map_io, (void *)bind_fn, (void *)bind_io};
    gone = 0; lean_object *b = block(), *zero = lean_box(0);
    for (int i = 0; i < 6; i++) {
      snprintf(where, sizeof where, "%s, sync %d, captured value of count %s", names[i], sync, kind_name[k]);
      v[i] = value(k); was = rc(v[i]); f[i] = closure(run[i], i == 3 || i == 5 ? 3 : 2, v[i]);
      int before = i < 2 ? 0 : t[0]->m_rc;
      if (i >= 2) lean_inc(t[0]);
      t[i] = i == 0 ? lean_task_spawn(f[i], zero) : i == 1 ? lean_io_as_task(f[i], zero)
        : i == 2 ? lean_task_map(f[i], t[0], zero, sync) : i == 3 ? lean_io_map_task(f[i], t[0], zero, sync)
        : i == 4 ? lean_task_bind(t[0], f[i], zero, sync) : lean_io_bind_task(t[0], f[i], zero, sync);
      // The task manager has a second reference to a task that an action starts.
      new_task(t[i], i % 2 ? -2 : -1);
      CHECK(f[i]->m_rc == -2); CHECK(lean_closure_get(f[i], 0) == v[i]); CHECK(rc(v[i]) == marked(was));
      // The task that the new one waits for: the call takes over a reference, and it still has no value.
      if (i >= 2) { CHECK(t[0]->m_rc == before - 1); CHECK(result(t[0]) == 0); CHECK(data(t[0]) != 0); }
    }
    CHECK(gone == 0);
    go = 1;
    for (int i = 0; i < 6; i++) CHECK(lean_task_get(t[i]) == v[i]);
    lean_task_get(b); usleep(2000);
    for (int i = 0; i < 6; i++) {
      snprintf(where, sizeof where, "finished task of %s, captured value of count %s", names[i], kind_name[k]);
      CHECK(data(t[i]) == 0); CHECK(t[i]->m_rc == -1); CHECK(rc(v[i]) <= 0);
    }
  }
}

// The count of an object with one more reference.
static int more_of(int n) { return n > 0 ? n + 1 : n < 0 ? n - 1 : 0; }
static lean_object *record(int tag, int n, lean_object *a, lean_object *b) {
  lean_object *o = lean_alloc_ctor(tag, n, 0); lean_ctor_set(o, 0, a); if (n > 1) lean_ctor_set(o, 1, b); return o;
}
// Gives the promise p the value v on the worker thread, after a moment in which this thread starts to wait.
static lean_object *give(lean_object *p, lean_object *v, lean_object *w) {
  (void)w; usleep(300); lean_io_promise_resolve(v, p); lean_dec(p); return lean_box(0);
}
static lean_object *give_later(lean_object *p, lean_object *v) {
  lean_object *c = lean_alloc_closure((void *)give, 3, 2); lean_inc(p); lean_closure_set(c, 0, p); lean_closure_set(c, 1, v);
  return lean_io_as_task(c, lean_box(0));
}

static void waits(void) {
  lean_object *(*get[])(lean_object *) = {lean_task_get_own, lean_io_wait};
  static const char *names[] = {"Task.get", "IO.wait"};
  for (int k = 0; k < KINDS; k++) {
    int last = k == ONE || k == SHARED1;
    for (int i = 0; i < 2; i++) for (int shared = 0; shared < 2; shared++) for (int more = 0; more < 2; more++) {
      // The task has its value. The call returns it with one more reference and releases the task. If this was the only
      // reference to the task, the task gives up its own reference to the value.
      snprintf(where, sizeof where, "%s, finished task of count %d, value %s", names[i], shared ? -more - 1 : more + 1,
        kind_name[k]);
      gone = 0; lean_object *v = value(k), *t = lean_task_pure(v); if (shared) lean_mark_mt(t);
      int was = rc(v); CHECK(data(t) == 0); if (more) lean_inc(t);
      CHECK(get[i](t) == v); CHECK(gone == 0); CHECK(rc(v) == (more ? more_of(was) : was));
      if (more) { CHECK(t->m_rc == (shared ? -1 : 1)); CHECK(result(t) == v); lean_dec(t); CHECK(rc(v) == was); }
      lean_dec(v); CHECK(gone == last);
    }
    for (int i = 0; i < 2; i++) {
      // The worker thread gives the value while the call waits.
      snprintf(where, sizeof where, "%s, a task that another thread finishes, value %s", names[i], kind_name[k]);
      gone = 0; lean_object *p = lean_io_promise_new(), *t = lean_io_promise_result_opt(p), *v = value(k), *job = give_later(p, v);
      lean_object *s = get[i](t);
      CHECK(s == result(t)); CHECK(!lean_is_scalar(s) && lean_ptr_tag(s) == 1); CHECK(lean_ctor_get(s, 0) == v);
      CHECK(s->m_rc == -2); CHECK(t->m_rc == -1);
      CHECK(lean_io_wait(job) == lean_box(0)); lean_dec(s); lean_dec(p); CHECK(gone == last);
    }
    for (int place = 0; place < 3; place++) {
      // The first task with a value in a list, which the call borrows.
      snprintf(where, sizeof where, "IO.waitAny, task %d of three, value %s", place, kind_name[k]);
      gone = 0; lean_object *v = value(k), *p[3], *t[3], *l = lean_box(0); int was = rc(v), count_of[3];
      for (int j = 2; j >= 0; j--) {
        p[j] = lean_io_promise_new();
        t[j] = j == place ? lean_task_pure(v) : j > place ? lean_task_pure(lean_box(7)) : lean_io_promise_result_opt(p[j]);
        count_of[j] = t[j]->m_rc; l = record(1, 2, t[j], l);
      }
      CHECK(lean_io_wait_any(l) == v); CHECK(rc(v) == more_of(was)); CHECK(l->m_rc == 1);
      for (int j = 0; j < 3; j++) { CHECK(t[j]->m_rc == count_of[j]); CHECK((result(t[j]) == 0) == (j < place)); }
      lean_dec(l); CHECK(rc(v) == was); lean_dec(v); CHECK(gone == last);
      for (int j = 0; j < 3; j++) lean_dec(p[j]);
    }
    snprintf(where, sizeof where, "IO.waitAny, a task that another thread finishes, value %s", kind_name[k]);
    gone = 0; lean_object *p = lean_io_promise_new(), *q = lean_io_promise_new(), *v = value(k);
    lean_object *l = record(1, 2, lean_io_promise_result_opt(q), record(1, 2, lean_io_promise_result_opt(p), lean_box(0)));
    lean_object *job = give_later(p, v), *s = lean_io_wait_any(l);
    CHECK(!lean_is_scalar(s) && lean_ptr_tag(s) == 1); CHECK(lean_ctor_get(s, 0) == v); CHECK(s->m_rc == -2);
    CHECK(lean_io_wait(job) == lean_box(0)); lean_dec(l); lean_dec(s); lean_dec(p); lean_dec(q); CHECK(gone == last);
    for (int c = 0; c < 5; c++) {
      // The option `some v` at the counts 1, 2, 0, -1 and -2.
      static const int counts[] = {1, 2, 0, -1, -2};
      snprintf(where, sizeof where, "IO.Option.getOrBlock!, option of count %d, value %s", counts[c], kind_name[k]);
      gone = 0; v = value(k); int was = rc(v), freed = counts[c] == 1 || counts[c] == -1; lean_object *o = record(1, 1, v, 0);
      o->m_rc = counts[c];
      CHECK(lean_option_get_or_block(o) == v); CHECK(gone == 0); CHECK(rc(v) == (freed ? was : more_of(was)));
      if (!freed) CHECK(o->m_rc == (counts[c] == 2 ? 1 : counts[c] == -2 ? -1 : 0));
    }
  }
}

// `IO.getTaskState` and `IO.cancel` borrow the task. Neither changes a count or a value.
static void states(void) {
  lean_object *zero = lean_box(0), *p = lean_io_promise_new(), *promised = lean_io_promise_result_opt(p);
  lean_object *waiting = lean_io_map_task(closure((void *)map_io, 3, lean_box(8)), (lean_inc(promised), promised), zero, 0);
  lean_object *finished = lean_task_pure(object());
  struct { const char *name; lean_object *task; int state; } all[] = {
    {"a task that waits for another one", waiting, 0}, {"the task of a promise", promised, 1}, {"a finished task", finished, 2}};
  for (int i = 0; i < 3; i++) {
    snprintf(where, sizeof where, "%s", all[i].name); lean_object *t = all[i].task, *was = result(t); int count = t->m_rc;
    CHECK(lean_io_get_task_state(t) == all[i].state); CHECK(lean_io_cancel(t) == zero);
    CHECK(lean_io_get_task_state(t) == all[i].state); CHECK(t->m_rc == count); CHECK(result(t) == was);
  }
  snprintf(where, sizeof where, "tasks after the promise is resolved");
  lean_io_promise_resolve(lean_box(1), p); CHECK(lean_io_get_task_state(promised) == 2);
  CHECK(lean_task_get(waiting) == lean_box(8)); CHECK(lean_io_get_task_state(waiting) == 2);
}

// ---- calls that start or end work of the event loop ----
// The value of an action that worked, and an action that failed. The object of the result is new.
static lean_object *done(lean_object *r) {
  CHECK(rc(r) == 1); CHECK(lean_io_result_is_ok(r)); if (!lean_io_result_is_ok(r)) _exit(3); return lean_io_result_take_value(r);
}
static void failed(lean_object *r) { CHECK(rc(r) == 1); CHECK(lean_io_result_is_error(r)); lean_dec(r); }
// A promise of the loop without a value: its count is atomic, and its new task has one reference. Returns the task.
static lean_object *pending(lean_object *p, int count) {
  CHECK(!lean_is_scalar(p) && lean_ptr_tag(p) == LeanPromise); CHECK(p->m_other == 0); CHECK(rc(p) == count);
  lean_object *t = (lean_object *)((void **)p)[1]; new_task(t, -1); return t;
}
// The value that the loop gives to the promise of an action that worked. This thread waits for it.
static lean_object *arrives(lean_object *r) {
  lean_object *p = done(r); CHECK(lean_ptr_tag(p) == LeanPromise); int n = rc(p); CHECK(n == -1 || n == -2);
  lean_object *t = lean_io_promise_result_opt(p); lean_dec(p);
  lean_object *s = lean_task_get_own(t); CHECK(!lean_is_scalar(s) && lean_ptr_tag(s) == 1);
  lean_object *v = lean_ctor_get(s, 0); lean_inc(v); lean_dec(s); return v;
}
// `Except.ok v` and `Except.error e`.
static lean_object *fine(lean_object *e) { CHECK(!lean_is_scalar(e) && lean_ptr_tag(e) == 1); return lean_ctor_get(e, 0); }
static void settles(lean_object *h, int count) { for (int i = 0; i < 5000 && rc(h) != count; i++) usleep(200); CHECK(rc(h) == count); }

static void events(void) {
  lean_object *unit = lean_box(0);
  struct { const char *name; lean_object *handle, *(*next)(lean_object *), *(*cancel)(lean_object *), *(*stop)(lean_object *); } all[] = {
    {"a timer", done(lean_uv_timer_mk(100000000, 0)), lean_uv_timer_next, lean_uv_timer_cancel, lean_uv_timer_stop},
    {"a signal", done(lean_uv_signal_mk(12, 0)), lean_uv_signal_next, lean_uv_signal_cancel, lean_uv_signal_stop},
    {"a repeating signal", done(lean_uv_signal_mk(12, 1)), lean_uv_signal_next, lean_uv_signal_cancel, lean_uv_signal_stop}};
  for (int i = 0; i < 3; i++) {
    snprintf(where, sizeof where, "%s", all[i].name); lean_object *h = all[i].handle;
    CHECK(!lean_is_scalar(h) && lean_ptr_tag(h) == LeanExternal); CHECK(rc(h) == -1);
    // `next` returns a new promise. The loop has a reference to it and one to the handle.
    lean_object *p = done(all[i].next(h)), *t = pending(p, -2); CHECK(rc(h) == -2);
    // `next` again returns the same promise, which no row describes.
    lean_object *q = done(all[i].next(h)); CHECK(q == p); CHECK(rc(p) == -3); CHECK(rc(h) == -2); lean_dec(q);
    if (i == 0) { CHECK(done(lean_uv_timer_reset(h)) == unit); CHECK(rc(h) == -2); CHECK(rc(p) == -2); }
    // `cancel` drops what the loop holds. Without a reference to the promise the task gets the value `none`.
    CHECK(lean_io_promise_result_opt(p) == t);
    CHECK(done(all[i].cancel(h)) == unit); CHECK(rc(h) == -1); CHECK(rc(p) == -1); CHECK(result(t) == 0);
    lean_dec(p); CHECK(result(t) == unit); CHECK(rc(t) == -1); lean_dec(t);
    // So does `stop`, here with the only reference to the promise.
    p = done(all[i].next(h)); t = pending(p, -2); CHECK(rc(h) == -2);
    CHECK(lean_io_promise_result_opt(p) == t); lean_dec(p); CHECK(result(t) == 0);
    CHECK(done(all[i].stop(h)) == unit); CHECK(rc(h) == -1); CHECK(result(t) == unit); CHECK(rc(t) == -1); lean_dec(t);
    // After it the loop holds nothing, and a promise of `next` stays without a value.
    p = done(all[i].next(h)); pending(p, -1); CHECK(rc(h) == -1); lean_dec(p);
    CHECK(done(all[i].cancel(h)) == unit); CHECK(done(all[i].stop(h)) == unit); CHECK(rc(h) == -1); lean_dec(h);
  }
  snprintf(where, sizeof where, "a timer that fires");
  for (int repeating = 0; repeating < 2; repeating++) {
    lean_object *h = done(lean_uv_timer_mk(1, repeating)); CHECK(arrives(lean_uv_timer_next(h)) == unit); settles(h, -1); lean_dec(h);
  }
  snprintf(where, sizeof where, "a signal that arrives");
  lean_object *h = done(lean_uv_signal_mk(12, 0)), *first = lean_uv_signal_next(h); kill(getpid(), SIGUSR2);
  CHECK(arrives(first) == lean_box(12)); settles(h, -1); lean_dec(h);
  snprintf(where, sizeof where, "random bytes");
  lean_object *v = arrives(lean_uv_random(16)); CHECK(lean_sarray_size(fine(v)) == 16); lean_dec(v); failed(lean_uv_random(0x80000000));
  snprintf(where, sizeof where, "the DNS of a number");
  lean_object *host = lean_mk_string("127.0.0.1"), *service = lean_mk_string("80"), *bad_name = lean_mk_string("a b");
  v = arrives(lean_uv_dns_get_info(host, service, 1)); CHECK(rc(host) == 1); CHECK(rc(service) == 1);
  lean_object *found = fine(v); CHECK(lean_is_array(found) && lean_array_size(found) > 0); lean_object *ip = lean_array_get_core(found, 0);
  CHECK(lean_ptr_tag(ip) == 0); failed(lean_uv_dns_get_info(bad_name, service, 1)); CHECK(rc(bad_name) == 1);
  // The socket address 127.0.0.1:1. No program listens there, and no name server is asked.
  lean_object *place = lean_alloc_ctor(0, 1, 2), *address = record(0, 1, place, 0); lean_object *octets = lean_ctor_get(ip, 0);
  lean_inc(octets); lean_ctor_set(place, 0, octets); lean_ctor_set_uint16(place, sizeof(void *), 1);
  lean_dec(v); v = arrives(lean_uv_dns_get_name(address)); CHECK(rc(address) == 1); CHECK(lean_ptr_tag(fine(v)) == 0); lean_dec(v);
  snprintf(where, sizeof where, "a TCP socket without a connection");
  lean_object *s = done(lean_uv_tcp_new()); CHECK(rc(s) == -1);
  for (int closed = 0; closed < 2; closed++) {
    failed(lean_uv_tcp_recv(s, 10)); failed(lean_uv_tcp_wait_readable(s)); failed(lean_uv_tcp_accept(s));
    failed(lean_uv_tcp_wait_acceptable(s)); failed(lean_uv_tcp_shutdown(s)); CHECK(rc(s) == -1);
    CHECK(done(lean_uv_tcp_cancel_recv(s)) == unit); CHECK(done(lean_uv_tcp_cancel_accept(s)) == unit); CHECK(rc(s) == -1);
    // The loop has a reference to the socket until its thread has closed it.
    CHECK(done(lean_uv_tcp_close(s)) == unit); settles(s, -1);
  }
  failed(lean_uv_tcp_connect(s, address)); CHECK(rc(address) == 1); CHECK(rc(s) == -1); lean_dec(s);
  // An error, unless a program of this machine listens on the port.
  snprintf(where, sizeof where, "a TCP connection");
  s = done(lean_uv_tcp_new()); v = arrives(lean_uv_tcp_connect(s, address)); CHECK(!lean_is_scalar(v) && lean_ptr_tag(v) < 2);
  CHECK(rc(address) == 1); settles(s, -1); lean_dec(v); lean_dec(s); lean_dec(address);
  snprintf(where, sizeof where, "a UDP socket");
  s = done(lean_uv_udp_new()); CHECK(done(lean_uv_udp_cancel_recv(s)) == unit); CHECK(rc(s) == -1); lean_dec(s);
  // `send` takes over the array. An empty one it releases, and the promise has its value when the call returns. Another
  // one it gives to the loop, with thread-shared counts at the array and at its elements, and here the loop refuses it.
  for (int udp = 0; udp < 2; udp++) for (int kept = 0; kept < 2; kept++) {
    snprintf(where, sizeof where, "send of a %s socket without a peer, %s", udp ? "UDP" : "TCP", kept ? "a shared array" : "the only array");
    s = done(udp ? lean_uv_udp_new() : lean_uv_tcp_new()); lean_object *none = lean_mk_empty_array(), *bytes = lean_alloc_sarray(1, 3, 3);
    if (kept) lean_inc(none);
    lean_object *p = done(udp ? lean_uv_udp_send(s, none, unit) : lean_uv_tcp_send(s, none)), *t = lean_io_promise_result_opt(p);
    CHECK(rc(p) == -1); CHECK(rc(s) == -1); if (kept) { CHECK(rc(none) == 1); lean_dec(none); }
    lean_dec(p); v = lean_task_get_own(t); fine(lean_ctor_get(v, 0)); lean_dec(v);
    lean_object *one = lean_array_push(lean_mk_empty_array(), bytes); lean_inc(bytes); if (kept) lean_inc(one);
    failed(udp ? lean_uv_udp_send(s, one, unit) : lean_uv_tcp_send(s, one)); CHECK(rc(s) == -1);
    if (kept) { CHECK(rc(one) == -1); CHECK(rc(bytes) == -2); lean_dec(one); }
    CHECK(rc(bytes) == -1); CHECK(lean_sarray_size(bytes) == 3); lean_dec(bytes); lean_dec(s);
  }
}

// The calls that no row describes: the closure runs on this thread, before the call returns.
static void at_once(int managed) {
  lean_object *zero = lean_box(0);
  if (!managed) {
    snprintf(where, sizeof where, "no task manager"); lean_object *v = object(), *c = closure((void *)held, 2, v);
    lean_dec(c); gone = 0; lean_object *t = lean_io_as_task(c, zero);
    CHECK(t->m_rc == 1); CHECK(result(t) == v); CHECK(data(t) == 0); lean_dec(t); CHECK(gone == 1);
    return;
  }
  snprintf(where, sizeof where, "sync, and the first task has its value"); ran_here = 0;
  lean_object *t = lean_io_map_task(closure((void *)map_io, 3, lean_box(9)), lean_task_pure(lean_box(1)), zero, 1);
  CHECK(ran_here == 1); CHECK(t->m_rc == 1); CHECK(result(t) == lean_box(9)); lean_dec(t);
  snprintf(where, sizeof where, "resolve, and a task with sync waits"); ran_here = 0;
  lean_object *p = lean_io_promise_new();
  t = lean_io_map_task(closure((void *)map_io, 3, lean_box(8)), lean_io_promise_result_opt(p), zero, 1);
  new_task(t, -2); CHECK(ran_here == 0);
  lean_io_promise_resolve(lean_box(1), p); CHECK(ran_here == 1); CHECK(result(t) == lean_box(8));
}

int main(int argc, char **argv) {
  if (argc != 3) return 5;
  int managed = argv[2][0] == 'm', c;
  main_thread = 1;
  lean_initialize_runtime_module();
  lean_object *r = initialize_Init(1); if (lean_io_result_is_error(r)) return 4; lean_dec(r);
  lean_io_mark_end_initialization();
  if (managed) lean_init_task_manager();
  probe = lean_register_external_class(probe_finalize, probe_foreach);
  marking(0); marking(1); c = checks;
  if (managed) {
    promises(); printf("promises: %d checks\n", checks - c); c = checks;
    new_tasks(); printf("new tasks: %d checks\n", checks - c); c = checks;
    waits(); printf("calls that wait: %d checks\n", checks - c); c = checks;
    states(); printf("states of tasks: %d checks\n", checks - c); c = checks;
    events(); printf("the event loop: %d checks\n", checks - c); c = checks;
  }
  at_once(managed); printf("closures that run at once: %d checks\n", checks - c);
  printf("%d checks, %d mismatches\n", checks, bad); fflush(stdout);
  _exit(bad != 0);
}
