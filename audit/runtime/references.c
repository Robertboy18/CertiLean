// Compare the contracts of the reads and writes of references (Contract.Ref) and of the last release of references,
// files and locks with the runtime library of the Lean toolchain. Prints a line for each check that fails and a summary.
// Usage: references DIR MANAGER. It writes the file refs.tmp in DIR. With MANAGER = managed the program starts the task
// manager of the runtime first.
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/wait.h>

extern lean_object *lean_st_mk_ref(lean_object *), *lean_st_ref_get(lean_object *), *lean_st_ref_swap(lean_object *, lean_object *),
  *lean_st_ref_take(lean_object *), *lean_st_ref_put(lean_object *, lean_object *);
extern lean_object *lean_io_prim_handle_mk(lean_object *, uint8_t);
extern lean_object *lean_io_basemutex_new(), *lean_io_condvar_new(), *lean_io_baserecmutex_new(), *lean_io_basesharedmutex_new();
extern lean_object *initialize_Init(uint8_t);
extern void lean_initialize_runtime_module(), lean_io_mark_end_initialization(), lean_init_task_manager();

static int checks = 0, bad = 0;
static char where[200];
#define CHECK(c) do { checks++; if (!(c)) { bad++; printf("MISMATCH %s: %s\n", where, #c); } } while (0)

// Objects of a class of this program: every final release is counted.
static int gone = 0;
static void probe_finalize(void *p) { (void)p; gone++; }
static void probe_foreach(void *p, lean_object *f) { (void)p; (void)f; }
static lean_external_class *probe;
static int box5;

// A value of kind k: a boxed number, or an object of count 1, 2, 0 (persistent), -1 or -2 (thread-shared).
enum { TAGGED, ONE, TWO, PERSISTENT, SHARED1, SHARED2, KINDS };
static const char *kind_name[] = {"tagged", "1", "2", "0", "-1", "-2"};
static lean_object *value(int k) {
  if (k == TAGGED) return lean_box(5);
  lean_object *o = lean_alloc_external(probe, &box5);
  if (k == TWO || k == SHARED2) lean_inc(o);
  if (k == PERSISTENT) lean_mark_persistent(o);
  if (k == SHARED1 || k == SHARED2) lean_mark_mt(o);
  return o;
}
static int count(lean_object *o) { return lean_is_scalar(o) ? 0 : o->m_rc; }
static int up(int rc) { return rc > 0 ? rc + 1 : rc < 0 ? rc - 1 : 0; }

typedef struct { unsigned char b[16]; } Words;
static Words words(lean_object *o) { Words w; memcpy(w.b, o, 16); return w; }
// The header of the reference is that of the contract and the word of the value is v.
static void held(lean_object *r, int rc, lean_object *v) {
  CHECK(r->m_rc == rc); CHECK(lean_ptr_tag(r) == 253); CHECK(r->m_other == 0); CHECK(lean_to_ref(r)->m_value == v);
}

static lean_object *others[16];
static void others_same(void) { for (int i = 0; i < 16; i++) CHECK(others[i]->m_rc == 1 && lean_string_size(others[i]) == 6); }

static void references(void) {
  for (int rc = 1; rc <= 3; rc++) for (int a = 0; a < KINDS; a++) for (int b = 0; b < KINDS; b++) {
    snprintf(where, sizeof where, "reference of count %d, old value %s, new value %s", rc, kind_name[a], kind_name[b]);
    gone = 0;
    lean_object *v = value(a), *w = value(b); int cv = count(v), cw = count(w);
    lean_object *r = lean_st_mk_ref(v);
    for (int i = 1; i < rc; i++) lean_inc(r);
    Words before = words(r);
    held(r, rc, v); CHECK(count(v) == cv);
    // get: one more reference to the value
    lean_object *g = lean_st_ref_get(r);
    CHECK(g == v); held(r, rc, v); CHECK(count(v) == up(cv)); lean_dec(g); CHECK(count(v) == cv);
    // swap: both values move, no count changes
    lean_object *old = lean_st_ref_swap(r, w);
    CHECK(old == v); held(r, rc, w); CHECK(count(v) == cv); CHECK(count(w) == cw);
    // take: the value moves out, null stays
    old = lean_st_ref_take(r);
    CHECK(old == w); held(r, rc, 0); CHECK(count(w) == cw);
    // put into the empty reference: the value moves in, the answer is ()
    lean_object *u = lean_st_ref_put(r, v);
    CHECK(u == lean_box(0)); held(r, rc, v); CHECK(count(v) == cv); CHECK(gone == 0);
    Words after = words(r);
    CHECK(memcmp(before.b, after.b, 16) == 0);
    others_same();
    // put into a full reference: no step of the model. The old value loses a reference.
    lean_st_ref_put(r, w);
    held(r, rc, w); CHECK(gone == (a == ONE || a == SHARED1)); if (a == TWO) CHECK(count(v) == 1); if (a == SHARED2) CHECK(count(v) == -1);
    // the last release of the reference releases its value, an earlier one nothing
    int seen = gone;
    for (int i = 1; i < rc; i++) { lean_dec(r); held(r, rc - i, w); CHECK(gone == seen); }
    lean_dec(r);
    CHECK(gone == seen + (b == ONE || b == SHARED1)); if (b == TWO) CHECK(count(w) == 1); if (b == SHARED2) CHECK(count(w) == -1);
    others_same();
  }
  // an empty reference: take gives null, the release releases nothing, swap ends the process
  snprintf(where, sizeof where, "empty reference"); gone = 0;
  lean_object *r = lean_st_mk_ref(value(ONE)); lean_dec(lean_st_ref_take(r)); CHECK(gone == 1);
  CHECK(lean_st_ref_take(r) == 0); held(r, 1, 0);
  fflush(stdout);
  int st = 0; pid_t p = fork();
  if (!p) { if (!freopen("/dev/null", "w", stderr)) _exit(0); lean_st_ref_swap(r, lean_box(1)); _exit(0); }
  waitpid(p, &st, 0); CHECK(!(WIFEXITED(st) && WEXITSTATUS(st) == 0));
  lean_dec(r); CHECK(gone == 1);
  // the other branch: on a persistent or thread-shared reference the new value becomes thread-shared
  for (int mt = 0; mt < 2; mt++) {
    snprintf(where, sizeof where, mt ? "thread-shared reference" : "persistent reference");
    r = lean_st_mk_ref(lean_box(1)); if (mt) lean_mark_mt(r); else lean_mark_persistent(r);
    lean_object *w = value(ONE);
    lean_object *old = lean_st_ref_swap(r, w); CHECK(old == lean_box(1)); CHECK(count(w) == -1); CHECK(lean_to_ref(r)->m_value == w);
    old = lean_st_ref_take(r); CHECK(old == w); lean_object *x = value(ONE); lean_st_ref_put(r, x); CHECK(count(x) == -1);
  }
}

// The finalizer of a class of the runtime, counted and then called.
static lean_external_finalize_proc original; static int closed; static void *closed_data;
static void counted(void *p) { closed++; closed_data = p; original(p); }

static lean_object *open_file(void) {
  lean_object *name = lean_mk_string("refs.tmp");
  lean_object *r = lean_io_prim_handle_mk(name, 1); lean_dec(name);
  if (lean_io_result_is_error(r)) { printf("cannot open a file\n"); exit(3); }
  lean_object *h = lean_io_result_get_value(r); lean_inc(h); lean_dec(r); return h;
}
static lean_object *plain(int k) {
  switch (k) { case 0: return open_file(); case 1: return lean_io_basemutex_new(); case 2: return lean_io_condvar_new();
    case 3: return lean_io_baserecmutex_new(); default: return lean_io_basesharedmutex_new(); }
}
static void externals(void) {
  static const char *names[] = {"file", "mutex", "condition variable", "recursive mutex", "shared mutex"};
  for (int k = 0; k < 5; k++) {
    lean_object *probe_object = plain(k);
    lean_external_class *cls = lean_get_external_class(probe_object); lean_dec(probe_object);
    original = cls->m_finalize; cls->m_finalize = counted;
    for (int rc = 1; rc <= 3; rc++) for (int in = 0; in < 2; in++) {
      snprintf(where, sizeof where, "%s of count %d%s", names[k], rc, in ? " in a constructor" : "");
      closed = gone = 0;
      lean_object *o = plain(k); void *data = lean_get_external_data(o);
      CHECK(o->m_rc == 1); CHECK(lean_ptr_tag(o) == 254); CHECK(lean_get_external_class(o) == cls);
      for (int i = 1; i < rc; i++) lean_inc(o);
      lean_object *top = o;
      if (in) { top = lean_alloc_ctor(1, 2, 0); lean_ctor_set(top, 0, o); lean_ctor_set(top, 1, value(ONE)); }
      if (in) { lean_dec(top); CHECK(gone == 1); } else lean_dec(top);
      for (int i = 1; i < rc; i++) {
        CHECK(closed == 0); CHECK(o->m_rc == rc - i); CHECK(lean_get_external_data(o) == data); lean_dec(o);
      }
      CHECK(closed == 1); CHECK(closed_data == data); CHECK(gone == in);
      others_same();
    }
    snprintf(where, sizeof where, "persistent %s", names[k]);
    closed = 0; lean_object *o = plain(k); lean_mark_persistent(o); CHECK(o->m_rc == 0); lean_dec(o); lean_dec(o);
    CHECK(closed == 0); CHECK(o->m_rc == 0);
    snprintf(where, sizeof where, "thread-shared %s", names[k]);
    o = plain(k); lean_inc(o); lean_mark_mt(o); CHECK(o->m_rc == -2); lean_dec(o); CHECK(closed == 0); CHECK(o->m_rc == -1);
    lean_dec(o); CHECK(closed == 1);
    cls->m_finalize = original;
  }
}

int main(int argc, char **argv) {
  if (argc != 3 || chdir(argv[1])) return 5;
  lean_initialize_runtime_module();
  lean_object *r = initialize_Init(1); if (lean_io_result_is_error(r)) return 4; lean_dec(r);
  lean_io_mark_end_initialization();
  if (argv[2][0] == 'm') lean_init_task_manager();
  probe = lean_register_external_class(probe_finalize, probe_foreach);
  for (int i = 0; i < 16; i++) others[i] = lean_mk_string("other");
  int c = 0; references(); printf("references: %d checks\n", checks - c); c = checks;
  externals(); printf("files and locks: %d checks\n", checks - c);
  printf("%d checks, %d mismatches\n", checks, bad);
  return bad != 0;
}
