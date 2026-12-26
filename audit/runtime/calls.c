// Compare the contract of the foreign calls (Contract.foreignEntry) with the runtime library of the Lean toolchain.
// rows.h is printed from the table of the library (Rows.lean). Each case of cases.h calls the real C function with its
// object arguments at the counts 1, 2 and 0 and checks what the contract says: the answer is a tree of new objects of
// the declared shape, each with count 1, or shares a string argument with one more reference; borrowed arguments keep
// their count and their contents; owned ones lose one reference; no other live object changes.
// Usage: calls DIR PARTS. It works in a new directory below DIR. PARTS is any of f (files), h (handles),
// s (clocks, locks and the runtime) and u (libuv). Prints a line for each case and for each row.
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <unistd.h>
#include <sys/stat.h>

typedef struct { const char *name; void *fn; const char *params[6]; const char *result; } Row;
#include "rows.h"
#define NROWS (sizeof(rows) / sizeof(rows[0]))

lean_object *initialize_Init(uint8_t builtin);
lean_object *initialize_Std_Async(uint8_t builtin);
void lean_initialize_runtime_module();
char **lean_setup_args(int, char **);
void lean_io_mark_end_initialization();
void lean_init_task_manager();
void lean_finalize_task_manager();
lean_object *lean_io_error_to_string(lean_object *);

static int failures = 0, calls = 0;
static int row_calls[256], row_ok[256], row_err[256], row_bad[256], at_row = 0;
static const char *current = "";
#define FAIL(...) do { failures++; row_bad[at_row]++; printf("MISMATCH %s: ", current); printf(__VA_ARGS__); printf("\n"); } while (0)

// ---- shapes ----
typedef unsigned __int128 u128;
static u128 num(const char **s) {
  u128 n = 0;
  while (**s >= '0' && **s <= '9') { n = n * 10 + (**s - '0'); (*s)++; }
  return n;
}
static lean_object *args_[6]; static int nargs_; static int shares[6]; static int may_share[6];
static lean_object *seen[1 << 16]; static int nseen;
static int reading = 0; // an argument is read: its counts may be any
static int fresh(lean_object *o, int rc) {
  if (reading) return 1;
  int got = o->m_rc;
  if (got != rc) { FAIL("a new object has count %d", got); return 0; }
  for (int i = 0; i < nseen; i++) if (seen[i] == o) { FAIL("an object occurs twice"); return 0; }
  for (int i = 0; i < nargs_; i++) if (args_[i] == o) { FAIL("an argument is taken for a new object"); return 0; }
  if (nseen < (1 << 16)) seen[nseen++] = o;
  return 1;
}
static int utf8(const char *p, size_t n, size_t *len) {
  size_t i = 0; *len = 0;
  while (i < n) {
    unsigned char c = p[i]; int k = c < 0x80 ? 1 : (c >> 5) == 6 ? 2 : (c >> 4) == 14 ? 3 : (c >> 3) == 30 ? 4 : 0;
    if (!k || i + k > n) return 0;
    for (int j = 1; j < k; j++) if ((p[i + j] & 0xc0) != 0x80) return 0;
    i += k; (*len)++;
  }
  return 1;
}
// Skip one shape in the text.
static void skip(const char **s) {
  for (;;) {
    char c = **s;
    if (c == '#' || c == '<') { (*s)++; num(s); }
    else if (c == 'w') { (*s)++; num(s); (*s)++; num(s); }
    else if (c == 'X') { (*s)++; if (**s == '!') (*s)++; }
    else if (c == 'Z' || c == 'N' || c == 'S' || c == 'B') (*s)++;
    else if (c == '[') { while (**s != '|') (*s)++; (*s)++; skip(s); (*s)++; }
    else if (c == '(') {
      while (**s != ':') (*s)++;
      (*s)++;
      while (**s != ';') { skip(s); if (**s == ' ') (*s)++; }
      while (**s != ')') (*s)++;
      (*s)++;
    } else { printf("bad shape at %s\n", *s); exit(2); }
    if (**s == '/') (*s)++; else return;
  }
}
static int match(const char *s, lean_object *o, int quiet);
// The first alternative whose head fits the object. Heads tell alternatives apart.
static int head(const char *s, lean_object *o) {
  switch (*s) {
  case '#': { const char *t = s + 1; return lean_is_scalar(o) && lean_unbox(o) == (size_t)num(&t); }
  case '<': { const char *t = s + 1; return lean_is_scalar(o) && (u128)lean_unbox(o) < num(&t); }
  case 'Z': case 'N': return lean_is_scalar(o) || lean_ptr_tag(o) == LeanMPZ;
  case 'S': return !lean_is_scalar(o) && lean_is_string(o);
  case 'B': return !lean_is_scalar(o) && lean_is_sarray(o);
  case 'X': return !lean_is_scalar(o) && lean_is_external(o);
  case '[': return !lean_is_scalar(o) && lean_is_array(o);
  case '(': { const char *t = s + 1; return !lean_is_scalar(o) && lean_ptr_tag(o) == (unsigned)num(&t); }
  }
  return 0;
}
static int one(const char *s, lean_object *o) {
  switch (*s) {
  case '#': case '<': return 1;
  case 'Z': case 'N': return lean_is_scalar(o) || fresh(o, 1);
  case 'S': {
    for (int i = 0; i < nargs_; i++) if (args_[i] == o) {
      if (!may_share[i]) FAIL("the answer shares argument %d", i);
      shares[i]++; return 1;
    }
    size_t n = lean_string_size(o), len;
    if (n == 0 || lean_string_cstr(o)[n - 1] != 0) { FAIL("a string without its last byte"); return 0; }
    if (!utf8(lean_string_cstr(o), n - 1, &len)) { FAIL("a string that is not UTF-8"); return 0; }
    if (len != lean_string_len(o)) { FAIL("a string of length %zu says %zu", len, lean_string_len(o)); return 0; }
    if (lean_string_capacity(o) < n) { FAIL("a string over its capacity"); return 0; }
    return fresh(o, 1);
  }
  case 'B':
    if (lean_sarray_elem_size(o) != 1 || lean_sarray_size(o) > lean_sarray_capacity(o)) { FAIL("a bad byte array"); return 0; }
    return fresh(o, 1);
  case 'X': {
    lean_external_object *e = lean_to_external(o);
    if (!e->m_class || !e->m_data || o->m_other != 0) { FAIL("a bad external object"); return 0; }
    return fresh(o, s[1] == '!' ? -1 : 1);
  }
  case '[': {
    const char *t = s + 1; size_t n = lean_array_size(o);
    if (*t == '*') t++; else if ((size_t)num(&t) != n) { FAIL("an array of %zu elements", n); return 0; }
    t++;
    if (n > lean_array_capacity(o)) { FAIL("an array over its capacity"); return 0; }
    for (size_t i = 0; i < n; i++) if (!match(t, lean_array_cptr(o)[i], 0)) return 0;
    return fresh(o, 1);
  }
  case '(': {
    const char *t = s + 1; num(&t); t++;
    unsigned n = 0;
    while (*t != ';') {
      if (n >= lean_ctor_num_objs(o)) { FAIL("a constructor with %u fields", lean_ctor_num_objs(o)); return 0; }
      if (!match(t, lean_ctor_get(o, n), 0)) return 0;
      n++; skip(&t); if (*t == ' ') t++;
    }
    if (n != lean_ctor_num_objs(o)) { FAIL("a constructor with %u fields for %u", lean_ctor_num_objs(o), n); return 0; }
    t++;
    unsigned at = 8 * n;
    while (*t != ')') {
      unsigned w = (unsigned)num(&t); t++; u128 bound = num(&t); if (*t == ',') t++;
      uint64_t v = 0; memcpy(&v, (char *)(lean_ctor_obj_cptr(o)) + at, w);
      if ((u128)v >= bound) { FAIL("a scalar field %lu over its bound", v); return 0; }
      at += w;
    }
    unsigned size = 8 + at; size = (size + 7) / 8 * 8;
    if (lean_object_byte_size(o) != size) { FAIL("a constructor of %zu bytes for %u", lean_object_byte_size(o), size); return 0; }
    return fresh(o, 1);
  }
  }
  return 0;
}
static int match(const char *s, lean_object *o, int quiet) {
  const char *t = s;
  for (;;) {
    if (head(t, o)) return one(t, o);
    // the next alternative
    const char *u = t; char c = *u;
    if (c == '#' || c == '<') { u++; num(&u); }
    else if (c == 'X') { u++; if (*u == '!') u++; }
    else if (c == 'Z' || c == 'N' || c == 'S' || c == 'B') u++;
    else if (c == '[') { while (*u != '|') u++; u++; skip(&u); u++; }
    else if (c == '(') { while (*u != ':') u++; u++; while (*u != ';') { skip(&u); if (*u == ' ') u++; } while (*u != ')') u++; u++; }
    else { printf("bad shape %s\n", u); exit(2); }
    if (*u == '/') t = u + 1; else break;
  }
  if (!quiet) FAIL("no alternative of %.60s fits an object with tag %d", s, lean_is_scalar(o) ? -1 : (int)lean_ptr_tag(o));
  return 0;
}

// ---- arguments ----
static lean_object *open_(const char *path, unsigned mode) {
  lean_object *p = lean_mk_string(path);
  lean_object *r = lean_io_prim_handle_mk(p, mode); lean_dec(p);
  if (lean_io_result_is_error(r)) { lean_io_result_show_error(r); exit(3); }
  lean_object *h = lean_io_result_get_value(r); lean_inc(h); lean_dec(r); return h;
}
static lean_object *value(lean_object *r) {
  if (lean_io_result_is_error(r)) { lean_io_result_show_error(r); exit(3); }
  lean_object *h = lean_io_result_get_value(r); lean_inc(h); lean_dec(r); return h;
}
static lean_object *addr(const char *s) { // 4:a.b.c.d or 6:n (all segments n)
  int v6 = s[0] == '6'; const char *t = s + 2; int n = v6 ? 8 : 4;
  lean_object *arr = lean_mk_empty_array_with_capacity(lean_box(n));
  for (int i = 0; i < n; i++) { size_t k = (size_t)num(&t); if (*t == '.') t++; arr = lean_array_push(arr, lean_box(k)); }
  return arr;
}
static lean_object *build(const char *a, uint64_t *word) {
  lean_object *o = 0;
  const char *b = strchr(a, ':'); const char *v = b ? b + 1 : a;
  switch (a[0]) {
  case 's': o = lean_mk_string(v); break;
  case 'z': { // '|' stands for the zero byte
    size_t n = strlen(v); char *c = malloc(n + 1); for (size_t i = 0; i <= n; i++) c[i] = v[i] == '|' ? 0 : v[i];
    o = lean_mk_string_from_bytes(c, n); free(c); break; }
  case 'u': *word = strtoull(v, 0, 0); return 0;
  case 'n': o = lean_cstr_to_nat(v); break;
  case 'b': { size_t n = strlen(v); o = lean_alloc_sarray(1, n, n + 3); memcpy(lean_sarray_cptr(o), v, n); break; }
  case 'h': { unsigned m = v[0] - '0'; o = open_(v + 2, m); break; }
  case 'm': o = lean_io_basemutex_new(); if (v[0] == 'l') lean_io_basemutex_lock(o); break;
  case 'c': o = lean_io_condvar_new(); break;
  case 'r': o = lean_io_baserecmutex_new(); if (v[0] == 'l') lean_io_baserecmutex_lock(o); break;
  case 'q': o = lean_io_basesharedmutex_new();
    if (v[0] == 'w') lean_io_basesharedmutex_write(o); if (v[0] == 'r') lean_io_basesharedmutex_read(o); break;
  case 't': o = value(v[0] == 'm' ? lean_uv_timer_mk(1000, 0) : v[0] == 'u' ? lean_uv_udp_new() : lean_uv_tcp_new()); break;
  case 'A': { // socket address port@addr
    const char *t = v; unsigned port = (unsigned)num(&t); t++;
    lean_object *vec = addr(t); lean_object *sock = lean_alloc_ctor(0, 1, 2);
    lean_ctor_set(sock, 0, vec); lean_ctor_set_uint16(sock, 8, port);
    o = lean_alloc_ctor(t[0] == '6', 1, 0); lean_ctor_set(o, 0, sock); break; }
  case 'I': o = lean_alloc_ctor(v[0] == '6', 1, 0); lean_ctor_set(o, 0, addr(v)); break;
  case 'L': o = lean_alloc_ctor(0, 0, 2); lean_ctor_set_uint8(o, 0, v[0] - '0'); lean_ctor_set_uint8(o, 1, v[1] - '0'); break;
  default: printf("bad argument %s\n", a); exit(2);
  }
  *word = (uint64_t)o; return o;
}
// A copy of the bytes behind the count, through the fields of constructors and the elements of arrays.
typedef struct { lean_object *o; int rc; size_t n; char *copy; } Snap;
static Snap snaps[256]; static int nsnaps;
static size_t extent(lean_object *o) {
  if (lean_is_external(o)) return sizeof(lean_external_object);
  if (lean_ptr_tag(o) == LeanMPZ) return 8;
  return lean_object_byte_size(o);
}
static void snap(lean_object *o) {
  if (lean_is_scalar(o)) return;
  size_t n = extent(o); Snap *s = &snaps[nsnaps++]; s->o = o; s->rc = o->m_rc; s->n = n; s->copy = malloc(n);
  memcpy(s->copy, o, n);
  if (lean_is_ctor(o)) for (unsigned i = 0; i < lean_ctor_num_objs(o); i++) snap(lean_ctor_get(o, i));
  if (lean_is_array(o)) for (size_t i = 0; i < lean_array_size(o); i++) snap(lean_array_cptr(o)[i]);
}
static lean_object *bystanders[64];

static const Row *find(const char *name, int *index) {
  for (unsigned i = 0; i < NROWS; i++) if (!strcmp(rows[i].name, name)) { *index = i; return &rows[i]; }
  printf("no row %s\n", name); exit(2);
}
// Run one case at each count. `pre` prepares the files, `want` is the branch: ok, err or any.
static void run(const char *name, const char *note, const char *pre, const char *want, ...) {
  int index; const Row *row = find(name, &index); at_row = index;
  const char *a[6]; int n = 0; va_list l; va_start(l, want);
  for (const char *s; (s = va_arg(l, const char *)); ) a[n++] = s;
  va_end(l);
  int want_n = 0; while (row->params[want_n]) want_n++;
  if (n != want_n) { printf("%s has %d parameters\n", name, want_n); exit(2); }
  static const int counts[3] = {1, 2, 0};
  char label[256];
  for (int c = 0; c < 3; c++) {
    snprintf(label, sizeof label, "%s (%s) at count %d", name, note, counts[c]); current = label;
    if (pre && system(pre)) { printf("cannot prepare %s\n", pre); exit(3); }
    uint64_t w[6] = {0}; int owned[6] = {0}; nsnaps = 0; nseen = 0; nargs_ = n;
    int before[6];
    for (int i = 0; i < n; i++) {
      args_[i] = build(a[i], &w[i]); shares[i] = 0;
      may_share[i] = !strcmp(row->params[i], "@S") || !strcmp(row->params[i], "!S");
      owned[i] = row->params[i][0] == '!';
      lean_object *o = args_[i];
      if (o && !lean_is_scalar(o)) {
        if (counts[c] == 0) lean_mark_persistent(o);
        else if (counts[c] == 2) lean_inc(o);
        before[i] = o->m_rc; snap(o);
      }
      if (row->params[i][0] == 'h' && lean_ptr_tag(o) != (unsigned)atoi(row->params[i] + 1)) FAIL("argument %d has another tag", i);
      if (row->params[i][0] == '@' || row->params[i][0] == '!') {
        int m = nargs_; nargs_ = 0; reading = 1; if (!match(row->params[i] + 1, o, 0)) FAIL("argument %d has another shape", i); reading = 0; nargs_ = m;
      }
    }
    typedef uint64_t (*F)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
    uint64_t r = ((F)row->fn)(w[0], w[1], w[2], w[3], w[4]);
    calls++; row_calls[index]++;
    // the answer
    if (row->result[0] == 'w') {
      const char *t = row->result + 1; unsigned bytes = (unsigned)num(&t); t++; u128 bound = num(&t);
      if (bytes < 8) r &= (1ull << (8 * bytes)) - 1;
      if ((u128)r >= bound) FAIL("the scalar %lu is over its bound", r);
      if (c == 0) printf("  %-46s %-34s %lu\n", name, note, r);
      row_ok[index]++;
    } else {
      lean_object *o = (lean_object *)r;
      int io = row->result[0] == '(' && strstr(row->result, "/(1:");
      if (!match(row->result, o, 0)) FAIL("the answer has another shape");
      int err = io && lean_ptr_tag(o) == 1;
      if (err) row_err[index]++; else row_ok[index]++;
      if (!strcmp(want, "ok") && err) FAIL("an error was not expected");
      if (!strcmp(want, "err") && !err) FAIL("an error was expected");
      if (c == 0) {
        if (err) { lean_object *e = lean_io_result_get_error(o); lean_inc(e); unsigned tag = lean_ptr_tag(e);
          lean_object *m = lean_io_error_to_string(e); printf("  %-46s %-34s error %u: %.90s\n", name, note, tag, lean_string_cstr(m)); lean_dec(m); }
        else printf("  %-46s %-34s ok\n", name, note);
      }
    }
    // the arguments and everything else
    for (int i = 0; i < n; i++) {
      lean_object *o = args_[i];
      if (!o || lean_is_scalar(o)) continue;
      int want_rc = before[i] == 0 ? 0 : before[i] > 0 ? before[i] - owned[i] + shares[i] : before[i];
      if (before[i] > 0 && want_rc == 0) { // freed
        for (int k = 0; k < nsnaps; k++) if (snaps[k].o == o) snaps[k].o = 0;
        args_[i] = 0; continue;
      }
      if (o->m_rc != want_rc) FAIL("argument %d has count %d and not %d", i, o->m_rc, want_rc);
    }
    for (int k = 0; k < nsnaps; k++) {
      Snap *s = &snaps[k];
      if (s->o) {
        int top = 0; for (int i = 0; i < n; i++) if (args_[i] == s->o) top = 1;
        if (!top && s->o->m_rc != s->rc) FAIL("a part of an argument has count %d and not %d", s->o->m_rc, s->rc);
        if (memcmp(s->copy + 4, (char *)s->o + 4, s->n - 4)) FAIL("the contents of an argument changed");
      }
      free(s->copy);
    }
    for (int i = 0; i < 64; i++)
      if (bystanders[i]->m_rc != 1 || lean_string_size(bystanders[i]) != 6 || memcmp(lean_string_cstr(bystanders[i]), "other", 6))
        FAIL("another object changed");
    // release what this case owns
    if (row->result[0] != 'w') lean_dec((lean_object *)r);
    for (int i = 0; i < n; i++) {
      lean_object *o = args_[i];
      if (!o || lean_is_scalar(o) || before[i] == 0) continue;
      int left = before[i] > 0 ? before[i] - owned[i] : (counts[c] == 2 ? 2 : 1);
      while (left-- > 0) lean_dec(o);
    }
  }
}
static const char *part;
#define END ((const char *)0)
#include "cases.h"

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: calls DIR PARTS\n"); return 2; }
  argv = lean_setup_args(argc, argv);
  lean_initialize_runtime_module();
  lean_object *r = initialize_Init(1); if (lean_io_result_is_error(r)) return 4; lean_dec(r);
  r = initialize_Std_Async(1); if (lean_io_result_is_error(r)) return 4; lean_dec(r);
  lean_io_mark_end_initialization();
  lean_init_task_manager();
  for (int i = 0; i < 64; i++) bystanders[i] = lean_mk_string("other");
  char dir[] = "certilean-calls.XXXXXX"; if (chdir(argv[1]) || !mkdtemp(dir) || chdir(dir)) return 5;
  part = argv[2]; setvbuf(stdout, 0, _IOLBF, 0);
  cases();
  int missing = 0;
  for (unsigned i = 0; i < NROWS; i++) if (!row_calls[i]) missing++;
    else printf("ROW\t%s\t%d\t%d\t%d\t%d\n", rows[i].name, row_calls[i], row_ok[i], row_err[i], row_bad[i]);
  printf("%d calls of %zu rows, %d mismatches\n", calls, NROWS - missing, failures);
  return failures != 0;
}
