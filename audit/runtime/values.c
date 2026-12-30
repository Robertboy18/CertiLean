/* Check the ABI and the offsets of the foreign rows for kernel data. A bound
   variable carries one object field followed by its computed data word. */
#include <lean/lean.h>
#include <stdio.h>

extern void lean_initialize(void);
extern void lean_io_mark_end_initialization(void);
extern uint64_t lean_expr_mk_data(uint32_t, lean_object*, uint32_t, uint8_t, uint8_t, uint8_t, uint8_t);
extern uint64_t lean_expr_mk_app_data(uint64_t, uint64_t);
extern lean_object *lean_expr_dbg_to_string(lean_object*);
extern uint8_t lean_expr_eqv(lean_object*, lean_object*);
extern uint8_t lean_expr_equal(lean_object*, lean_object*);
extern uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
extern uint8_t lean_expr_lt(lean_object*, lean_object*);
extern uint8_t lean_expr_quick_lt(lean_object*, lean_object*);
extern uint64_t lean_level_mk_data(uint64_t, lean_object*, uint8_t, uint8_t);
extern uint8_t lean_level_eq(lean_object*, lean_object*);

#define CHECK(p) do { if (!(p)) { puts("MISMATCH " #p); return 1; } } while (0)

int main(void) {
  lean_initialize();
  lean_io_mark_end_initialization();
  for (uint64_t a = UINT64_MAX - 6; a; ++a) {
    uint64_t b = a - 1;
    for (uint64_t m = 0; m < 37; ++m) {
      uint64_t want = m ? (uint64_t)((__uint128_t)a * b % m) : a * b;
      CHECK(lean_uint64_mul_mod(a, b, m) == want);
    }
  }
  for (uint64_t i = 0; i < 16; ++i) {
    lean_object *index = lean_box(i);
    CHECK(lean_nat_hash(index) == i);
    CHECK(lean_level_mk_data(0, index, 0, 0) == (i << 40));
    CHECK(lean_level_eq(lean_box(0), lean_box(0)));
    uint64_t data = lean_expr_mk_data(0, lean_box(i+1), 0, 0, 0, 0, 0);
    CHECK(data == ((i+1) << 44));
    CHECK((lean_expr_mk_app_data(data, data) >> 44) == i+1);
    lean_object *e = lean_alloc_ctor(0, 1, 8);
    lean_ctor_set(e, 0, index);
    lean_ctor_set_uint64(e, sizeof(void*), data);
    CHECK(lean_expr_data(e) == data);
    CHECK(lean_expr_eqv(e, e) && lean_expr_equal(e, e));
    CHECK(!lean_expr_lt(e, e) && !lean_expr_quick_lt(e, e));
    CHECK(lean_expr_has_loose_bvar(e, index));
    CHECK(!lean_expr_has_loose_bvar(e, lean_box(i+1)));
    lean_object *text = lean_expr_dbg_to_string(e);
    CHECK(lean_is_string(text) && lean_string_len(text) > 0);
    lean_dec(text);
    lean_dec(e);
  }
  puts("259 modular products and 16 kernel values checked");
  return 0;
}
