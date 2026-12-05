/* A single-threaded C model of the three allocator externals that lean_alloc_ctor's body
   calls (lean.h:490, :502, :509-523), over CompCert's own malloc (C2C turns a call of the
   declared malloc into the builtin EF_malloc, whose semantics extcall_malloc_sem allocates
   [-8, sz) and stores sz at -8).  audit/compcert/AllocModel.v proves, at the Clight program
   clightgen makes of this file, that its three functions have exactly the outcomes of
   alloc_init_sem at the specs core_model_spec, LeanRuntimeHelpers.alloc_object_spec and
   (for the heartbeat) the empty no-effect result, and that those outcomes meet the three
   fields of HelperCtor.alloc_ctor_externals.  Not modelled: thread-local heaps, page
   refills, the heartbeat counter and allocation failure (see each function).

   The file includes lean.h of the pinned Lean (v4.35.0, as
   compose/alloc-model.sh passes it, with lean.h's LEAN_MIMALLOC from lean/config.h), so its
   struct declarations are lean.h's (the anonymous lean_object, lean.h:161-166) and each
   definition below has the type of lean.h's prototype of the same name: the C front end of
   clightgen rejects a definition whose type differs from a prototype in scope ("redefinition
   ... with a different type").  The prototypes: lean_inc_heartbeat, lean.h:490
   (void lean_inc_heartbeat(void)); lean_alloc_small_object_core, lean.h:502
   (lean_object * lean_alloc_small_object_core(unsigned sz)); mi_malloc, lean/mimalloc.h:109
   (void* mi_malloc(size_t size)); and the malloc it calls, lean.h:506 (void * malloc(size_t)). */

#include <lean/lean.h>

/* lean_inc_heartbeat (alloc.cpp.o): the real function adds 1 to the calling thread's
   heartbeat counter (incq %fs:0, a thread-local word outside the program's memory); the
   model does nothing, so it keeps every byte of the memory, as the field asks. */
void lean_inc_heartbeat(void)
{
}

/* mi_malloc (mimalloc.cpp.o): the real fast path pops a block from the thread-local heap's
   page for sizes up to 1024 bytes and stores the 8-byte 0 at offset 0 (5f8), otherwise it
   calls _mi_malloc_generic, which refills pages from the OS and may fail; the model takes
   a fresh CompCert malloc block and stores only the 32-bit 0 at offset 4 (the header word
   the field mi_malloc_layout fixes), with no heap, no page refill and no failure. */
void *mi_malloc(size_t sz)
{
  void *p = malloc(sz);
  *(unsigned int *)((char *)p + 4) = 0U;
  return p;
}

/* lean_alloc_small_object_core (mimalloc.cpp.o): the real function adds 1 to the heartbeat,
   pops a block from the thread-local heap's page (refilling it through _mi_malloc_generic
   on the slow path, which may fail), stores the 8-byte 0 at offset 0 (22538) and the 16-bit
   sz at offset 4 (2253f); the model takes a fresh CompCert malloc block and makes the same
   two stores, with no heartbeat, no heap, no page refill and no failure, and returns the
   block as lean.h's lean_object pointer (a pointer-to-pointer cast, the same value). */
lean_object *lean_alloc_small_object_core(unsigned sz)
{
  void *p = malloc(sz);
  *(unsigned long long *)p = 0ULL;
  *(unsigned short *)((char *)p + 4) = (unsigned short)sz;
  return (lean_object *)p;
}
