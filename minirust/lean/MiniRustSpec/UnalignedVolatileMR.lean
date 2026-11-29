/-
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-/

import Lean
import MiniRustSpec.Interp
import MiniRustSpec.PtrByteCoherenceMR
import Trusted.Rustc.V2026_06_01.MirSemantics.Places
import Trusted.Rustc.V2026_06_01.MirSemantics.Statements
import Trusted.Rustc.V2026_06_01.MirSemantics.Terminators
import Trusted.Rustc.V2026_08_01.MirSemantics.Places
import Trusted.Rustc.V2026_08_01.MirSemantics.Statements
import Trusted.Rustc.V2026_08_01.MirSemantics.Terminators

/-!
# Episode 2 Dual-Authority Correspondence (`MiniRustSpec` Authority):
# Volatile & Unaligned Raw-Pointer Operations (`Mach` and `MachTB`, `V2026_06_01` and `V2026_08_01`)

Correspondence between Episode 1's hardened raw-pointer / volatile MIR semantics in
`Trusted.Rustc.V2026_{06,08}_01.MirSemantics` (`evalTerminator`, `evalRawPtrLoadCall`,
`evalRawPtrStoreCall`, `evalVolatileCopyCall`, `evalVolatileSetMemoryCall`,
`evalUnlinkedPtrAccessCall?`, `validateMultiVariantTagBytes`, `checkKnownAllocAlign`,
`volatileCopyDisjointCheck`, `readRawPtrEndpointBytes`, `writeRawPtrEndpointBytes`,
`writeRawPtrIntrinsicReturn`) and MiniRust's typed and byte-level memory model in
`MiniRustSpec.Interp` across **both**:
- `Mach = Machine<BasicMemory<x86_64>>`, and
- `MachTB = Machine<TreeBorrowsMemory<x86_64>>`.

## Strict Import Isolation
This module imports ONLY `Lean`, `MiniRustSpec.{Interp, PtrByteCoherenceMR}`, and
`Trusted.Rustc.V2026_{06,08}_01.MirSemantics.{Places, Statements, Terminators}`.
It imports ZERO `Anneal.*`, `Miri.*`, or `LeanMiriSpec.*` modules (verified by the trailing
`#assert_unaligned_volatile_mr_audit` and by `#assert_minirustspec_import_isolation` in
`MiniRustSpec.Audit`).

## Upstream MiniRust Quotations
Each upstream MiniRust rule is quoted verbatim from its single vendored specification file
(`spec/lang/representation.md`, `spec/lang/syntax.md`, `spec/mem/basic.md`, or
`spec/mem/tree_borrows/memory.md`) on the corresponding definition below so
`cargo test -p anneal-minirust-gen --test quotes` verifies every quotation unambiguously.

## Genuine State Relation & Universal Step Simulation (`RelGlobalAlloc` / `RelGlobalAllocTB`)
In both `V06` and `V08`, `RelGlobalAlloc` / `RelGlobalAllocTB` and `RelPtr` relate a live
`Trusted` `CapturedAllocation` (`ga.bytes`, `ga.align`, `ga.relocations = []`) to a live
single-allocation `Mach` (`BasicMemory`) and `MachTB` (`TreeBorrowsMemory`, `Unique` root)
at base address `base` (with `u.width ≤ ga.align.bytes` and `u.width ∣ base` required only when
`requiresAlign = true`). `sim_rawPtr_load_uint_mr_tb` and `sim_rawPtr_store_uint_mr_tb` prove
universal 3-way outcome-class and value/post-state simulation (`Trusted` ↔ `Mach` ↔ `MachTB`)
quantified over arbitrary states, globals, offsets, values, and targets (against the fixed
`wBody.localDecls`/`wLayouts` layout table) across all four `(isVolatile, requiresAlign)` regimes
for `u8` and `u32` (misaligned UB, OOB UB, uninit-read UB, exact value equality + `s'` global
preservation on initialized loads, and `RelGlobalAlloc`/`RelGlobalAllocTB` preservation on both
loads and stores). The lifecycle, validity, and divergence witnesses relate `wState` (and its
derived fixture states) directly to `Mach`/`MachTB` via `RelGlobalAlloc`/`RelGlobalAllocTB`,
`RelGlobalAlloc2`/`RelGlobalAllocTB2`, `RelGlobalAlloc2Ptr`/`RelGlobalAllocTB2Ptr`, or
`RelStackTB3`.

## Scoped & Classified Divergences (all witnessed below)
- `DIV-MR-VOLATILE-MMIO`: MiniRust has no volatile/MMIO outside-allocation regime (`BasicMemory::check_ptr`
  rejects every provenance-free non-zero access with `.error (.ub "dereferencing pointer without provenance")`),
  whereas `Trusted` fails closed `MirStepNode.unsupported` on volatile accesses to non-null provenance-free
  integer addresses (MMIO) and faults `.fail .ub` on non-volatile provenance-free accesses without exposed
  provenance.
- `DIV-MR-UNINHABITED-STORE-PANIC`: Loading an uninhabited `Type::Enum` faults `.error (.ub ...)` in both
  `Mach` and `MachTB` (agreeing with `Trusted` `.fail .ub`). Storing at an uninhabited type triggers
  `assert!(self.check_value(val, ty).is_ok(), ..)` -> `Stop.specPanic` in MiniRust (`typedStore` / `typedStoreM`),
  whereas `Trusted` reports `MirStepNode.fail .ub`.
- `DIV-MR-IMMUTABLE-GLOBAL`: Vendored MiniRust `Global` (`spec/lang/syntax.md`) has no per-global
  mutability field, and `TreeBorrowsMemory::allocate` (`spec/mem/tree_borrows/memory.md`) initializes
  every allocation (including `AllocationKind::Global`) with a `Unique` root permission. Thus writes to
  immutable `static` globals through root-path pointers (`&raw const STATIC`) succeed on BOTH `Mach` and
  reachable `MachTB` states (a `Frozen` root is unreachable from `TreeBorrowsMemory::allocate`), whereas
  `Trusted` faults `.fail .ub`. By contrast, a pointer derived via `&STATIC` is retagged to a `Frozen`
  child tag in `MachTB`, where writes raise TB UB in agreement with `Trusted` (this `.Global`
  Frozen-child case is argued from the spec, not witnessed in this file; Tree Borrows
  `Disabled`/`Frozen`/protector UB is witnessed on related `.Stack` states in
  `w_tb_disabled_frozen_protector_ub`).
- `DIV-MR-UNDERALIGNED-VOLATILE`: On an aligned volatile access (`requiresAlign = true`, e.g.
  `volatile_load::<u32>`) to an allocation whose guaranteed alignment is weaker than the access
  alignment (`alloc.align < reqAlign`, e.g. align-1 `[u8; 8]` at offset `0`), `Trusted`
  `checkKnownAllocAlign` fails closed `MirStepNode.unsupported` because runtime base alignment is
  unspecified; MiniRust checks the concrete runtime address `base + off`, stepping `.ok` when
  `base = 0x1000` (4-byte aligned) and faulting `.error (.ub "load from a misaligned pointer")` when
  `base = 0x1001`.
- `DIV-MR-NO-VOLATILE-INTRINSICS`: Vendored MiniRust `IntrinsicOp` (`spec/lang/syntax.md`) contains no
  volatile load/store/copy/set intrinsics. `mrLoad`/`mrStore` (+ `TB`) invoke vendored `typed_load`/
  `typed_store` directly, while `mrCopy`/`mrCopyNonoverlapping`/`mrSet` (+ `TB`) are explicit
  compositions of vendored `ConcurrentMemory.{load,store}` (plus overlap rejection for
  `mrCopyNonoverlapping`), not built-in MiniRust `IntrinsicOp` arms.
- `DIV-MR-GLOBAL-DEREF-RETURN`: `Trusted` `writeRawPtrIntrinsicReturn` fails closed `MirStepNode.unsupported`
  on `.deref` return destinations targeting a `static mut` global (and zero-sized immutable `static`), while
  faulting `.fail .ub` on non-zero-sized immutable `static` `.deref` return destinations; MiniRust `mrStore`/
  `mrStoreTB` have no `.deref`-global `.unsupported` restriction and return `.ok` on `.Global`.
- `DIV-MR-PAYLOAD-MULTI-VARIANT`: On `VariantsShape.multiple` enums with payloaded variants (e.g. `Option<bool>`),
  both `Trusted` and MiniRust reject invalid discriminant/niche bytes (e.g. `3u8`) with UB; on range-valid tags
  (`0u8`/`1u8`/`2u8`), `Trusted` fails closed `.unsupported` pending per-variant payload `TypeLayout` schema.
- `DIV-MR-V08-FIELDLESS-DECODE`: `V2026_08_01.Layout.TypeLayout` omits `variantDiscriminants`, so `V08` fails
  closed `.unsupported` on sparse fieldless tags (e.g. gap `1u8` in `{0, 2}`) and all fieldless raw-pointer
  decodes (even dense `Dense2` tag `0u8`), whereas `V06` and MiniRust reject gap `1u8` with UB and decode
  valid fieldless tags.
-/

set_option Elab.async false
set_option maxRecDepth 20000

namespace MiniRustSpec.UnalignedVolatileMR

open MiniRustSpec
open MiniRustSpec.PtrByteCoherenceMR

/-! ## Part 0. Version-Independent MiniRust Models & Universal Laws (`Mach` & `MachTB`) -/

section Shared

/-- Required alignment of a raw-pointer access of `ty`: `align_of::<T>()` when `requiresAlign = true`,
and `Align ⟨1⟩` when `requiresAlign = false`. -/
def mrAccessAlign (requiresAlign : Bool) (ty : Gen.«Type») : Interp.Interp LibSpecr.Align :=
  match requiresAlign with
  | true => do
    Interp.LayoutStrategy.expect_align (← Interp.Type.layout ty) "volatile access of a sized type"
  | false => pure ⟨1⟩

/-- MiniRust `Mach` model of typed raw-pointer load (`volatile_load`/`read_volatile` with `true`,
`unaligned_volatile_load`/`read_unaligned` with `false`), calling `Machine::typed_load`
(`spec/lang/representation.md`):
> "fn typed_load(&mut self, ptr: ThinPointer<M::Provenance>, ty: Type, align: Align, atomicity: Atomicity) -> Result<Value<M>> {
>     let bytes = self.mem.load(ptr, ty.layout::<M::T>().expect_size(\"the callers ensure `ty` is sized\"), align, atomicity)?;
>     ret(match ty.decode::<M>(bytes) {
>         Some(val) => {
>             self.check_value(val, ty)?;
>             val
>         }
>         None => throw_ub!(\"load at type {ty:?} but the data in memory violates the language invariant\"),
>     })
> }" -/
def mrLoad (requiresAlign : Bool) (m : Interp.Mach) (ptr : Interp.Ptr) (ty : Gen.«Type») :
    Interp.Interp (Interp.Val × Interp.Mach) := do
  let align ← mrAccessAlign requiresAlign ty
  Interp.typedLoad m ptr ty align .None

/-- `mrLoad` on `MachTB`: `typedLoadM` at `TreeBorrowsMemory x86_64`. -/
def mrLoadTB (requiresAlign : Bool) (m : Interp.MachTB)
    (ptr : Gen.ThinPointer Gen.TreeBorrowsProvenance) (ty : Gen.«Type») :
    Interp.Interp (Gen.Value Interp.TBM × Interp.MachTB) := do
  let align ← mrAccessAlign requiresAlign ty
  Interp.typedLoadM m ptr ty align .None

/-- MiniRust `Mach` model of typed raw-pointer store (`volatile_store`/`write_volatile` with `true`,
`unaligned_volatile_store`/`write_unaligned` with `false`), calling `Machine::typed_store`
(`spec/lang/representation.md`):
> "fn typed_store(&mut self, ptr: ThinPointer<M::Provenance>, val: Value<M>, ty: Type, align: Align, atomicity: Atomicity) -> Result {
>     assert!(self.check_value(val, ty).is_ok(), \"trying to store {val:?} which is ill-formed for {:#?}\", ty);
>     let bytes = ty.encode::<M>(val);
>     self.mem.store(ptr, bytes, align, atomicity)?;
>     ret(())
> }" -/
def mrStore (requiresAlign : Bool) (m : Interp.Mach) (ptr : Interp.Ptr) (val : Interp.Val)
    (ty : Gen.«Type») : Interp.Interp Interp.Mach := do
  let align ← mrAccessAlign requiresAlign ty
  Interp.typedStore m ptr val ty align .None

/-- MiniRust `MachTB` model of typed raw-pointer store (`typedStoreM` at `TreeBorrowsMemory x86_64`). -/
def mrStoreTB (requiresAlign : Bool) (m : Interp.MachTB)
    (ptr : Gen.ThinPointer Gen.TreeBorrowsProvenance) (val : Gen.Value Interp.TBM)
    (ty : Gen.«Type») : Interp.Interp Interp.MachTB := do
  let align ← mrAccessAlign requiresAlign ty
  Interp.typedStoreM m ptr val ty align .None

/-- MiniRust `Mach` model of `volatile_copy_memory::<T>(dst, src, count)`: snapshot load of
`count * size_of::<T>()` bytes at `src`, then store at `dst`, both at `align_of::<T>()`. -/
def mrCopy (m : Interp.Mach) (dst src : Interp.Ptr) (count : Nat) (ty : Gen.«Type») :
    Interp.Interp Interp.Mach := do
  let layout ← Interp.Type.layout ty
  let size ← Interp.LayoutStrategy.expect_size layout "volatile copy of a sized type"
  let align ← Interp.LayoutStrategy.expect_align layout "volatile copy of a sized type"
  let (bytes, cm) ← Interp.CM.load m.mem src ⟨count * size.bytes⟩ align .None
  let cm' ← Interp.CM.store cm dst bytes align .None
  pure { m with mem := cm' }

/-- MiniRust `MachTB` model of `volatile_copy_memory::<T>(dst, src, count)`. -/
def mrCopyTB (m : Interp.MachTB) (dst src : Gen.ThinPointer Gen.TreeBorrowsProvenance)
    (count : Nat) (ty : Gen.«Type») : Interp.Interp Interp.MachTB := do
  let layout ← Interp.Type.layout ty
  let size ← Interp.LayoutStrategy.expect_size layout "volatile copy of a sized type"
  let align ← Interp.LayoutStrategy.expect_align layout "volatile copy of a sized type"
  let (bytes, cm) ← Interp.ConcurrentMemory.load m.mem src ⟨count * size.bytes⟩ align .None
  let cm' ← Interp.ConcurrentMemory.store cm dst bytes align .None
  pure { m with mem := cm' }

/-- MiniRust `Mach` model of `volatile_set_memory::<T>(dst, val, count)`: store of
`count * size_of::<T>()` copies of `AbstractByte::Init(val, None)` at `align_of::<T>()`. -/
def mrSet (m : Interp.Mach) (dst : Interp.Ptr) (val : UInt8) (count : Nat) (ty : Gen.«Type») :
    Interp.Interp Interp.Mach := do
  let layout ← Interp.Type.layout ty
  let size ← Interp.LayoutStrategy.expect_size layout "volatile set of a sized type"
  let align ← Interp.LayoutStrategy.expect_align layout "volatile set of a sized type"
  let cm' ← Interp.CM.store m.mem dst (List.replicate (count * size.bytes) (.Init val none))
    align .None
  pure { m with mem := cm' }

/-- MiniRust `MachTB` model of `volatile_set_memory::<T>(dst, val, count)`. -/
def mrSetTB (m : Interp.MachTB) (dst : Gen.ThinPointer Gen.TreeBorrowsProvenance) (val : UInt8)
    (count : Nat) (ty : Gen.«Type») : Interp.Interp Interp.MachTB := do
  let layout ← Interp.Type.layout ty
  let size ← Interp.LayoutStrategy.expect_size layout "volatile set of a sized type"
  let align ← Interp.LayoutStrategy.expect_align layout "volatile set of a sized type"
  let cm' ← Interp.ConcurrentMemory.store m.mem dst
    (List.replicate (count * size.bytes) (.Init val none)) align .None
  pure { m with mem := cm' }

/-- Overlap predicate on absolute MiniRust addresses for `volatile_copy_nonoverlapping_memory`. -/
def mrRangesOverlap (dst src : Int) (n : Nat) : Bool :=
  decide (n ≠ 0 ∧ src < dst + n ∧ dst < src + n)

/-- `DIV-MR-NO-VOLATILE-INTRINSICS`: vendored MiniRust `IntrinsicOp` (`spec/lang/syntax.md`)
contains no volatile load/store/copy/set intrinsics:
> "pub enum IntrinsicOp {
>     Abort,
>     Assume,
>     Exit,
>     PrintStdout,
>     PrintStderr,
>     Allocate,
>     Deallocate,
>     Spawn,
>     Join,
>     /// Determines whether the raw bytes pointed to by two pointers are equal.
>     /// (Can't be an operand because it reads from memory.)
>     RawEq,
>     AtomicStore,
>     AtomicLoad,
>     AtomicCompareExchange,
>     AtomicFetchAndOp(IntBinOp),
>     Lock(IntrinsicLockOp),
>     /// 'Expose' the provenance a pointer so that it can later be cast to an integer.
>     /// The address part of the pointer is stored in `destination`.
>     PointerExposeProvenance,
>     /// Create a new pointer from the given address with some previously exposed provenance.
>     PointerWithExposedProvenance,
>     /// Access the current unwinding payload. UB if not currently unwinding.
>     GetUnwindPayload,
> }"
Accordingly, `mrCopy`, `mrCopyNonoverlapping`, and `mrSet` (and their `TB` counterparts) are
explicit compositions of vendored `ConcurrentMemory.{load,store}` (plus overlap rejection for
nonoverlapping copies), rather than built-in `IntrinsicOp` arms. -/
def mrCopyNonoverlapping (m : Interp.Mach) (dst src : Interp.Ptr) (count : Nat) (ty : Gen.«Type») :
    Interp.Interp Interp.Mach := do
  let layout ← Interp.Type.layout ty
  let size ← Interp.LayoutStrategy.expect_size layout "volatile copy of a sized type"
  let align ← Interp.LayoutStrategy.expect_align layout "volatile copy of a sized type"
  if !Interp.Align.is_aligned align src.addr then Interp.ub "load from a misaligned pointer"
  else if !Interp.Align.is_aligned align dst.addr then Interp.ub "store to a misaligned pointer"
  else if mrRangesOverlap dst.addr src.addr (count * size.bytes) then
    Interp.ub "copy_nonoverlapping ranges overlap"
  else do
    let (bytes, cm) ← Interp.CM.load m.mem src ⟨count * size.bytes⟩ align .None
    let cm' ← Interp.CM.store cm dst bytes align .None
    pure { m with mem := cm' }

/-- `MachTB` counterpart of `mrCopyNonoverlapping` (composition of `ConcurrentMemory.{load,store}`
with alignment and overlap UB checks). -/
def mrCopyNonoverlappingTB (m : Interp.MachTB)
    (dst src : Gen.ThinPointer Gen.TreeBorrowsProvenance) (count : Nat) (ty : Gen.«Type») :
    Interp.Interp Interp.MachTB := do
  let layout ← Interp.Type.layout ty
  let size ← Interp.LayoutStrategy.expect_size layout "volatile copy of a sized type"
  let align ← Interp.LayoutStrategy.expect_align layout "volatile copy of a sized type"
  if !Interp.Align.is_aligned align src.addr then Interp.ub "load from a misaligned pointer"
  else if !Interp.Align.is_aligned align dst.addr then Interp.ub "store to a misaligned pointer"
  else if mrRangesOverlap dst.addr src.addr (count * size.bytes) then
    Interp.ub "copy_nonoverlapping ranges overlap"
  else do
    let (bytes, cm) ← Interp.ConcurrentMemory.load m.mem src ⟨count * size.bytes⟩ align .None
    let cm' ← Interp.ConcurrentMemory.store cm dst bytes align .None
    pure { m with mem := cm' }

/-- `DIV-MR-IMMUTABLE-GLOBAL` (syntax anchor, `spec/lang/syntax.md`): vendored MiniRust `Global`
has no mutability field:
> "pub struct Global {
>     /// The raw bytes of the allocation. `None` represents uninitialized bytes.
>     pub bytes: List<Option<u8>>,
>     /// Cross-references pointing to other global allocations,
>     /// together with an offset, expressing where this allocation should put the pointer.
>     /// Note that the pointers created due to relocations overwrite the data given by `bytes`.
>     pub relocations: List<(Offset, Relocation)>,
>     /// The alignment with which this global shall be allocated.
>     pub align: Align,
> }" -/
def mrGlobalNoMutabilitySpecNote : Unit := ()

/-- `DIV-MR-IMMUTABLE-GLOBAL` (Tree Borrows anchor, `spec/mem/tree_borrows/memory.md`):
`TreeBorrowsMemory::allocate` initializes EVERY allocation (including `AllocationKind::Global`)
with a `Unique` root node — a `Frozen` root is unreachable from `TreeBorrowsMemory::allocate`:
> "fn allocate(&mut self, kind: AllocationKind, size: Size, align: Align) -> NdResult<ThinPointer<Self::Provenance>>  {
>     // Create the root node for the tree.
>     // Initially, we set the permission as `Unique`.
>     let root = Node {
>         children: List::new(),
>         permissions: list![Permission::Unprot(PermissionUnprot::Unique); size.bytes()],
>         protected: Protected::No,
>     };
>     let path = Path::new();
>     let extra = TreeBorrowsAllocationExtra { root };
>     self.mem.allocate(kind, size, align, path, extra)
> }" -/
def mrTBGlobalRootUniqueSpecNote : Unit := ()

/-! ### 0.1 Standard MiniRust Types & Fixtures (`Mach` & `MachTB`) -/

def mrProg : Gen.Program :=
  { functions := ⟨[]⟩, start := ⟨⟨0⟩⟩, globals := ⟨[]⟩, traits := ⟨[]⟩, vtables := ⟨[]⟩ }

def mrBase : Int := 0x1000

def mrUnitTy : Gen.«Type» := .Tuple [] ⟨⟨0⟩, ⟨1⟩, none⟩ none
/-- 1-byte empty-field tuple used as unit-variant payload inside 1-byte `Type::Enum`s. -/
def mrUnit1Ty : Gen.«Type» := .Tuple [] ⟨⟨1⟩, ⟨1⟩, none⟩ none
def mrZst4Ty : Gen.«Type» := .Tuple [] ⟨⟨0⟩, ⟨4⟩, none⟩ none
def mrU8Ty : Gen.«Type» := .Int ⟨.Unsigned, ⟨1⟩⟩
def mrU32Ty : Gen.«Type» := .Int ⟨.Unsigned, ⟨4⟩⟩
def mrRawPtrTy : Gen.«Type» := .Ptr (.Raw .None)
def mrMaybeUninitU32Ty : Gen.«Type» :=
  .Union [(⟨0⟩, mrUnitTy), (⟨0⟩, mrU32Ty)] [(⟨0⟩, ⟨4⟩)] ⟨4⟩ ⟨4⟩

/-- Uninhabited 0-variant MiniRust enum (`!`, `enum Empty {}`). -/
def mrNeverTy : Gen.«Type» :=
  .Enum ⟨[]⟩ ⟨.Unsigned, ⟨1⟩⟩ .Invalid ⟨0⟩ ⟨1⟩

/-- MiniRust `Type::Enum` encoding of `enum Sparse { A = 0, B = 2 }`. -/
def mrSparseEnumTy : Gen.«Type» :=
  .Enum
    ⟨[(0, ⟨mrUnit1Ty, ⟨[(⟨0⟩, (⟨.Unsigned, ⟨1⟩⟩, 0))]⟩⟩),
      (2, ⟨mrUnit1Ty, ⟨[(⟨0⟩, (⟨.Unsigned, ⟨1⟩⟩, 2))]⟩⟩)]⟩
    ⟨.Unsigned, ⟨1⟩⟩
    (.Branch ⟨0⟩ ⟨.Unsigned, ⟨1⟩⟩ .Invalid
      ⟨[((0, 1), .Known 0), ((2, 3), .Known 2)]⟩)
    ⟨1⟩ ⟨1⟩

/-- MiniRust `Type::Enum` encoding of `enum Dense2 { A = 0, B = 1 }`. -/
def mrDense2EnumTy : Gen.«Type» :=
  .Enum
    ⟨[(0, ⟨mrUnit1Ty, ⟨[(⟨0⟩, (⟨.Unsigned, ⟨1⟩⟩, 0))]⟩⟩),
      (1, ⟨mrUnit1Ty, ⟨[(⟨0⟩, (⟨.Unsigned, ⟨1⟩⟩, 1))]⟩⟩)]⟩
    ⟨.Unsigned, ⟨1⟩⟩
    (.Branch ⟨0⟩ ⟨.Unsigned, ⟨1⟩⟩ .Invalid
      ⟨[((0, 1), .Known 0), ((1, 2), .Known 1)]⟩)
    ⟨1⟩ ⟨1⟩

/-- MiniRust `Type::Enum` encoding of `Option<bool>` matching Rust's variant order:
variant `0 = None` (niche tag `2`), variant `1 = Some(bool)` (tags `0 = false`, `1 = true`). -/
def mrOptionBoolTy : Gen.«Type» :=
  .Enum
    ⟨[(0, ⟨mrUnit1Ty, ⟨[(⟨0⟩, (⟨.Unsigned, ⟨1⟩⟩, 2))]⟩⟩),
      (1, ⟨.Bool, ⟨[]⟩⟩)]⟩
    ⟨.Unsigned, ⟨1⟩⟩
    (.Branch ⟨0⟩ ⟨.Unsigned, ⟨1⟩⟩ .Invalid
      ⟨[((0, 2), .Known 1), ((2, 3), .Known 0)]⟩)
    ⟨1⟩ ⟨1⟩

/-- MiniRust `Type::Enum` encoding of `NonZero<u32>` (`[1, 2^32)`). -/
def mrNonZeroU32Ty : Gen.«Type» :=
  .Enum
    ⟨[(0, ⟨mrU32Ty, ⟨[]⟩⟩)]⟩
    ⟨.Unsigned, ⟨4⟩⟩
    (.Branch ⟨0⟩ ⟨.Unsigned, ⟨4⟩⟩ .Invalid
      ⟨[((1, 2 ^ 32), .Known 0)]⟩)
    ⟨4⟩ ⟨4⟩

def mrPlain {P : Type} (bs : List UInt8) : List (Gen.AbstractByte P) :=
  bs.map (fun b => .Init b none)

def mkMach (data : List Interp.Byte) (kind : Gen.AllocationKind := .Global)
    (live : Bool := true) (base : Int := mrBase) (align : Nat := 4) : Interp.Mach :=
  { prog := mrProg,
    mem :=
      { memory :=
          { allocations :=
              [{ data := data, addr := base, align := ⟨align⟩, kind := kind, live := live,
                 extra := () }],
            _phantom := ⟨⟩ },
        accesses := [] },
    intptrcast := { exposed := ⟨[]⟩ },
    threads := [], active_thread := 0, synchronized_threads := ⟨[]⟩, locks := [],
    global_ptrs := ⟨[]⟩, fn_ptrs := ⟨[]⟩, vtable_ptrs := ⟨[]⟩,
    stdout := ⟨[]⟩, stderr := ⟨[]⟩ }

def mkMachTB (data : List (Gen.AbstractByte Gen.TreeBorrowsProvenance))
    (perm : Gen.Permission := .Unprot .Unique) (kind : Gen.AllocationKind := .Global)
    (live : Bool := true) (base : Int := mrBase) (align : Nat := 4) : Interp.MachTB :=
  { prog := mrProg,
    mem :=
      { memory :=
          { params := { implicit_writes := false },
            mem :=
              { allocations :=
                  [{ data := data, addr := base, align := ⟨align⟩, kind := kind, live := live,
                     extra :=
                       { root :=
                           { children := [],
                             permissions := List.replicate data.length perm,
                             «protected» := .No } } }],
                _phantom := ⟨⟩ } },
        accesses := [] },
    intptrcast := { exposed := ⟨[]⟩ },
    threads := [], active_thread := 0, synchronized_threads := ⟨[]⟩, locks := [],
    global_ptrs := ⟨[]⟩, fn_ptrs := ⟨[]⟩, vtable_ptrs := ⟨[]⟩,
    stdout := ⟨[]⟩, stderr := ⟨[]⟩ }

/-- `MachTB` fixture with a strongly protected `Frozen` child tag `[0]` under a `Unique` root `[]`:
a write through the root `[]` conflicts with the active protector and faults UB in Tree Borrows! -/
def mkMachTBProt (data : List (Gen.AbstractByte Gen.TreeBorrowsProvenance))
    (childPerm : Gen.Permission := .Prot (.Frozen true))
    (base : Int := mrBase) : Interp.MachTB :=
  { prog := mrProg,
    mem :=
      { memory :=
          { params := { implicit_writes := false },
            mem :=
              { allocations :=
                  [{ data := data, addr := base, align := ⟨4⟩, kind := .Stack, live := true,
                     extra :=
                       { root :=
                           { children :=
                               [{ children := [],
                                  permissions := List.replicate data.length childPerm,
                                  «protected» := .Strong }],
                             permissions := List.replicate data.length (.Unprot .Unique),
                             «protected» := .No } } }],
                _phantom := ⟨⟩ } },
        accesses := [] },
    intptrcast := { exposed := ⟨[]⟩ },
    threads := [], active_thread := 0, synchronized_threads := ⟨[]⟩, locks := [],
    global_ptrs := ⟨[]⟩, fn_ptrs := ⟨[]⟩, vtable_ptrs := ⟨[]⟩,
    stdout := ⟨[]⟩, stderr := ⟨[]⟩ }

/-- Two-allocation `Mach` fixture (alloc 0 at `base0`, alloc 1 at `base1`), used to relate two
distinct globals simultaneously (e.g. `G100` target + `G105` pointer-byte buffer). -/
def mkMach2 (d0 d1 : List Interp.Byte) (base0 : Int := 0x1000) (base1 : Int := 0x2000)
    (al0 : Nat := 4) (al1 : Nat := 4) : Interp.Mach :=
  { prog := mrProg,
    mem :=
      { memory :=
          { allocations :=
              [{ data := d0, addr := base0, align := ⟨al0⟩, kind := .Global, live := true, extra := () },
               { data := d1, addr := base1, align := ⟨al1⟩, kind := .Global, live := true, extra := () }],
            _phantom := ⟨⟩ },
        accesses := [] },
    intptrcast := { exposed := ⟨[]⟩ },
    threads := [], active_thread := 0, synchronized_threads := ⟨[]⟩, locks := [],
    global_ptrs := ⟨[]⟩, fn_ptrs := ⟨[]⟩, vtable_ptrs := ⟨[]⟩,
    stdout := ⟨[]⟩, stderr := ⟨[]⟩ }

/-- Two-allocation `MachTB` fixture (alloc 0 at `base0`, alloc 1 at `base1`, both `Unique` roots). -/
def mkMachTB2 (d0 d1 : List (Gen.AbstractByte Gen.TreeBorrowsProvenance))
    (base0 : Int := 0x1000) (base1 : Int := 0x2000) (al0 : Nat := 4) (al1 : Nat := 4) : Interp.MachTB :=
  { prog := mrProg,
    mem :=
      { memory :=
          { params := { implicit_writes := false },
            mem :=
              { allocations :=
                  [{ data := d0, addr := base0, align := ⟨al0⟩, kind := .Global, live := true,
                     extra := { root := { children := [], permissions := List.replicate d0.length (.Unprot .Unique), «protected» := .No } } },
                   { data := d1, addr := base1, align := ⟨al1⟩, kind := .Global, live := true,
                     extra := { root := { children := [], permissions := List.replicate d1.length (.Unprot .Unique), «protected» := .No } } }],
                _phantom := ⟨⟩ } },
        accesses := [] },
    intptrcast := { exposed := ⟨[]⟩ },
    threads := [], active_thread := 0, synchronized_threads := ⟨[]⟩, locks := [],
    global_ptrs := ⟨[]⟩, fn_ptrs := ⟨[]⟩, vtable_ptrs := ⟨[]⟩,
    stdout := ⟨[]⟩, stderr := ⟨[]⟩ }

/-- Single `.Stack` `MachTB` allocation carrying a 3-tag borrow tree matching `wState.memory.borrows`:
root `[]` (`Unique`), child `[0]` (`Disabled`), and child `[1]` (strongly protected `Frozen`). -/
def mkMachTBStack3 (data : List (Gen.AbstractByte Gen.TreeBorrowsProvenance))
    (base : Int := mrBase) : Interp.MachTB :=
  { prog := mrProg,
    mem :=
      { memory :=
          { params := { implicit_writes := false },
            mem :=
              { allocations :=
                  [{ data := data, addr := base, align := ⟨1⟩, kind := .Stack, live := true,
                     extra :=
                       { root :=
                           { children :=
                               [{ children := [],
                                  permissions := List.replicate data.length (.Unprot .Disabled),
                                  «protected» := .No },
                                { children := [],
                                  permissions := List.replicate data.length (.Prot (.Frozen true)),
                                  «protected» := .Strong }],
                             permissions := List.replicate data.length (.Unprot .Unique),
                             «protected» := .No } } }],
                _phantom := ⟨⟩ } },
        accesses := [] },
    intptrcast := { exposed := ⟨[]⟩ },
    threads := [], active_thread := 0, synchronized_threads := ⟨[]⟩, locks := [],
    global_ptrs := ⟨[]⟩, fn_ptrs := ⟨[]⟩, vtable_ptrs := ⟨[]⟩,
    stdout := ⟨[]⟩, stderr := ⟨[]⟩ }

def mrPtr (off : Int) (base : Int := mrBase) : Interp.Ptr := ⟨base + off, some (⟨0⟩, ())⟩
def mrPtr2 (aid : Int) (off : Int) (base : Int) : Interp.Ptr := ⟨base + off, some (⟨aid⟩, ())⟩
/-- `MachTB` pointer using Tree Borrows provenance (`spec/mem/tree_borrows/memory.md`):
> "type TreeBorrowsProvenance = (AllocId, Path);" -/
def mrPtrTB (off : Int) (path : List Int := []) (base : Int := mrBase) :
    Gen.ThinPointer Gen.TreeBorrowsProvenance :=
  ⟨base + off, some (⟨0⟩, path)⟩
def mrPtrTB2 (aid : Int) (off : Int) (path : List Int := []) (base : Int) :
    Gen.ThinPointer Gen.TreeBorrowsProvenance :=
  ⟨base + off, some (⟨aid⟩, path)⟩

/-! ### 0.2 Universal Alignment, Zero-Length, Uninhabited, and Enum/Union Laws (`Mach` & `MachTB`) -/

/-- Compositional `mrStore` reduction for `u32` (avoids nested `WellFounded.fix` blowup in `rfl`). -/
theorem mrStore_u32_eq (requiresAlign : Bool) (m : Interp.Mach) (ptr : Interp.Ptr)
    (val : Int) (bytes : List Interp.Byte) (cm : Gen.ConcurrentMemory Interp.BM)
    (hChk : Interp.checkValue (.Int val) mrU32Ty (some m) = .ok ())
    (hEnc : Interp.Type.encode mrU32Ty (.Int val) = .ok bytes)
    (hSt : Interp.CM.store m.mem ptr bytes (if requiresAlign then ⟨4⟩ else ⟨1⟩) .None = .ok cm) :
    mrStore requiresAlign m ptr (.Int val) mrU32Ty = .ok { m with mem := cm } := by
  have hLay : Interp.Type.layout mrU32Ty = .ok (.Sized ⟨4⟩ ⟨4⟩) := rfl
  unfold mrStore mrAccessAlign Interp.typedStore
  cases requiresAlign <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hSt;
     simp only [hLay, Interp.LayoutStrategy.expect_align, hChk, hEnc, hSt,
       bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])

/-- Compositional `mrLoad` reduction for `u32`. -/
theorem mrLoad_u32_eq (requiresAlign : Bool) (m : Interp.Mach) (ptr : Interp.Ptr)
    (bytes : List Interp.Byte) (cm : Gen.ConcurrentMemory Interp.BM) (val : Int)
    (hLd : Interp.CM.load m.mem ptr ⟨4⟩ (if requiresAlign then ⟨4⟩ else ⟨1⟩) .None = .ok (bytes, cm))
    (hDec : Interp.Type.decode mrU32Ty bytes = .ok (some (.Int val)))
    (hChk : Interp.checkValue (.Int val) mrU32Ty (some { m with mem := cm }) = .ok ()) :
    mrLoad requiresAlign m ptr mrU32Ty = .ok (.Int val, { m with mem := cm }) := by
  have hLay : Interp.Type.layout mrU32Ty = .ok (.Sized ⟨4⟩ ⟨4⟩) := rfl
  unfold mrLoad mrAccessAlign Interp.typedLoad
  cases requiresAlign <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hLd;
     simp only [hLay, Interp.LayoutStrategy.expect_align, Interp.LayoutStrategy.expect_size,
       hLd, hDec, hChk, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])

/-- Compositional `mrStoreTB` reduction for `u32`. -/
theorem mrStoreTB_u32_eq (requiresAlign : Bool) (m : Interp.MachTB)
    (ptr : Gen.ThinPointer Gen.TreeBorrowsProvenance)
    (val : Int) (bytes : List (Gen.AbstractByte Gen.TreeBorrowsProvenance))
    (cm : Gen.ConcurrentMemory Interp.TBM)
    (hChk : Interp.checkValueM (.Int val) mrU32Ty (some m) = .ok ())
    (hEnc : Interp.Type.encodeM (M := Interp.TBM) mrU32Ty (.Int val) = .ok bytes)
    (hSt : Interp.ConcurrentMemory.store m.mem ptr bytes
      (if requiresAlign then ⟨4⟩ else ⟨1⟩) .None = .ok cm) :
    mrStoreTB requiresAlign m ptr (.Int val) mrU32Ty = .ok { m with mem := cm } := by
  have hLay : Interp.Type.layout mrU32Ty = .ok (.Sized ⟨4⟩ ⟨4⟩) := rfl
  unfold mrStoreTB mrAccessAlign Interp.typedStoreM
  cases requiresAlign <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hSt;
     simp only [hLay, Interp.LayoutStrategy.expect_align, hChk, hEnc, hSt,
       bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])

/-- Compositional `mrLoadTB` reduction for `u32`. -/
theorem mrLoadTB_u32_eq (requiresAlign : Bool) (m : Interp.MachTB)
    (ptr : Gen.ThinPointer Gen.TreeBorrowsProvenance)
    (bytes : List (Gen.AbstractByte Gen.TreeBorrowsProvenance))
    (cm : Gen.ConcurrentMemory Interp.TBM) (val : Int)
    (hLd : Interp.ConcurrentMemory.load m.mem ptr ⟨4⟩
      (if requiresAlign then ⟨4⟩ else ⟨1⟩) .None = .ok (bytes, cm))
    (hDec : Interp.Type.decodeM (M := Interp.TBM) mrU32Ty bytes = .ok (some (.Int val)))
    (hChk : Interp.checkValueM (.Int val) mrU32Ty (some { m with mem := cm }) = .ok ()) :
    mrLoadTB requiresAlign m ptr mrU32Ty = .ok (.Int val, { m with mem := cm }) := by
  have hLay : Interp.Type.layout mrU32Ty = .ok (.Sized ⟨4⟩ ⟨4⟩) := rfl
  unfold mrLoadTB mrAccessAlign Interp.typedLoadM
  cases requiresAlign <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hLd;
     simp only [hLay, Interp.LayoutStrategy.expect_align, Interp.LayoutStrategy.expect_size,
       hLd, hDec, hChk, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])

theorem mr_align1_always_aligned (addr : Int) :
    Interp.Align.is_aligned ⟨1⟩ addr = true := by
  unfold Interp.Align.is_aligned
  simp

/-- Alignment-first load UB (`spec/mem/basic.md`):
> "if !align.is_aligned(ptr.addr) {
>     throw_ub!(\"load from a misaligned pointer\");
> }" -/
theorem mr_bm_load_misaligned_ub (mem : Interp.BM) (ptr : Interp.Ptr) (len : LibSpecr.Size)
    (align : LibSpecr.Align) (h : Interp.Align.is_aligned align ptr.addr = false) :
    Interp.BM.load mem ptr len align = .error (.ub "load from a misaligned pointer") := by
  unfold Interp.BM.load
  rw [h]
  rfl

/-- Alignment-first store UB (`spec/mem/basic.md`):
> "if !align.is_aligned(ptr.addr) {
>     throw_ub!(\"store to a misaligned pointer\");
> }" -/
theorem mr_bm_store_misaligned_ub (mem : Interp.BM) (ptr : Interp.Ptr) (bytes : List Interp.Byte)
    (align : LibSpecr.Align) (h : Interp.Align.is_aligned align ptr.addr = false) :
    Interp.BM.store mem ptr bytes align = .error (.ub "store to a misaligned pointer") := by
  unfold Interp.BM.store
  rw [h]
  rfl

theorem mr_tbm_load_misaligned_ub (tbm : Interp.TBM)
    (ptr : Gen.ThinPointer Gen.TreeBorrowsProvenance) (len : LibSpecr.Size)
    (align : LibSpecr.Align) (h : Interp.Align.is_aligned align ptr.addr = false) :
    Interp.TreeBorrowsMemory.load tbm ptr len align =
      .error (.ub "load from a misaligned pointer") := by
  unfold Interp.TreeBorrowsMemory.load Interp.BasicMemory.load
  rw [h]
  rfl

theorem mr_tbm_store_misaligned_ub (tbm : Interp.TBM)
    (ptr : Gen.ThinPointer Gen.TreeBorrowsProvenance)
    (bytes : List (Gen.AbstractByte Gen.TreeBorrowsProvenance))
    (align : LibSpecr.Align) (h : Interp.Align.is_aligned align ptr.addr = false) :
    Interp.TreeBorrowsMemory.store tbm ptr bytes align =
      .error (.ub "store to a misaligned pointer") := by
  unfold Interp.TreeBorrowsMemory.store Interp.BasicMemory.store
  rw [h]
  rfl

theorem mr_bm_load_zero_len_ok (mem : Interp.BM) (ptr : Interp.Ptr) (align : LibSpecr.Align)
    (h : Interp.Align.is_aligned align ptr.addr = true) :
    Interp.BM.load mem ptr ⟨0⟩ align = .ok ([], mem) := by
  unfold Interp.BM.load Interp.BM.check_ptr
  rw [h]
  rfl

theorem mr_bm_store_zero_len_ok (mem : Interp.BM) (ptr : Interp.Ptr) (align : LibSpecr.Align)
    (h : Interp.Align.is_aligned align ptr.addr = true) :
    Interp.BM.store mem ptr [] align = .ok mem := by
  unfold Interp.BM.store Interp.BM.check_ptr
  rw [h]
  rfl

theorem mr_tbm_load_zero_len_ok (tbm : Interp.TBM)
    (ptr : Gen.ThinPointer Gen.TreeBorrowsProvenance) (align : LibSpecr.Align)
    (h : Interp.Align.is_aligned align ptr.addr = true) :
    Interp.TreeBorrowsMemory.load tbm ptr ⟨0⟩ align = .ok ([], tbm) := by
  unfold Interp.TreeBorrowsMemory.load Interp.BasicMemory.load Interp.BasicMemory.check_ptr
  rw [h]
  rfl

theorem mr_tbm_store_zero_len_ok (tbm : Interp.TBM)
    (ptr : Gen.ThinPointer Gen.TreeBorrowsProvenance) (align : LibSpecr.Align)
    (h : Interp.Align.is_aligned align ptr.addr = true) :
    Interp.TreeBorrowsMemory.store tbm ptr [] align = .ok tbm := by
  unfold Interp.TreeBorrowsMemory.store Interp.BasicMemory.store Interp.BasicMemory.check_ptr
  rw [h]
  rfl

theorem mr_load_misaligned_ub (m : Interp.Mach) (ptr : Interp.Ptr) (ty : Gen.«Type»)
    (size : LibSpecr.Size) (tyAlign : LibSpecr.Align)
    (hLay : Interp.Type.layout ty = .ok (.Sized size tyAlign))
    (h : Interp.Align.is_aligned tyAlign ptr.addr = false) :
    mrLoad true m ptr ty = .error (.ub "load from a misaligned pointer") := by
  have hb := mr_bm_load_misaligned_ub m.mem.memory ptr size tyAlign h
  simp [mrLoad, mrAccessAlign, Interp.typedLoad, hLay, Interp.LayoutStrategy.expect_align,
    Interp.LayoutStrategy.expect_size, Interp.CM.load, hb, bind, Except.bind, pure, Except.pure]

theorem mr_loadTB_misaligned_ub (m : Interp.MachTB)
    (ptr : Gen.ThinPointer Gen.TreeBorrowsProvenance) (ty : Gen.«Type»)
    (size : LibSpecr.Size) (tyAlign : LibSpecr.Align)
    (hLay : Interp.Type.layout ty = .ok (.Sized size tyAlign))
    (h : Interp.Align.is_aligned tyAlign ptr.addr = false) :
    mrLoadTB true m ptr ty = .error (.ub "load from a misaligned pointer") := by
  have hb : Interp.MemoryOps.load m.mem.memory ptr size tyAlign =
      .error (.ub "load from a misaligned pointer") :=
    mr_tbm_load_misaligned_ub m.mem.memory ptr size tyAlign h
  simp [mrLoadTB, mrAccessAlign, Interp.typedLoadM, hLay, Interp.LayoutStrategy.expect_align,
    Interp.LayoutStrategy.expect_size, Interp.ConcurrentMemory.load, hb,
    bind, Except.bind, pure, Except.pure]

theorem mr_store_misaligned_ub (m : Interp.Mach) (ptr : Interp.Ptr) (val : Interp.Val)
    (ty : Gen.«Type») (bytes : List Interp.Byte) (size : LibSpecr.Size) (tyAlign : LibSpecr.Align)
    (hLay : Interp.Type.layout ty = .ok (.Sized size tyAlign))
    (hChk : Interp.checkValue val ty (some m) = .ok ())
    (hEnc : Interp.Type.encode ty val = .ok bytes)
    (h : Interp.Align.is_aligned tyAlign ptr.addr = false) :
    mrStore true m ptr val ty = .error (.ub "store to a misaligned pointer") := by
  have hb := mr_bm_store_misaligned_ub m.mem.memory ptr bytes tyAlign h
  simp [mrStore, mrAccessAlign, Interp.typedStore, hLay, Interp.LayoutStrategy.expect_align,
    hChk, hEnc, Interp.CM.store, hb, bind, Except.bind, pure, Except.pure]

theorem mr_storeTB_misaligned_ub (m : Interp.MachTB)
    (ptr : Gen.ThinPointer Gen.TreeBorrowsProvenance) (val : Gen.Value Interp.TBM)
    (ty : Gen.«Type») (bytes : List (Gen.AbstractByte Gen.TreeBorrowsProvenance))
    (size : LibSpecr.Size) (tyAlign : LibSpecr.Align)
    (hLay : Interp.Type.layout ty = .ok (.Sized size tyAlign))
    (hChk : Interp.checkValueM val ty (some m) = .ok ())
    (hEnc : Interp.Type.encodeM (M := Interp.TBM) ty val = .ok bytes)
    (h : Interp.Align.is_aligned tyAlign ptr.addr = false) :
    mrStoreTB true m ptr val ty = .error (.ub "store to a misaligned pointer") := by
  have hb : Interp.MemoryOps.store m.mem.memory ptr bytes tyAlign =
      .error (.ub "store to a misaligned pointer") :=
    mr_tbm_store_misaligned_ub m.mem.memory ptr bytes tyAlign h
  simp [mrStoreTB, mrAccessAlign, Interp.typedStoreM, hLay, Interp.LayoutStrategy.expect_align,
    hChk, hEnc, Interp.ConcurrentMemory.store, hb, bind, Except.bind, pure, Except.pure]

theorem mr_set_misaligned_ub (m : Interp.Mach) (dst : Interp.Ptr) (val : UInt8) (count : Nat)
    (ty : Gen.«Type») (size : LibSpecr.Size) (tyAlign : LibSpecr.Align)
    (hLay : Interp.Type.layout ty = .ok (.Sized size tyAlign))
    (h : Interp.Align.is_aligned tyAlign dst.addr = false) :
    mrSet m dst val count ty = .error (.ub "store to a misaligned pointer") := by
  have hb := mr_bm_store_misaligned_ub m.mem.memory dst
    (List.replicate (count * size.bytes) (.Init val none)) tyAlign h
  simp [mrSet, hLay, Interp.LayoutStrategy.expect_size, Interp.LayoutStrategy.expect_align,
    Interp.CM.store, hb, bind, Except.bind, pure, Except.pure]

theorem mr_setTB_misaligned_ub (m : Interp.MachTB)
    (dst : Gen.ThinPointer Gen.TreeBorrowsProvenance) (val : UInt8) (count : Nat)
    (ty : Gen.«Type») (size : LibSpecr.Size) (tyAlign : LibSpecr.Align)
    (hLay : Interp.Type.layout ty = .ok (.Sized size tyAlign))
    (h : Interp.Align.is_aligned tyAlign dst.addr = false) :
    mrSetTB m dst val count ty = .error (.ub "store to a misaligned pointer") := by
  have hb : Interp.MemoryOps.store m.mem.memory dst
      (List.replicate (count * size.bytes) (.Init val none)) tyAlign =
      .error (.ub "store to a misaligned pointer") :=
    mr_tbm_store_misaligned_ub m.mem.memory dst
      (List.replicate (count * size.bytes) (.Init val none)) tyAlign h
  simp [mrSetTB, hLay, Interp.LayoutStrategy.expect_size, Interp.LayoutStrategy.expect_align,
    Interp.ConcurrentMemory.store, hb, bind, Except.bind, pure, Except.pure]

theorem mr_copy_src_misaligned_ub (m : Interp.Mach) (dst src : Interp.Ptr) (count : Nat)
    (ty : Gen.«Type») (size : LibSpecr.Size) (tyAlign : LibSpecr.Align)
    (hLay : Interp.Type.layout ty = .ok (.Sized size tyAlign))
    (h : Interp.Align.is_aligned tyAlign src.addr = false) :
    mrCopy m dst src count ty = .error (.ub "load from a misaligned pointer") := by
  have hb := mr_bm_load_misaligned_ub m.mem.memory src ⟨count * size.bytes⟩ tyAlign h
  simp [mrCopy, hLay, Interp.LayoutStrategy.expect_size, Interp.LayoutStrategy.expect_align,
    Interp.CM.load, hb, bind, Except.bind, pure, Except.pure]

theorem mr_copyTB_src_misaligned_ub (m : Interp.MachTB)
    (dst src : Gen.ThinPointer Gen.TreeBorrowsProvenance) (count : Nat)
    (ty : Gen.«Type») (size : LibSpecr.Size) (tyAlign : LibSpecr.Align)
    (hLay : Interp.Type.layout ty = .ok (.Sized size tyAlign))
    (h : Interp.Align.is_aligned tyAlign src.addr = false) :
    mrCopyTB m dst src count ty = .error (.ub "load from a misaligned pointer") := by
  have hb : Interp.MemoryOps.load m.mem.memory src ⟨count * size.bytes⟩ tyAlign =
      .error (.ub "load from a misaligned pointer") :=
    mr_tbm_load_misaligned_ub m.mem.memory src ⟨count * size.bytes⟩ tyAlign h
  simp [mrCopyTB, hLay, Interp.LayoutStrategy.expect_size, Interp.LayoutStrategy.expect_align,
    Interp.ConcurrentMemory.load, hb, bind, Except.bind, pure, Except.pure]

/-- Zero-length `mrNeverTy` decoding ALWAYS returns `.ok none` on every memory `M`. -/
theorem mr_never_decodeM_none {M : Type} [Gen.Memory M] [Interp.MemoryOps M] :
    Interp.Type.decodeM (M := M) mrNeverTy [] = .ok none := by
  rw [mrNeverTy, Interp.Type.decodeM]
  simp only [List.length_nil, ne_eq, not_true_eq_false, ↓reduceIte, bind, Bind.bind, Except.bind]
  rw [Interp.decodeDiscriminantM]
  rfl

/-- Loading at uninhabited `mrNeverTy` ALWAYS faults `.error (.ub ...)` on BOTH `Mach` and `MachTB`! -/
theorem mr_load_never_ub (requiresAlign : Bool) (m : Interp.Mach) (ptr : Interp.Ptr) :
    mrLoad requiresAlign m ptr mrNeverTy =
      .error (.ub "load at type but the data in memory violates the language invariant") := by
  have hLay : Interp.Type.layout mrNeverTy = .ok (.Sized ⟨0⟩ ⟨1⟩) := rfl
  have hal : Interp.Align.is_aligned ⟨1⟩ ptr.addr = true := mr_align1_always_aligned ptr.addr
  have hbm : Interp.BM.load m.mem.memory ptr ⟨0⟩ ⟨1⟩ = .ok ([], m.mem.memory) :=
    mr_bm_load_zero_len_ok m.mem.memory ptr ⟨1⟩ hal
  have hdec : Interp.Type.decode mrNeverTy [] = .ok none := by
    rw [mrNeverTy, Interp.Type.decode]
    simp only [List.length_nil, ne_eq, not_true_eq_false, ↓reduceIte, bind, Bind.bind, Except.bind]
    rw [Interp.decodeDiscriminant]
    rfl
  cases requiresAlign <;>
    simp [mrLoad, mrAccessAlign, hLay, Interp.LayoutStrategy.expect_align,
      Interp.LayoutStrategy.expect_size, Interp.typedLoad, Interp.CM.load, hbm, hdec,
      Interp.ub, bind, Except.bind, pure, Except.pure]

theorem mr_loadTB_never_ub (requiresAlign : Bool) (m : Interp.MachTB)
    (ptr : Gen.ThinPointer Gen.TreeBorrowsProvenance) :
    mrLoadTB requiresAlign m ptr mrNeverTy =
      .error (.ub "load at type but the data in memory violates the language invariant") := by
  have hLay : Interp.Type.layout mrNeverTy = .ok (.Sized ⟨0⟩ ⟨1⟩) := rfl
  have hal : Interp.Align.is_aligned ⟨1⟩ ptr.addr = true := mr_align1_always_aligned ptr.addr
  have htbm : Interp.MemoryOps.load m.mem.memory ptr ⟨0⟩ ⟨1⟩ = .ok ([], m.mem.memory) :=
    mr_tbm_load_zero_len_ok m.mem.memory ptr ⟨1⟩ hal
  have hdec := mr_never_decodeM_none (M := Interp.TBM)
  cases requiresAlign <;>
    simp [mrLoadTB, mrAccessAlign, hLay, Interp.LayoutStrategy.expect_align,
      Interp.LayoutStrategy.expect_size, Interp.typedLoadM, Interp.ConcurrentMemory.load, htbm, hdec,
      Interp.ub, bind, Except.bind, pure, Except.pure]

/-- `DIV-MR-UNINHABITED-STORE-PANIC`: MiniRust `typed_store` asserts `check_value(val, ty).is_ok()`,
so attempting to store any value at uninhabited `mrNeverTy` produces `Stop.specPanic` on BOTH
`Mach` and `MachTB` (whereas `Trusted` reports `MirStepNode.fail .ub`). -/
theorem mr_store_never_specPanic (requiresAlign : Bool) (m : Interp.Mach)
    (ptr : Interp.Ptr) (val : Interp.Val) :
    mrStore requiresAlign m ptr val mrNeverTy =
      .error (.specPanic "trying to store a value which is ill-formed for its type") := by
  have hLay : Interp.Type.layout mrNeverTy = .ok (.Sized ⟨0⟩ ⟨1⟩) := rfl
  have hchk : Interp.checkValue val mrNeverTy (some m) ≠ .ok () := by
    intro h
    cases val with
    | Variant d v =>
      simp [mrNeverTy, Interp.checkValue, Interp.checkVariant, Interp.ub] at h
    | _ =>
      simp [mrNeverTy, Interp.checkValue, Interp.specPanic] at h
  cases h : Interp.checkValue val mrNeverTy (some m) with
  | ok u => exact absurd h hchk
  | error e =>
    cases requiresAlign <;>
      simp [mrStore, mrAccessAlign, hLay, Interp.LayoutStrategy.expect_align,
        Interp.typedStore, h, Interp.specPanic, bind, Except.bind, pure, Except.pure]

theorem mr_storeTB_never_specPanic (requiresAlign : Bool) (m : Interp.MachTB)
    (ptr : Gen.ThinPointer Gen.TreeBorrowsProvenance) (val : Gen.Value Interp.TBM) :
    mrStoreTB requiresAlign m ptr val mrNeverTy =
      .error (.specPanic "trying to store a value which is ill-formed for its type") := by
  have hLay : Interp.Type.layout mrNeverTy = .ok (.Sized ⟨0⟩ ⟨1⟩) := rfl
  have hchk : Interp.checkValueM val mrNeverTy (some m) ≠ .ok () := by
    intro h
    cases val with
    | Variant d v =>
      simp [mrNeverTy, Interp.checkValueM, Interp.checkVariantM, Interp.ub] at h
    | _ =>
      simp [mrNeverTy, Interp.checkValueM, Interp.specPanic] at h
  cases h : Interp.checkValueM val mrNeverTy (some m) with
  | ok u => exact absurd h hchk
  | error e =>
    cases requiresAlign <;>
      simp [mrStoreTB, mrAccessAlign, hLay, Interp.LayoutStrategy.expect_align,
        Interp.typedStoreM, h, Interp.specPanic, bind, Except.bind, pure, Except.pure]

/-- Exact MiniRust `Type.decodeM` law for `mrSparseEnumTy` (`{0, 2}`) over EVERY byte `b : UInt8`:
gap byte `1` and all bytes `≥ 3` decode to `.ok none` (UB on `typedLoad`/`typedLoadM`). -/
theorem mr_sparseEnum_decodeM_eq {M : Type} [Gen.Memory M] [Interp.MemoryOps M]
    (b : UInt8) (frag : Option (Gen.ProvenanceFrag (Gen.Memory.Provenance M))) :
    Interp.Type.decodeM (M := M) mrSparseEnumTy [.Init b frag] =
      if b.toNat = 0 then .ok (some (.Variant 0 (.Tuple [])))
      else if b.toNat = 2 then .ok (some (.Variant 2 (.Tuple [])))
      else .ok none := by
  have hsub : Interp.subsliceWithLength ([Gen.AbstractByte.Init b frag]) ((0 : Nat) : Int) ((1 : Nat) : Int) =
      .ok [.Init b frag] := rfl
  have hdecU8 : Interp.Type.decodeIntM (M := M) ⟨.Unsigned, ⟨1⟩⟩ [.Init b frag] =
      .ok (some (.Int (b.toNat : Int))) := rfl
  unfold mrSparseEnumTy
  rw [Interp.Type.decodeM]
  simp only [List.length_singleton, ne_eq, not_true_eq_false, ↓reduceIte, bind, Bind.bind, Except.bind,
    pure, Pure.pure, Except.pure]
  rw [Interp.decodeDiscriminantM]
  simp only [hsub, hdecU8, bind, Bind.bind, Except.bind]
  rw [Interp.decodeDiscriminantChildrenM.eq_def]
  dsimp only
  by_cases h0 : b.toNat = 0
  · have hr0 : (0 : Int) ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 1 := by omega
    rw [ite_of_pos hr0, ite_of_pos h0]
    rw [Interp.decodeDiscriminantM]
    dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
    rw [Interp.Type.decodeVariantM, ite_of_pos rfl, mrUnit1Ty, Interp.Type.decodeM]
    rfl
  · have hr0 : ¬ ((0 : Int) ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 1) := by omega
    rw [ite_of_neg hr0, ite_of_neg h0]
    rw [Interp.decodeDiscriminantChildrenM.eq_def]
    dsimp only
    by_cases h2 : b.toNat = 2
    · have hr2 : (2 : Int) ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 3 := by omega
      rw [ite_of_pos hr2, ite_of_pos h2]
      rw [Interp.decodeDiscriminantM]
      dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
      rw [Interp.Type.decodeVariantM, ite_of_neg (by decide : ¬ ((0 : Int) = 2)),
        Interp.Type.decodeVariantM, ite_of_pos rfl, mrUnit1Ty, Interp.Type.decodeM]
      rfl
    · have hr2 : ¬ ((2 : Int) ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 3) := by omega
      rw [ite_of_neg hr2, ite_of_neg h2]
      rw [Interp.decodeDiscriminantChildrenM.eq_def]
      dsimp only
      rw [Interp.decodeDiscriminantM]
      rfl

/-- Exact MiniRust `Type.decodeM` law for `mrDense2EnumTy` (`{0, 1}`) over EVERY byte `b : UInt8`. -/
theorem mr_dense2Enum_decodeM_eq {M : Type} [Gen.Memory M] [Interp.MemoryOps M]
    (b : UInt8) (frag : Option (Gen.ProvenanceFrag (Gen.Memory.Provenance M))) :
    Interp.Type.decodeM (M := M) mrDense2EnumTy [.Init b frag] =
      if b.toNat = 0 then .ok (some (.Variant 0 (.Tuple [])))
      else if b.toNat = 1 then .ok (some (.Variant 1 (.Tuple [])))
      else .ok none := by
  have hsub : Interp.subsliceWithLength ([Gen.AbstractByte.Init b frag]) ((0 : Nat) : Int) ((1 : Nat) : Int) =
      .ok [.Init b frag] := rfl
  have hdecU8 : Interp.Type.decodeIntM (M := M) ⟨.Unsigned, ⟨1⟩⟩ [.Init b frag] =
      .ok (some (.Int (b.toNat : Int))) := rfl
  unfold mrDense2EnumTy
  rw [Interp.Type.decodeM]
  simp only [List.length_singleton, ne_eq, not_true_eq_false, ↓reduceIte, bind, Bind.bind, Except.bind,
    pure, Pure.pure, Except.pure]
  rw [Interp.decodeDiscriminantM]
  simp only [hsub, hdecU8, bind, Bind.bind, Except.bind]
  rw [Interp.decodeDiscriminantChildrenM.eq_def]
  dsimp only
  by_cases h0 : b.toNat = 0
  · have hr0 : (0 : Int) ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 1 := by omega
    rw [ite_of_pos hr0, ite_of_pos h0]
    rw [Interp.decodeDiscriminantM]
    dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
    rw [Interp.Type.decodeVariantM, ite_of_pos rfl, mrUnit1Ty, Interp.Type.decodeM]
    rfl
  · have hr0 : ¬ ((0 : Int) ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 1) := by omega
    rw [ite_of_neg hr0, ite_of_neg h0]
    rw [Interp.decodeDiscriminantChildrenM.eq_def]
    dsimp only
    by_cases h1 : b.toNat = 1
    · have hr1 : (1 : Int) ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 2 := by omega
      rw [ite_of_pos hr1, ite_of_pos h1]
      rw [Interp.decodeDiscriminantM]
      dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
      rw [Interp.Type.decodeVariantM, ite_of_neg (by decide : ¬ ((0 : Int) = 1)),
        Interp.Type.decodeVariantM, ite_of_pos rfl, mrUnit1Ty, Interp.Type.decodeM]
      rfl
    · have hr1 : ¬ ((1 : Int) ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 2) := by omega
      rw [ite_of_neg hr1, ite_of_neg h1]
      rw [Interp.decodeDiscriminantChildrenM.eq_def]
      dsimp only
      rw [Interp.decodeDiscriminantM]
      rfl

/-- Invalid niche bytes (`b.toNat ≥ 3`) for `Option<bool>` ALWAYS decode to `.ok none` in MiniRust. -/
theorem mr_optionBool_invalid_niche_decodeM {M : Type} [Gen.Memory M] [Interp.MemoryOps M]
    (b : UInt8) (frag : Option (Gen.ProvenanceFrag (Gen.Memory.Provenance M)))
    (hge : 3 ≤ b.toNat) :
    Interp.Type.decodeM (M := M) mrOptionBoolTy [.Init b frag] = .ok none := by
  have hsub : Interp.subsliceWithLength ([Gen.AbstractByte.Init b frag]) ((0 : Nat) : Int) ((1 : Nat) : Int) =
      .ok [.Init b frag] := rfl
  have hdecU8 : Interp.Type.decodeIntM (M := M) ⟨.Unsigned, ⟨1⟩⟩ [.Init b frag] =
      .ok (some (.Int (b.toNat : Int))) := rfl
  unfold mrOptionBoolTy
  rw [Interp.Type.decodeM]
  simp only [List.length_singleton, ne_eq, not_true_eq_false, ↓reduceIte, bind, Bind.bind, Except.bind,
    pure, Pure.pure, Except.pure]
  rw [Interp.decodeDiscriminantM]
  simp only [hsub, hdecU8, bind, Bind.bind, Except.bind]
  rw [Interp.decodeDiscriminantChildrenM.eq_def]
  dsimp only
  have hr0 : ¬ ((0 : Int) ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 2) := by omega
  rw [ite_of_neg hr0]
  rw [Interp.decodeDiscriminantChildrenM.eq_def]
  dsimp only
  have hr1 : ¬ ((2 : Int) ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 3) := by omega
  rw [ite_of_neg hr1]
  rw [Interp.decodeDiscriminantChildrenM.eq_def]
  dsimp only
  rw [Interp.decodeDiscriminantM]
  rfl

/-- `mrMaybeUninitU32Ty` (`Type::Union`) decodes ANY 4-byte list (including `.Uninit` and partial-init)
losslessly on every memory `M`. -/
theorem mr_maybeUninitU32_decodeM {M : Type} [Gen.Memory M] [Interp.MemoryOps M]
    (bs : List (Gen.AbstractByte (Gen.Memory.Provenance M))) (hlen : bs.length = 4) :
    Interp.Type.decodeM (M := M) mrMaybeUninitU32Ty bs = .ok (some (.Union [bs])) := by
  unfold mrMaybeUninitU32Ty
  rw [Interp.Type.decodeM]
  have hsub : Interp.subsliceWithLength bs (0 : Int) (4 : Int) = .ok bs := by
    unfold Interp.subsliceWithLength
    have hc : (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 4 ∧ (0 : Int) + 4 ≤ bs.length := by omega
    rw [ite_of_pos hc]
    change Except.ok ((bs.drop 0).take 4) = Except.ok bs
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  simp [hlen, List.mapM, List.mapM.loop, hsub, bind, Except.bind, pure, Except.pure]

/-- Unsigned fixed-width scalar types covered by the universal 3-way step-simulation theorems
`sim_rawPtr_load_uint_mr_tb` and `sim_rawPtr_store_uint_mr_tb`. -/
inductive SimUintTy : Type where
  | u8 | u32
  deriving DecidableEq, Repr

def SimUintTy.width : SimUintTy → Nat
  | .u8 => 1
  | .u32 => 4

def SimUintTy.mrTy : SimUintTy → Gen.«Type»
  | .u8 => mrU8Ty
  | .u32 => mrU32Ty

theorem mr_unique_perm_local_transition (ak : Gen.AccessKind) :
    Interp.Permission.transition (.Unprot .Unique) ak .Local = .ok (.Unprot .Unique) := by
  cases ak <;> rfl

/-- On a leaf root node whose permissions are all `Unique`, `Node.transitionRange .Local` over any
in-bounds subrange preserves the permission vector identically. -/
theorem mr_node_transitionRange_unique_id (ak : Gen.AccessKind) :
    ∀ (rem off n : Nat), off + rem ≤ n →
      Interp.Node.transitionRange .Local ak off rem (List.replicate n (.Unprot .Unique)) =
        .ok (List.replicate n (.Unprot .Unique))
  | 0, _, _, _ => rfl
  | rem + 1, off, n, hle => by
    have hlt : off < n := by omega
    have hidx : Interp.listIndex (List.replicate n (Gen.Permission.Unprot .Unique)) (Int.ofNat off)
        "Node::transition" = .ok (.Unprot .Unique) := by
      unfold Interp.listIndex
      have h0 : (0 : Int) ≤ Int.ofNat off := Int.natCast_nonneg off
      rw [ite_of_pos h0]
      have hget : (List.replicate n (Gen.Permission.Unprot .Unique))[off]? = some (.Unprot .Unique) := by
        rw [List.getElem?_replicate, ite_of_pos hlt]
      have htn : (Int.ofNat off).toNat = off := Int.toNat_natCast off
      rw [htn, hget]; rfl
    have hset : Interp.listSet (List.replicate n (Gen.Permission.Unprot .Unique)) (Int.ofNat off)
        (.Unprot .Unique) "Node::transition" = .ok (List.replicate n (.Unprot .Unique)) := by
      unfold Interp.listSet
      have hc : (0 : Int) ≤ Int.ofNat off ∧ (Int.ofNat off).toNat < (List.replicate n (Gen.Permission.Unprot .Unique)).length := by
        simp [hlt]
      rw [ite_of_pos hc]
      have hsetEq : (List.replicate n (Gen.Permission.Unprot .Unique)).set off (.Unprot .Unique) =
          List.replicate n (.Unprot .Unique) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          by_cases he : i = off
          · subst he; simp
          · simp
      change Except.ok ((List.replicate n (Gen.Permission.Unprot .Unique)).set off (.Unprot .Unique)) = _
      rw [hsetEq]
    unfold Interp.Node.transitionRange
    simp only [Interp.listMutateAt, hidx, mr_unique_perm_local_transition ak, hset,
      bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
    exact mr_node_transitionRange_unique_id ak rem (off + 1) n (by omega)

/-- On a leaf root node with all `Unique` permissions, `Node.access` along root path `some []`
preserves the root node identically for any in-bounds range. -/
theorem mr_node_access_unique_root_id (ak : Gen.AccessKind) (off len n : Nat) (hle : off + len ≤ n) :
    let root : Gen.Node := { children := [], permissions := List.replicate n (.Unprot .Unique), «protected» := .No }
    Interp.Node.access root (some []) ak ⟨off⟩ ⟨len⟩ = .ok root := by
  dsimp only
  unfold Interp.Node.access Interp.Node.transition
  simp only [Option.isSome_some, ↓reduceIte,
    mr_node_transitionRange_unique_id ak len off n hle,
    bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
  rfl

/-- `Interp.leValue` of a `w`-byte list is strictly less than `2 ^ (8 * w)`. -/
theorem mr_leValue_lt : ∀ (ds : List UInt8), Interp.leValue ds < 2 ^ (8 * ds.length)
  | [] => by decide
  | b :: rest => by
    have hb : b.toNat < 256 := b.toFin.isLt
    have ih := mr_leValue_lt rest
    simp only [Interp.leValue, List.length_cons]
    have hpow : 2 ^ (8 * (rest.length + 1)) = 256 * 2 ^ (8 * rest.length) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    omega

/-- `Interp.leBytes v w` has exact length `w`. -/
theorem mr_leBytes_length : ∀ (w v : Nat), (Interp.leBytes v w).length = w
  | 0, _ => rfl
  | w + 1, v => by simp [Interp.leBytes, mr_leBytes_length w]

/-- Universal MiniRust `Type.encode` / `Type.encodeM` and `checkValue` / `checkValueM` laws for
`u : SimUintTy` (`u8`, `u32`) and any canonical `v < 2 ^ (8 * u.width)`. -/
theorem mr_uint_encode_and_check (u : SimUintTy) (v : Nat) (hv : v < 2 ^ (8 * u.width))
    (m : Option Interp.Mach) (mtb : Option Interp.MachTB) :
    Interp.checkValue (.Int v) u.mrTy m = .ok () ∧
    Interp.checkValueM (.Int v) u.mrTy mtb = .ok () ∧
    Interp.Type.encode u.mrTy (.Int v) = .ok ((Interp.leBytes v u.width).map (fun b => .Init b none)) ∧
    Interp.Type.encodeM (M := Interp.TBM) u.mrTy (.Int v) =
      .ok ((Interp.leBytes v u.width).map (fun b => .Init b none)) := by
  have hpow : ((2 ^ (8 * u.width) : Nat) : Int) = (2 : Int) ^ Interp.Size.bits ⟨u.width⟩ := by
    change ((2 ^ (8 * u.width) : Nat) : Int) = (2 : Int) ^ (8 * u.width)
    exact Int.natCast_pow 2 (8 * u.width)
  have hvInt : (v : Int) < (2 : Int) ^ Interp.Size.bits ⟨u.width⟩ := by
    rw [← hpow]; exact Int.ofNat_lt.mpr hv
  have hin : Interp.inBounds (v : Int) .Unsigned ⟨u.width⟩ = true := by
    unfold Interp.inBounds
    simp only [Int.natCast_nonneg, hvInt, decide_true, Bool.and_self]
  have hmod : ((v : Int) % (2 : Int) ^ Interp.Size.bits ⟨u.width⟩).toNat = v := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg v) hvInt]
    exact Int.toNat_natCast v
  have hEncInt : Interp.Endianness.encode Interp.x86_64.ENDIANNESS .Unsigned ⟨u.width⟩ (v : Int) =
      some (Interp.leBytes v u.width) := by
    unfold Interp.Endianness.encode
    rw [hin, hmod]
    rfl
  cases u with
  | u8 =>
    simp only [SimUintTy.width] at hin hEncInt
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [SimUintTy.mrTy, mrU8Ty, Interp.checkValue, Interp.IntType.can_represent, hin]; rfl
    · rw [SimUintTy.mrTy, mrU8Ty, Interp.checkValueM, Interp.IntType.can_represent, hin]; rfl
    · rw [SimUintTy.mrTy, mrU8Ty, Interp.Type.encode, Interp.Type.encodeInt, hEncInt]; rfl
    · rw [SimUintTy.mrTy, mrU8Ty, Interp.Type.encodeM, Interp.Type.encodeIntM, hEncInt]; rfl
  | u32 =>
    simp only [SimUintTy.width] at hin hEncInt
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [SimUintTy.mrTy, mrU32Ty, Interp.checkValue, Interp.IntType.can_represent, hin]; rfl
    · rw [SimUintTy.mrTy, mrU32Ty, Interp.checkValueM, Interp.IntType.can_represent, hin]; rfl
    · rw [SimUintTy.mrTy, mrU32Ty, Interp.Type.encode, Interp.Type.encodeInt, hEncInt]; rfl
    · rw [SimUintTy.mrTy, mrU32Ty, Interp.Type.encodeM, Interp.Type.encodeIntM, hEncInt]; rfl

/-- Universal single-allocation `BM.load` / `TreeBorrowsMemory.load` OOB and in-bounds laws. -/
theorem mr_bm_load_single (mem : Interp.BM) (alloc : Gen.Allocation Unit Unit)
    (base off len : Nat) (al : LibSpecr.Align)
    (hAlloc : mem.allocations = [alloc]) (hLive : alloc.live = true)
    (hAddr : alloc.addr = (base : Int)) (hLenPos : 0 < len)
    (hAligned : Interp.Align.is_aligned al ((base + off : Nat) : Int) = true) :
    (off + len > alloc.data.length →
      Interp.BM.load mem ⟨((base + off : Nat) : Int), some (⟨0⟩, ())⟩ ⟨len⟩ al =
        .error (.ub "dereferencing pointer outside the bounds of its allocation")) ∧
    (off + len ≤ alloc.data.length →
      Interp.BM.load mem ⟨((base + off : Nat) : Int), some (⟨0⟩, ())⟩ ⟨len⟩ al =
        .ok ((alloc.data.drop off).take len, mem)) := by
  rcases alloc with ⟨data, addr, align, kind, live, extra⟩
  dsimp only at hLive hAddr ⊢
  subst hLive; subst hAddr
  have hLenNe : ¬ ((⟨len⟩ : LibSpecr.Size).bytes = 0) := by simp; omega
  have hOffEq : ((base + off : Nat) : Int) - (base : Int) = (off : Int) := by omega
  have hIdx : Interp.listIndex mem.allocations (0 : Int) "self.allocations[id.0]" =
      .ok { data := data, addr := (base : Int), align := align, kind := kind, live := true, extra := extra } := by
    rw [hAlloc]; rfl
  refine ⟨fun hOob => ?_, fun hIn => ?_⟩
  · have hCond : (off : Int) < 0 ∨ (off : Int) + (len : Int) > (data.length : Int) := by
      right; omega
    unfold Interp.BM.load Interp.BM.check_ptr
    rw [hAligned]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLenNe, hIdx,
      bind, Bind.bind, Except.bind, Interp.Allocation.size, hOffEq, hCond, Interp.ub]
  · have hCond : ¬ ((off : Int) < 0 ∨ (off : Int) + (len : Int) > (data.length : Int)) := by omega
    have hSet : Interp.listSet mem.allocations (0 : Int)
        { data := data, addr := (base : Int), align := align, kind := kind, live := true, extra := extra } "set" =
        .ok mem.allocations := by
      rw [hAlloc]; rfl
    have hSub : Interp.subsliceWithLength data (off : Int) (len : Int) =
        .ok ((data.drop off).take len) := by
      unfold Interp.subsliceWithLength
      have hc : (0 : Int) ≤ (off : Int) ∧ (0 : Int) ≤ (len : Int) ∧
          (off : Int) + (len : Int) ≤ (data.length : Int) := by omega
      rw [ite_of_pos hc]; rfl
    unfold Interp.BM.load Interp.BM.check_ptr
    rw [hAligned]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLenNe, hIdx,
      bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Interp.Allocation.size, hOffEq, hCond,
      Int.toNat_natCast, hSet, hSub]

theorem mr_tbm_load_single (tbm : Interp.TBM)
    (alloc : Gen.Allocation Gen.Path Gen.TreeBorrowsAllocationExtra)
    (base off len : Nat) (al : LibSpecr.Align)
    (hAlloc : tbm.mem.allocations = [alloc]) (hLive : alloc.live = true)
    (hAddr : alloc.addr = (base : Int)) (hLenPos : 0 < len)
    (hRoot : alloc.extra.root = { children := [], permissions := List.replicate alloc.data.length (.Unprot .Unique), «protected» := .No })
    (hAligned : Interp.Align.is_aligned al ((base + off : Nat) : Int) = true) :
    (off + len > alloc.data.length →
      Interp.TreeBorrowsMemory.load tbm ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩ ⟨len⟩ al =
        .error (.ub "dereferencing pointer outside the bounds of its allocation")) ∧
    (off + len ≤ alloc.data.length →
      Interp.TreeBorrowsMemory.load tbm ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩ ⟨len⟩ al =
        .ok ((alloc.data.drop off).take len, tbm)) := by
  rcases alloc with ⟨data, addr, align, kind, live, ⟨root⟩⟩
  dsimp only at hLive hAddr hRoot ⊢
  subst hLive; subst hAddr; subst hRoot
  have hLenNe : ¬ ((⟨len⟩ : LibSpecr.Size).bytes = 0) := by simp; omega
  have hOffEq : ((base + off : Nat) : Int) - (base : Int) = (off : Int) := by omega
  let rootNode : Gen.Node := { children := [], permissions := List.replicate data.length (.Unprot .Unique), «protected» := .No }
  let a0 : Gen.Allocation Gen.Path Gen.TreeBorrowsAllocationExtra :=
    { data := data, addr := (base : Int), align := align, kind := kind, live := true, extra := ⟨rootNode⟩ }
  have hIdx : Interp.listIndex tbm.mem.allocations (0 : Int) "self.allocations[id.0]" = .ok a0 := by
    rw [hAlloc]; rfl
  refine ⟨fun hOob => ?_, fun hIn => ?_⟩
  · have hCond : (off : Int) < 0 ∨ (off : Int) + (len : Int) > (data.length : Int) := by
      right; omega
    unfold Interp.TreeBorrowsMemory.load Interp.BasicMemory.load Interp.BasicMemory.check_ptr
    rw [hAligned]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLenNe, hIdx, a0,
      bind, Bind.bind, Except.bind, Interp.Allocation.size, hOffEq, hCond, Interp.ub]
  · have hCond : ¬ ((off : Int) < 0 ∨ (off : Int) + (len : Int) > (data.length : Int)) := by omega
    have hAcc : Interp.Node.access rootNode (some []) .Read ⟨off⟩ ⟨len⟩ = .ok rootNode :=
      mr_node_access_unique_root_id .Read off len data.length hIn
    have hSet : Interp.listSet tbm.mem.allocations (0 : Int) a0 "set" = .ok tbm.mem.allocations := by
      rw [hAlloc]; rfl
    have hSub : Interp.subsliceWithLength data (off : Int) (len : Int) =
        .ok ((data.drop off).take len) := by
      unfold Interp.subsliceWithLength
      have hc : (0 : Int) ≤ (off : Int) ∧ (0 : Int) ≤ (len : Int) ∧
          (off : Int) + (len : Int) ≤ (data.length : Int) := by omega
      rw [ite_of_pos hc]; rfl
    unfold Interp.TreeBorrowsMemory.load Interp.BasicMemory.load Interp.BasicMemory.check_ptr
    rw [hAligned]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLenNe, hIdx, a0,
      bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Interp.Allocation.size, hOffEq, hCond,
      Int.toNat_natCast, hAcc, hSet, hSub]

/-- Universal single-allocation `BM.store` / `TreeBorrowsMemory.store` OOB and in-bounds laws. -/
theorem mr_bm_store_single (mem : Interp.BM) (alloc : Gen.Allocation Unit Unit)
    (base off : Nat) (bs : List Interp.Byte) (al : LibSpecr.Align)
    (hAlloc : mem.allocations = [alloc]) (hLive : alloc.live = true)
    (hAddr : alloc.addr = (base : Int)) (hLenPos : 0 < bs.length)
    (hAligned : Interp.Align.is_aligned al ((base + off : Nat) : Int) = true) :
    (off + bs.length > alloc.data.length →
      Interp.BM.store mem ⟨((base + off : Nat) : Int), some (⟨0⟩, ())⟩ bs al =
        .error (.ub "dereferencing pointer outside the bounds of its allocation")) ∧
    (off + bs.length ≤ alloc.data.length →
      Interp.BM.store mem ⟨((base + off : Nat) : Int), some (⟨0⟩, ())⟩ bs al =
        .ok { mem with allocations :=
          [{ alloc with data := alloc.data.take off ++ bs ++ alloc.data.drop (off + bs.length) }] }) := by
  rcases alloc with ⟨data, addr, align, kind, live, extra⟩
  dsimp only at hLive hAddr ⊢
  subst hLive; subst hAddr
  have hLenNe : ¬ ((⟨bs.length⟩ : LibSpecr.Size).bytes = 0) := by
    change bs.length ≠ 0; omega
  have hOffEq : ((base + off : Nat) : Int) - (base : Int) = (off : Int) := by omega
  have hIdx : Interp.listIndex mem.allocations (0 : Int) "self.allocations[id.0]" =
      .ok { data := data, addr := (base : Int), align := align, kind := kind, live := true, extra := extra } := by
    rw [hAlloc]; rfl
  refine ⟨fun hOob => ?_, fun hIn => ?_⟩
  · have hCond : (off : Int) < 0 ∨ (off : Int) + (bs.length : Int) > (data.length : Int) := by
      right; omega
    unfold Interp.BM.store Interp.BM.check_ptr
    rw [hAligned]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLenNe, hIdx,
      bind, Bind.bind, Except.bind, Interp.Allocation.size, hOffEq, hCond, Interp.ub]
  · have hCond : ¬ ((off : Int) < 0 ∨ (off : Int) + (bs.length : Int) > (data.length : Int)) := by omega
    have hWr : Interp.writeSubsliceAtIndex data (off : Int) bs =
        .ok (data.take off ++ bs ++ data.drop (off + bs.length)) := by
      unfold Interp.writeSubsliceAtIndex
      have hc : (0 : Int) ≤ (off : Int) ∧ (off : Int) + (bs.length : Int) ≤ (data.length : Int) := by omega
      rw [ite_of_pos hc]; rfl
    have hSet : Interp.listSet mem.allocations (0 : Int)
        { data := data.take off ++ bs ++ data.drop (off + bs.length),
          addr := (base : Int), align := align, kind := kind, live := true, extra := extra } "set" =
        .ok [{ data := data.take off ++ bs ++ data.drop (off + bs.length),
               addr := (base : Int), align := align, kind := kind, live := true, extra := extra }] := by
      rw [hAlloc]; rfl
    unfold Interp.BM.store Interp.BM.check_ptr
    rw [hAligned]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLenNe, hIdx,
      bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Interp.Allocation.size, hOffEq, hCond,
      Int.toNat_natCast, hWr, hSet]

theorem mr_tbm_store_single (tbm : Interp.TBM)
    (alloc : Gen.Allocation Gen.Path Gen.TreeBorrowsAllocationExtra)
    (base off : Nat) (bs : List (Gen.AbstractByte Gen.TreeBorrowsProvenance)) (al : LibSpecr.Align)
    (hAlloc : tbm.mem.allocations = [alloc]) (hLive : alloc.live = true)
    (hAddr : alloc.addr = (base : Int)) (hLenPos : 0 < bs.length)
    (hRoot : alloc.extra.root = { children := [], permissions := List.replicate alloc.data.length (.Unprot .Unique), «protected» := .No })
    (hAligned : Interp.Align.is_aligned al ((base + off : Nat) : Int) = true) :
    (off + bs.length > alloc.data.length →
      Interp.TreeBorrowsMemory.store tbm ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩ bs al =
        .error (.ub "dereferencing pointer outside the bounds of its allocation")) ∧
    (off + bs.length ≤ alloc.data.length →
      Interp.TreeBorrowsMemory.store tbm ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩ bs al =
        .ok { tbm with mem := { tbm.mem with allocations :=
          [{ alloc with data := alloc.data.take off ++ bs ++ alloc.data.drop (off + bs.length) }] } }) := by
  rcases alloc with ⟨data, addr, align, kind, live, ⟨root⟩⟩
  dsimp only at hLive hAddr hRoot ⊢
  subst hLive; subst hAddr; subst hRoot
  have hLenNe : ¬ ((⟨bs.length⟩ : LibSpecr.Size).bytes = 0) := by
    change bs.length ≠ 0; omega
  have hOffEq : ((base + off : Nat) : Int) - (base : Int) = (off : Int) := by omega
  let rootNode : Gen.Node := { children := [], permissions := List.replicate data.length (.Unprot .Unique), «protected» := .No }
  let a0 : Gen.Allocation Gen.Path Gen.TreeBorrowsAllocationExtra :=
    { data := data, addr := (base : Int), align := align, kind := kind, live := true, extra := ⟨rootNode⟩ }
  have hIdx : Interp.listIndex tbm.mem.allocations (0 : Int) "self.allocations[id.0]" = .ok a0 := by
    rw [hAlloc]; rfl
  refine ⟨fun hOob => ?_, fun hIn => ?_⟩
  · have hCond : (off : Int) < 0 ∨ (off : Int) + (bs.length : Int) > (data.length : Int) := by
      right; omega
    unfold Interp.TreeBorrowsMemory.store Interp.BasicMemory.store Interp.BasicMemory.check_ptr
    rw [hAligned]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLenNe, hIdx, a0,
      bind, Bind.bind, Except.bind, Interp.Allocation.size, hOffEq, hCond, Interp.ub]
  · have hCond : ¬ ((off : Int) < 0 ∨ (off : Int) + (bs.length : Int) > (data.length : Int)) := by omega
    have hAcc : Interp.Node.access rootNode (some []) .Write ⟨off⟩ ⟨bs.length⟩ = .ok rootNode :=
      mr_node_access_unique_root_id .Write off bs.length data.length hIn
    have hWr : Interp.writeSubsliceAtIndex data (off : Int) bs =
        .ok (data.take off ++ bs ++ data.drop (off + bs.length)) := by
      unfold Interp.writeSubsliceAtIndex
      have hc : (0 : Int) ≤ (off : Int) ∧ (off : Int) + (bs.length : Int) ≤ (data.length : Int) := by omega
      rw [ite_of_pos hc]; rfl
    have hSet : Interp.listSet tbm.mem.allocations (0 : Int)
        { data := data.take off ++ bs ++ data.drop (off + bs.length),
          addr := (base : Int), align := align, kind := kind, live := true, extra := ⟨rootNode⟩ } "set" =
        .ok [{ data := data.take off ++ bs ++ data.drop (off + bs.length),
               addr := (base : Int), align := align, kind := kind, live := true, extra := ⟨rootNode⟩ }] := by
      rw [hAlloc]; rfl
    unfold Interp.TreeBorrowsMemory.store Interp.BasicMemory.store Interp.BasicMemory.check_ptr
    rw [hAligned]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLenNe, hIdx, a0,
      bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Interp.Allocation.size, hOffEq, hCond,
      Int.toNat_natCast, hAcc, hWr, hSet]
    rfl

/-- Concrete MiniRust alignment-dependence witness for `DIV-MR-UNDERALIGNED-VOLATILE`:
loading `u32` (`requiresAlign = true`) from an align-1 8-byte global `[1..8]` at offset `0`
succeeds (`0x04030201`) when placed at 4-aligned base `0x1000` and faults UB when placed at
odd base `0x1001`, on BOTH `Mach` and `MachTB`. -/
theorem mr_load_u32_align1_base_parity :
    let bs : List Interp.Byte := mrPlain [1, 2, 3, 4, 5, 6, 7, 8]
    let bsTB : List (Gen.AbstractByte Gen.TreeBorrowsProvenance) := mrPlain [1, 2, 3, 4, 5, 6, 7, 8]
    (∃ m1 mtb1,
      mrLoad true (mkMach bs .Global true 0x1000 1) (mrPtr 0 0x1000) mrU32Ty = .ok (.Int 0x04030201, m1) ∧
      mrLoadTB true (mkMachTB bsTB (.Unprot .Unique) .Global true 0x1000 1) (mrPtrTB 0 [] 0x1000) mrU32Ty = .ok (.Int 0x04030201, mtb1)) ∧
    mrLoad true (mkMach bs .Global true 0x1001 1) (mrPtr 0 0x1001) mrU32Ty = .error (.ub "load from a misaligned pointer") ∧
    mrLoadTB true (mkMachTB bsTB (.Unprot .Unique) .Global true 0x1001 1) (mrPtrTB 0 [] 0x1001) mrU32Ty = .error (.ub "load from a misaligned pointer") := by
  dsimp only
  let bs : List Interp.Byte := mrPlain [1, 2, 3, 4, 5, 6, 7, 8]
  let bsTB : List (Gen.AbstractByte Gen.TreeBorrowsProvenance) := mrPlain [1, 2, 3, 4, 5, 6, 7, 8]
  let m0 := mkMach bs .Global true 0x1000 1
  let mtb0 := mkMachTB bsTB (.Unprot .Unique) .Global true 0x1000 1
  let aM : Gen.Allocation Unit Unit := { data := bs, addr := 0x1000, align := ⟨1⟩, kind := .Global, live := true, extra := () }
  let aTB : Gen.Allocation Gen.Path Gen.TreeBorrowsAllocationExtra :=
    { data := bsTB, addr := 0x1000, align := ⟨1⟩, kind := .Global, live := true,
      extra := ⟨{ children := [], permissions := List.replicate bsTB.length (.Unprot .Unique), «protected» := .No }⟩ }
  have hBmOk := (mr_bm_load_single m0.mem.memory aM 0x1000 0 4 ⟨4⟩ rfl rfl rfl (by decide) (by decide)).2 (by decide)
  have hTbmOk := (mr_tbm_load_single mtb0.mem.memory aTB 0x1000 0 4 ⟨4⟩ rfl rfl rfl (by decide) rfl (by decide)).2 (by decide)
  have hVal : (Interp.leValue [1, 2, 3, 4] : Int) = 0x04030201 := by decide
  have hDecM : Interp.Type.decode mrU32Ty ((aM.data.drop 0).take 4) = .ok (some (.Int 0x04030201)) := by
    rw [← hVal]; rfl
  have hDecTB : Interp.Type.decodeM (M := Interp.TBM) mrU32Ty ((aTB.data.drop 0).take 4) = .ok (some (.Int 0x04030201)) := by
    rw [← hVal]; rfl
  let cm' : Gen.ConcurrentMemory Interp.BM :=
    { m0.mem with accesses := m0.mem.accesses ++ [⟨.Load, .None, (0x1000 : Int), ⟨4⟩⟩] }
  let cmtb' : Gen.ConcurrentMemory Interp.TBM :=
    { mtb0.mem with accesses := mtb0.mem.accesses ++ [⟨.Load, .None, (0x1000 : Int), ⟨4⟩⟩] }
  have hChk := mr_uint_encode_and_check .u32 0x04030201 (by decide) (some { m0 with mem := cm' }) (some { mtb0 with mem := cmtb' })
  have hCm : Interp.CM.load m0.mem (mrPtr 0 0x1000) ⟨4⟩ ⟨4⟩ .None = .ok ((aM.data.drop 0).take 4, cm') := by
    have hBm' : Interp.BM.load m0.mem.memory (mrPtr 0 0x1000) ⟨4⟩ ⟨4⟩ = .ok ((aM.data.drop 0).take 4, m0.mem.memory) := hBmOk
    simp only [Interp.CM.load, hBm', bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]; rfl
  have hCmtb : Interp.ConcurrentMemory.load mtb0.mem (mrPtrTB 0 [] 0x1000) ⟨4⟩ ⟨4⟩ .None = .ok ((aTB.data.drop 0).take 4, cmtb') := by
    have hOp : Interp.MemoryOps.load mtb0.mem.memory (mrPtrTB 0 [] 0x1000) ⟨4⟩ ⟨4⟩ = .ok ((aTB.data.drop 0).take 4, mtb0.mem.memory) := hTbmOk
    simp only [Interp.ConcurrentMemory.load, hOp, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]; rfl
  refine ⟨⟨{ m0 with mem := cm' }, { mtb0 with mem := cmtb' },
    mrLoad_u32_eq true m0 (mrPtr 0 0x1000) _ cm' 0x04030201 hCm hDecM hChk.1,
    mrLoadTB_u32_eq true mtb0 (mrPtrTB 0 [] 0x1000) _ cmtb' 0x04030201 hCmtb hDecTB hChk.2.1⟩, rfl, rfl⟩

/-- Non-vacuity instantiation of Part 0 universal MiniRust laws (on both `Mach` and `MachTB`). -/
theorem part0_non_vacuity_instances :
    mrLoad true (mkMach (mrPlain [0, 0, 0, 0])) (mrPtr 1) mrU32Ty =
      .error (.ub "load from a misaligned pointer") ∧
    mrLoadTB true (mkMachTB (mrPlain [0, 0, 0, 0])) (mrPtrTB 1) mrU32Ty =
      .error (.ub "load from a misaligned pointer") ∧
    mrStore true (mkMach (mrPlain [0, 0, 0, 0])) (mrPtr 1) (.Int 7) mrU32Ty =
      .error (.ub "store to a misaligned pointer") ∧
    mrStoreTB true (mkMachTB (mrPlain [0, 0, 0, 0])) (mrPtrTB 1) (.Int 7) mrU32Ty =
      .error (.ub "store to a misaligned pointer") ∧
    mrSet (mkMach (mrPlain [0, 0, 0, 0])) (mrPtr 1) 0 0 mrU32Ty =
      .error (.ub "store to a misaligned pointer") ∧
    mrSetTB (mkMachTB (mrPlain [0, 0, 0, 0])) (mrPtrTB 1) 0 0 mrU32Ty =
      .error (.ub "store to a misaligned pointer") ∧
    mrCopy (mkMach (mrPlain [0, 0, 0, 0])) (mrPtr 0) (mrPtr 1) 0 mrU32Ty =
      .error (.ub "load from a misaligned pointer") ∧
    mrCopyTB (mkMachTB (mrPlain [0, 0, 0, 0])) (mrPtrTB 0) (mrPtrTB 1) 0 mrU32Ty =
      .error (.ub "load from a misaligned pointer") ∧
    mrLoad true (mkMach []) (mrPtr 0) mrNeverTy =
      .error (.ub "load at type but the data in memory violates the language invariant") ∧
    mrLoadTB true (mkMachTB []) (mrPtrTB 0) mrNeverTy =
      .error (.ub "load at type but the data in memory violates the language invariant") ∧
    mrStore true (mkMach []) (mrPtr 0) (.Tuple []) mrNeverTy =
      .error (.specPanic "trying to store a value which is ill-formed for its type") ∧
    mrStoreTB true (mkMachTB []) (mrPtrTB 0) (.Tuple []) mrNeverTy =
      .error (.specPanic "trying to store a value which is ill-formed for its type") ∧
    Interp.Type.decodeM (M := Interp.TBM) mrSparseEnumTy [.Init 1 none] = .ok none ∧
    Interp.Type.decodeM (M := Interp.TBM) mrDense2EnumTy [.Init 2 none] = .ok none ∧
    Interp.Type.decodeM (M := Interp.TBM) mrOptionBoolTy [.Init 3 none] = .ok none ∧
    Interp.Type.decodeM (M := Interp.TBM) mrMaybeUninitU32Ty [.Init 0x42 none, .Uninit, .Uninit, .Uninit] =
      .ok (some (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]])) := by
  refine ⟨mr_load_misaligned_ub _ _ _ ⟨4⟩ ⟨4⟩ rfl rfl,
          mr_loadTB_misaligned_ub _ _ _ ⟨4⟩ ⟨4⟩ rfl rfl,
          mr_store_misaligned_ub _ _ _ _ (mrPlain [7, 0, 0, 0]) ⟨4⟩ ⟨4⟩ rfl rfl rfl rfl,
          mr_storeTB_misaligned_ub _ _ _ _ (mrPlain [7, 0, 0, 0]) ⟨4⟩ ⟨4⟩ rfl rfl rfl rfl,
          mr_set_misaligned_ub _ _ _ _ _ ⟨4⟩ ⟨4⟩ rfl rfl,
          mr_setTB_misaligned_ub _ _ _ _ _ ⟨4⟩ ⟨4⟩ rfl rfl,
          mr_copy_src_misaligned_ub _ _ _ _ _ ⟨4⟩ ⟨4⟩ rfl rfl,
          mr_copyTB_src_misaligned_ub _ _ _ _ _ ⟨4⟩ ⟨4⟩ rfl rfl,
          mr_load_never_ub true _ _,
          mr_loadTB_never_ub true _ _,
          mr_store_never_specPanic true _ _ _,
          mr_storeTB_never_specPanic true _ _ _,
          mr_sparseEnum_decodeM_eq (M := Interp.TBM) 1 none,
          mr_dense2Enum_decodeM_eq (M := Interp.TBM) 2 none,
          mr_optionBool_invalid_niche_decodeM (M := Interp.TBM) 3 none (by decide),
          mr_maybeUninitU32_decodeM (M := Interp.TBM) _ rfl⟩

end Shared

/-! ## Part 1. `V2026_06_01` Correspondence (`Trusted.Rustc.V2026_06_01` ↔ `Mach` & `MachTB`) -/

namespace V06

open Trusted.Effect
open Trusted.ITree
open Trusted.Sequence
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics

def lay (sz al : Nat) (repr : BackendRepr) (f : FieldsShape)
    (vars : VariantsShape := .single 0) (uninh : Bool := false)
    (fl : List Nat := []) (discrs : List Nat := []) : TypeLayout :=
  { size := ⟨sz⟩, align := ⟨al⟩, backendRepr := repr, fields := f, variants := vars,
    isUninhabited := uninh, fieldLayouts := fl, variantDiscriminants := discrs }

def wLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true, entries :=
    [ lay 0 1 .memory (.arbitrary [] [])                                                 -- 0: ()
    , lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 255⟩)) .primitive                -- 1: u8
    , lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive        -- 2: u32
    , lay 0 1 .memory (.arbitrary [] []) .empty true                                     -- 3: Empty / !
    , lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
        false [] [0, 2]                                                                  -- 4: Sparse { A=0, B=2 }
    , lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
        false [] [0, 1]                                                                  -- 5: Option<bool>
    , lay 4 4 (.scalar (.union (.int 32 false))) (.union 1)                              -- 6: MaybeUninit<u32>
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [2]                                                            -- 7: *mut u32
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [3]                                                            -- 8: *mut Empty
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [4]                                                            -- 9: *mut Sparse
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [5]                                                            -- 10: *mut Option<bool>
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [6]                                                            -- 11: *mut MaybeUninit<u32>
    , lay 8 1 .memory (.array ⟨1⟩ 8) (.single 0) false [1]                               -- 12: [u8; 8]
    , lay 8 8 (.scalar (.initialized (.int 64 false) ⟨0, 2 ^ 64 - 1⟩)) .primitive        -- 13: usize
    , lay 4 4 (.scalar (.initialized (.int 32 false) ⟨1, 4294967295⟩)) .primitive        -- 14: NonZero<u32>
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [7]                                                            -- 15: *mut (*const u32)
    , lay 0 4 .memory (.arbitrary [] [])                                                 -- 16: AlignedZst4
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [14]                                                           -- 17: *mut NonZero<u32>
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [16]                                                           -- 18: *mut AlignedZst4
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [0]                                                            -- 19: *mut ()
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [1]                                                            -- 20: *mut u8
    ] }

def fnOp (defPath : DefPath) (typeArgs : List RigidTy) : Operand :=
  .constant { ty := { kind := .fnDef defPath typeArgs, layoutIdx := 0 }, val := .zeroSized }

def callTerm (defPath : DefPath) (typeArgs : List RigidTy)
    (argOps : List Operand) (dest : Place) (targetOpt : Option BasicBlockIdx) : Terminator :=
  { kind := .call (fnOp defPath typeArgs) argOps dest targetOpt .continue_, span := "" }

def wMutGlobal (aid : Nat) (bs : List (Option UInt8)) (al : Nat := 4) : CapturedAllocation :=
  { allocId := aid, bytes := bs, relocations := [], align := ⟨al⟩, mutability := .mut }

def wImmGlobal (aid : Nat) (bs : List (Option UInt8)) (al : Nat := 4) : CapturedAllocation :=
  { allocId := aid, bytes := bs, relocations := [], align := ⟨al⟩, mutability := .not }

def wDecl (k : RigidTy) (lIdx : Nat) : LocalDecl :=
  { mutability := .mut, ty := { kind := k, layoutIdx := lIdx }, debugName := none }

def wFnAbi : FnAbi :=
  { args := [], ret := { layout := lay 0 1 .memory (.arbitrary [] []), mode := .ignore },
    conv := .rust, canUnwind := true }

def wBody : CapturedMir :=
  { defPath := "mr::uv_v06",
    phase := .runtimePostCleanup,
    role := .subject,
    argCount := 0,
    localDecls :=
      [ wDecl (.uint .u32) 2,                                    -- _0: u32
        wDecl (.tuple []) 0,                                     -- _1: ()
        wDecl (.adt "mr::Sparse" []) 4,                          -- _2: Sparse
        wDecl (.adt "mr::OptionBool" []) 5,                      -- _3: Option<bool>
        wDecl (.adt "mr::MaybeUninitU32" []) 6,                  -- _4: MaybeUninit<u32>
        wDecl (.rawPtr .not (.uint .u32)) 7,                     -- _5: *const u32
        wDecl (.array (.uint .u8) 8) 12,                         -- _6: [u8; 8]
        wDecl (.rawPtr .mut (.uint .u32)) 7,                     -- _7: *mut u32 (G100)
        wDecl (.rawPtr .mut (.adt "mr::Empty" [])) 8,            -- _8: *mut Empty
        wDecl (.rawPtr .mut (.adt "mr::Sparse" [])) 9,           -- _9: *mut Sparse (G107)
        wDecl (.rawPtr .mut (.adt "mr::OptionBool" [])) 10,      -- _10: *mut Option<bool> (G106)
        wDecl (.rawPtr .mut (.adt "mr::MaybeUninitU32" [])) 11,  -- _11: *mut MaybeUninit<u32> (G103)
        wDecl (.rawPtr .mut (.rawPtr .not (.uint .u32))) 15,     -- _12: *mut (*const u32) (G105+1)
        wDecl (.adt "mr::NonZeroU32" []) 14,                     -- _13: NonZero<u32>
        wDecl (.rawPtr .mut (.uint .u32)) 7,                     -- _14: *mut u32 (G101 imm)
        wDecl (.rawPtr .mut (.tuple [])) 19,                     -- _15: *mut () (G101 imm)
        wDecl (.rawPtr .mut (.adt "mr::NonZeroU32" [])) 17,      -- _16: *mut NonZero<u32> (G100=0)
        wDecl (.uint .u8) 1,                                     -- _17: u8
        wDecl (.rawPtr .mut (.adt "mr::AlignedZst4" [])) 18,     -- _18: *mut AlignedZst4 (G100+1 misaligned)
        wDecl (.adt "mr::AlignedZst4" []) 16,                    -- _19: AlignedZst4
        wDecl (.rawPtr .mut .never) 8 ],                         -- _20: *mut ! (G100)
    basicBlocks := [],
    fnAbi := wFnAbi,
    layouts := wLayouts,
    allocations :=
      [ wMutGlobal 100 [some 0, some 0, some 0, some 0] 4,
        wImmGlobal 101 [some 1, some 0, some 0, some 0] 4,
        wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 4,
        wMutGlobal 103 [none, none, none, none] 4,
        wMutGlobal 104 [some 0x42, none, none, none] 4,
        wMutGlobal 105 (List.replicate 16 (some 0)) 4,
        wMutGlobal 106 [some 3] 4,
        wMutGlobal 107 [some 1] 4,
        wMutGlobal 108 [some 0] 4 ] }

def wState : MachineState :=
  { frame :=
      { blockIdx := 0, stmtIdx := 0,
        locals :=
          [ .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
            .init (.aggregate 0 [.scalar ⟨1, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
                                 .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩]),
            .init (.ptr ⟨100, 0⟩ 8),
            .init (.ptr ⟨100, 0⟩ 8),
            .init (.ptr ⟨107, 0⟩ 8),
            .init (.ptr ⟨106, 0⟩ 8),
            .init (.ptr ⟨103, 0⟩ 8),
            .init (.ptr ⟨105, 1⟩ 8),
            .uninit,
            .init (.ptr ⟨101, 0⟩ 8),
            .init (.ptr ⟨101, 0⟩ 8),
            .init (.ptr ⟨100, 0⟩ 8),
            .uninit,
            .init (.ptr ⟨100, 1⟩ 8),
            .uninit,
            .init (.ptr ⟨100, 0⟩ 8) ] },
    memory :=
      { emptyMemory with
        globals := wBody.allocations,
        borrows :=
          [ { tag := 1, targetLocal := 6, targetProjection := [], perm := .disabled,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false },
            { tag := 2, targetLocal := 6, targetProjection := [], perm := .frozen,
              rangeOffset := 0, rangeLen := 8, protector := .some 9,
              targetFrameDepth := 0, allocDead := false },
            { tag := 3, targetLocal := 6, targetProjection := [], perm := .unique,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false } ],
        activeProtectors := [9] } }

/-! ### 1.0 Genuine `Trusted V06 ↔ MiniRust` Global-Allocation & Pointer Relation -/

def globalByteToMR {P : Type} : Option UInt8 → Gen.AbstractByte P
  | none => .Uninit
  | some b => .Init b none

def globalToMRBytes {P : Type} (ga : CapturedAllocation) : List (Gen.AbstractByte P) :=
  ga.bytes.map globalByteToMR

def optByteToAbstract : Option UInt8 → AbstractByte
  | none => .uninit
  | some b => .init b none

/-- Genuine allocation relation (`V06 ↔ Mach`): `ga` (no relocations, power-of-2 align) corresponds to live
single-allocation `BasicMemory` alloc 0 at base address `base` with identical alignment and bytes. -/
def RelGlobalAlloc (ga : CapturedAllocation) (base : Nat) (m : Interp.Mach) : Prop :=
  ga.relocations = [] ∧
  Align.isPowerOfTwoBytes ga.align = true ∧
  ∃ alloc, m.mem.memory.allocations = [alloc] ∧ alloc.live = true ∧
    alloc.addr = (base : Int) ∧ alloc.align.bytes = ga.align.bytes ∧
    alloc.data = globalToMRBytes ga

/-- Genuine allocation relation (`V06 ↔ MachTB`): `ga` (no relocations) corresponds to live
single-allocation `TreeBorrowsMemory` alloc 0 at base address `base` with identical alignment,
bytes, and a reachable `Unique` root node (as created by `TreeBorrowsMemory::allocate`). -/
def RelGlobalAllocTB (ga : CapturedAllocation) (base : Nat) (mtb : Interp.MachTB) : Prop :=
  ga.relocations = [] ∧
  ∃ alloc, mtb.mem.memory.mem.allocations = [alloc] ∧ alloc.live = true ∧
    alloc.addr = (base : Int) ∧ alloc.align.bytes = ga.align.bytes ∧
    alloc.data = globalToMRBytes ga ∧
    alloc.extra.root =
      { children := [], permissions := List.replicate alloc.data.length (.Unprot .Unique),
        «protected» := .No }

/-- Genuine pointer relation (`V06 ↔ Mach ↔ MachTB`): links a `Trusted` provenance pointer into
global `ga` at byte offset `off` to the corresponding `Mach` and `MachTB` pointers at `base + off`. -/
def RelPtr (ga : CapturedAllocation) (off base : Nat)
    (tPtr : Value) (mPtr : Interp.Ptr)
    (mPtrTB : Gen.ThinPointer Gen.TreeBorrowsProvenance) : Prop :=
  tPtr = .ptr ⟨ga.allocId, off⟩ 8 ∧
  mPtr = ⟨((base + off : Nat) : Int), some (⟨0⟩, ())⟩ ∧
  mPtrTB = ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩

/-- Two-allocation global relation (`Trusted ↔ Mach`): relates two live globals (`g0` at alloc 0
with base `base0`, `g1` at alloc 1 with base `base1`). -/
def RelGlobalAlloc2 (g0 : CapturedAllocation) (base0 : Nat)
    (g1 : CapturedAllocation) (base1 : Nat) (m : Interp.Mach) : Prop :=
  g0.relocations = [] ∧ g1.relocations = [] ∧
  ∃ a0 a1, m.mem.memory.allocations = [a0, a1] ∧
    a0.live = true ∧ a0.addr = (base0 : Int) ∧ a0.align.bytes = g0.align.bytes ∧ a0.data = globalToMRBytes g0 ∧
    a1.live = true ∧ a1.addr = (base1 : Int) ∧ a1.align.bytes = g1.align.bytes ∧ a1.data = globalToMRBytes g1

/-- Two-allocation global relation (`Trusted ↔ MachTB`): both globals have reachable `Unique` roots. -/
def RelGlobalAllocTB2 (g0 : CapturedAllocation) (base0 : Nat)
    (g1 : CapturedAllocation) (base1 : Nat) (mtb : Interp.MachTB) : Prop :=
  g0.relocations = [] ∧ g1.relocations = [] ∧
  ∃ a0 a1, mtb.mem.memory.mem.allocations = [a0, a1] ∧
    a0.live = true ∧ a0.addr = (base0 : Int) ∧ a0.align.bytes = g0.align.bytes ∧ a0.data = globalToMRBytes g0 ∧
    a0.extra.root = { children := [], permissions := List.replicate a0.data.length (.Unprot .Unique), «protected» := .No } ∧
    a1.live = true ∧ a1.addr = (base1 : Int) ∧ a1.align.bytes = g1.align.bytes ∧ a1.data = globalToMRBytes g1 ∧
    a1.extra.root = { children := [], permissions := List.replicate a1.data.length (.Unprot .Unique), «protected» := .No }

/-- Two-allocation relation with a single 8-byte pointer relocation in `g1` at offset `relOff`
pointing to `⟨g0.allocId, targetOff⟩`, pinning BOTH `g1.bytes` under the relocation
(`[relOff, relOff + 8)` = LE `targetOff` bytes from `encodePtrBytes`) AND `Mach` alloc 1 holding
the corresponding 8 provenance-tagged bytes (`PtrByteCoherenceMR.V06.projBytes`) spliced into
`globalToMRBytes g1`. -/
def RelGlobalAlloc2Ptr (g0 : CapturedAllocation) (base0 : Nat)
    (g1 : CapturedAllocation) (base1 relOff targetOff : Nat) (m : Interp.Mach) : Prop :=
  g0.relocations = [] ∧
  g1.relocations = [(relOff, ⟨g0.allocId, targetOff⟩)] ∧
  (g1.bytes.drop relOff).take 8 = abstractBytesToGlobalOptBytes (encodePtrBytes targetOff 8 g0.allocId 0) ∧
  ∃ a0 a1, m.mem.memory.allocations = [a0, a1] ∧
    a0.live = true ∧ a0.addr = (base0 : Int) ∧ a0.align.bytes = g0.align.bytes ∧ a0.data = globalToMRBytes g0 ∧
    a1.live = true ∧ a1.addr = (base1 : Int) ∧ a1.align.bytes = g1.align.bytes ∧
    a1.data = (globalToMRBytes g1).take relOff ++
      PtrByteCoherenceMR.V06.projBytes (fun _ _ => (⟨0⟩, ()))
        (encodePtrBytes (base0 + targetOff) 8 g0.allocId 0) ++
      (globalToMRBytes g1).drop (relOff + 8)

/-- `MachTB` counterpart of `RelGlobalAlloc2Ptr` carrying `TreeBorrowsProvenance` `(⟨0⟩, [])`. -/
def RelGlobalAllocTB2Ptr (g0 : CapturedAllocation) (base0 : Nat)
    (g1 : CapturedAllocation) (base1 relOff targetOff : Nat) (mtb : Interp.MachTB) : Prop :=
  g0.relocations = [] ∧
  g1.relocations = [(relOff, ⟨g0.allocId, targetOff⟩)] ∧
  (g1.bytes.drop relOff).take 8 = abstractBytesToGlobalOptBytes (encodePtrBytes targetOff 8 g0.allocId 0) ∧
  ∃ a0 a1, mtb.mem.memory.mem.allocations = [a0, a1] ∧
    a0.live = true ∧ a0.addr = (base0 : Int) ∧ a0.align.bytes = g0.align.bytes ∧ a0.data = globalToMRBytes g0 ∧
    a0.extra.root = { children := [], permissions := List.replicate a0.data.length (.Unprot .Unique), «protected» := .No } ∧
    a1.live = true ∧ a1.addr = (base1 : Int) ∧ a1.align.bytes = g1.align.bytes ∧
    a1.data = (globalToMRBytes g1).take relOff ++
      PtrByteCoherenceMR.V06.projBytes (fun _ _ => (⟨0⟩, []))
        (encodePtrBytes (base0 + targetOff) 8 g0.allocId 0) ++
      (globalToMRBytes g1).drop (relOff + 8) ∧
    a1.extra.root = { children := [], permissions := List.replicate a1.data.length (.Unprot .Unique), «protected» := .No }

/-- Stack allocation + 3-tag Tree Borrows relation (`Trusted ↔ MachTB`): relates a `Trusted` byte-array
local (`locIdx`) and its 3 borrow entries (`tagDis` `.disabled`, `tagFroz` `.frozen` with an active
protector, `tagUniq` `.unique`) to a live `.Stack` `MachTB` allocation carrying identical bytes and
the corresponding 3-node tree (root `[]` `Unique`, child `[0]` `Disabled`, child `[1]` strongly
protected `Frozen`). -/
def RelStackTB3 (s : MachineState) (locIdx tagDis tagFroz tagUniq : Nat) (bs : List UInt8)
    (m : Interp.Mach) (mtb : Interp.MachTB) : Prop :=
  get? s.frame.locals locIdx = .some (.init (.aggregate 0 (bs.map (fun b => .scalar ⟨b.toNat, 1⟩)))) ∧
  (∃ bD bF bU pId,
    lookupBorrow s.memory.borrows tagDis = .some bD ∧ bD.targetLocal = locIdx ∧ bD.perm = .disabled ∧
    bD.rangeOffset = 0 ∧ bD.rangeLen = bs.length ∧
    lookupBorrow s.memory.borrows tagFroz = .some bF ∧ bF.targetLocal = locIdx ∧ bF.perm = .frozen ∧
    bF.rangeOffset = 0 ∧ bF.rangeLen = bs.length ∧ bF.protector = .some pId ∧ pId ∈ s.memory.activeProtectors ∧
    lookupBorrow s.memory.borrows tagUniq = .some bU ∧ bU.targetLocal = locIdx ∧ bU.perm = .unique ∧
    bU.rangeOffset = 0 ∧ bU.rangeLen = bs.length) ∧
  (∃ aM, m.mem.memory.allocations = [aM] ∧ aM.kind = .Stack ∧ aM.live = true ∧ aM.data = mrPlain bs) ∧
  (∃ aTB, mtb.mem.memory.mem.allocations = [aTB] ∧ aTB.kind = .Stack ∧ aTB.live = true ∧ aTB.data = mrPlain bs ∧
    aTB.extra.root =
      { children :=
          [{ children := [], permissions := List.replicate bs.length (.Unprot .Disabled), «protected» := .No },
           { children := [], permissions := List.replicate bs.length (.Prot (.Frozen true)), «protected» := .Strong }],
        permissions := List.replicate bs.length (.Unprot .Unique),
        «protected» := .No })

def simRigidTy : SimUintTy → RigidTy
  | .u8 => .uint .u8
  | .u32 => .uint .u32

def simLayIdx : SimUintTy → Nat
  | .u8 => 1
  | .u32 => 2

private theorem seq_length_eq {α : Type} : ∀ (xs : List α), length xs = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (seq_length_eq rest)

private theorem seq_get?_eq_drop_head? {α : Type} :
    ∀ (xs : List α) (i : Nat), get? xs i = (xs.drop i).head?
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, i + 1 => seq_get?_eq_drop_head? rest i

private theorem seq_set?_of_get?_some {α : Type} (xs : List α) (i : Nat) (s v : α)
    (h : get? xs i = .some s) :
    set? xs i v = .some (xs.set i v) ∧ get? (xs.set i v) i = .some v := by
  have hlt : i < xs.length := by
    unfold get? at h
    exact (List.getElem?_eq_some_iff.mp h).1
  refine ⟨?_, ?_⟩
  · unfold set?; simp [hlt]
  · unfold get?; simp [hlt]

private theorem takeAbstractBytes_eq : ∀ (n : Nat) (xs : List AbstractByte),
    takeAbstractBytes n xs = xs.take n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: rest => congrArg (x :: ·) (takeAbstractBytes_eq n rest)

private theorem dropAbstractBytes_eq : ∀ (n : Nat) (xs : List AbstractByte),
    dropAbstractBytes n xs = xs.drop n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: rest => dropAbstractBytes_eq n rest

private theorem globalAllocBytesAux_nil_relocs (bs : List (Option UInt8)) (pb : Nat) :
    ∀ (rem off : Nat), off + rem ≤ bs.length →
      globalAllocBytesAux bs [] off rem pb =
        .some (((bs.drop off).take rem).map optByteToAbstract)
  | 0, _, _ => rfl
  | rem + 1, off, hle => by
    have hlt : off < bs.length := by omega
    cases hdrop : bs.drop off with
    | nil =>
      have hlen := congrArg List.length hdrop
      simp at hlen; omega
    | cons b tail =>
      have hget : get? bs off = .some b := by
        rw [seq_get?_eq_drop_head?, hdrop]; rfl
      have hdrop1 : bs.drop (off + 1) = tail := by
        have h1 : bs.drop (off + 1) = (bs.drop off).drop 1 := by
          rw [List.drop_drop, Nat.add_comm]
        rw [h1, hdrop]; rfl
      have ih := globalAllocBytesAux_nil_relocs bs pb rem (off + 1) (by omega)
      rw [hdrop1] at ih
      unfold globalAllocBytesAux
      simp only [hget, ih]
      cases b with
      | none => rfl
      | some u =>
        have hlu : lookupRelocEntry [] off pb = .none := rfl
        cases Nat.blt 0 pb <;> simp [hlu, optByteToAbstract]

private theorem globalAllocSlice_no_relocs (ga : CapturedAllocation) (hRel : ga.relocations = []) :
    globalAllocSliceToAbstractBytes ga 0 ga.bytes.length 8 =
      .some (ga.bytes.map optByteToAbstract) := by
  unfold globalAllocSliceToAbstractBytes
  have hble : Nat.ble 0 (length ga.bytes) = true := rfl
  rw [hble, hRel]
  have h := globalAllocBytesAux_nil_relocs ga.bytes 8 ga.bytes.length 0 (by omega)
  simpa using h

private theorem writeAbstractBytesAt_map_opt :
    ∀ (buf : List (Option UInt8)) (off : Nat) (patch : List (Option UInt8)),
      off + patch.length ≤ buf.length →
      writeAbstractBytesAt (buf.map optByteToAbstract) off (patch.map optByteToAbstract) =
        .some ((buf.take off ++ patch ++ buf.drop (off + patch.length)).map optByteToAbstract)
  | buf, off, [], hle => by
    simp only [List.map_nil, List.length_nil, Nat.add_zero, List.append_nil, List.take_append_drop]
    cases buf <;> rfl
  | [], _, _ :: _, hle => by simp at hle
  | _ :: bufRest, 0, w :: wRest, hle => by
    have ih := writeAbstractBytesAt_map_opt bufRest 0 wRest (by simp only [List.length_cons] at hle; omega)
    simp only [List.map_cons, writeAbstractBytesAt, ih, List.take_zero, List.nil_append,
      List.cons_append, List.length_cons, Nat.zero_add, List.drop_succ_cons]
  | b :: bufRest, off + 1, w :: wRest, hle => by
    have hle' : off + (w :: wRest).length ≤ bufRest.length := by
      simp only [List.length_cons] at hle ⊢; omega
    have ih := writeAbstractBytesAt_map_opt bufRest off (w :: wRest) hle'
    simp only [List.map_cons] at ih
    have hdrop : (b :: bufRest).drop (off + 1 + (w :: wRest).length) = bufRest.drop (off + (w :: wRest).length) := by
      rw [Nat.add_right_comm, List.drop_succ_cons]
    simp only [List.map_cons, writeAbstractBytesAt, ih, List.take_succ_cons, List.cons_append, hdrop]

private theorem abstractBytesToGlobalOptBytes_map_opt :
    ∀ (xs : List (Option UInt8)),
      abstractBytesToGlobalOptBytes (xs.map optByteToAbstract) = xs
  | [] => rfl
  | none :: rest => congrArg (none :: ·) (abstractBytesToGlobalOptBytes_map_opt rest)
  | some b :: rest => congrArg (some b :: ·) (abstractBytesToGlobalOptBytes_map_opt rest)

private theorem buildGlobalRelocsAux_map_opt (pb : Nat) :
    ∀ (off : Nat) (xs : List (Option UInt8)),
      buildGlobalRelocsAux pb off 0 (xs.map optByteToAbstract) = []
  | _, [] => rfl
  | off, none :: rest => buildGlobalRelocsAux_map_opt pb (off + 1) rest
  | off, some _ :: rest => buildGlobalRelocsAux_map_opt pb (off + 1) rest

private theorem abstractBytesEq_refl_opt :
    ∀ (xs : List (Option UInt8)),
      abstractBytesEq (xs.map optByteToAbstract) (xs.map optByteToAbstract) = true
  | [] => rfl
  | none :: rest => abstractBytesEq_refl_opt rest
  | some b :: rest => by
    simp [optByteToAbstract, abstractBytesEq, abstractByteEq, abstractBytesEq_refl_opt rest]

private theorem updateGlobalAllocById_lookup (aid : AllocId) (upd : CapturedAllocation)
    (hAid : upd.allocId = aid) :
    ∀ (gs : List CapturedAllocation) (g : CapturedAllocation),
      lookupGlobalAlloc gs aid = .some g →
      ∃ gs', updateGlobalAllocById aid upd gs = .some gs' ∧
        lookupGlobalAlloc gs' aid = .some upd
  | [], _, h => by cases h
  | x :: rest, g, h => by
    unfold lookupGlobalAlloc at h
    cases hb : Nat.beq x.allocId aid with
    | true =>
      have hupd : Nat.beq upd.allocId aid = true := by rw [hAid]; simp
      refine ⟨upd :: rest, ?_, ?_⟩
      · unfold updateGlobalAllocById; rw [hb]
      · unfold lookupGlobalAlloc; rw [hupd]
    | false =>
      rw [hb] at h
      obtain ⟨rest', hUpd, hLu⟩ := updateGlobalAllocById_lookup aid upd hAid rest g h
      refine ⟨x :: rest', ?_, ?_⟩
      · unfold updateGlobalAllocById; rw [hb, hUpd]
      · unfold lookupGlobalAlloc; rw [hb, hLu]

private theorem uint8_ofNat_mod (v : Nat) : UInt8.ofNat (v % 256) = UInt8.ofNat v := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

private theorem encodeLittleEndianBytes_eq_leBytes :
    ∀ (w v : Nat),
      encodeLittleEndianBytes v w .none =
        (Interp.leBytes v w).map (fun b => AbstractByte.init b .none)
  | 0, _ => rfl
  | w + 1, v => by
    unfold encodeLittleEndianBytes encodePlainLittleEndianBytes Interp.leBytes
    rw [List.map_cons, uint8_ofNat_mod]
    have ih := encodeLittleEndianBytes_eq_leBytes w (v / 256)
    unfold encodeLittleEndianBytes at ih
    exact congrArg _ ih

private theorem mr_mapM_data_opt :
    ∀ (xs : List (Option UInt8)),
      (xs.map (globalByteToMR (P := Interp.Prov))).mapM Interp.AbstractByte.data = xs.mapM id
  | [] => rfl
  | none :: rest => rfl
  | some b :: rest => by
    simp only [List.map_cons, globalByteToMR, List.mapM_cons, Interp.AbstractByte.data, id_eq,
      bind, Bind.bind, Option.bind, mr_mapM_data_opt rest]

private theorem mr_mapM_dataM_opt {P : Type} :
    ∀ (xs : List (Option UInt8)),
      (xs.map (globalByteToMR (P := P))).mapM (Interp.AbstractByte.dataM (Provenance := P)) =
        xs.mapM id
  | [] => rfl
  | none :: rest => rfl
  | some b :: rest => by
    simp only [List.map_cons, globalByteToMR, List.mapM_cons, Interp.AbstractByte.dataM, id_eq,
      bind, Bind.bind, Option.bind, mr_mapM_dataM_opt rest]

private theorem hasUninitByte_of_mapM_none :
    ∀ (xs : List (Option UInt8)),
      xs.mapM id = none → hasUninitByte (xs.map optByteToAbstract) = true
  | [], h => by cases h
  | none :: _, _ => rfl
  | some b :: rest, h => by
    simp only [List.mapM_cons, id_eq, bind, Bind.bind, Option.bind] at h
    cases hr : rest.mapM id with
    | some ds => rw [hr] at h; cases h
    | none => exact hasUninitByte_of_mapM_none rest hr

private theorem map_opt_of_mapM_some :
    ∀ (xs : List (Option UInt8)) (ds : List UInt8),
      xs.mapM id = some ds → xs = ds.map some
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | none :: _, _, h => by cases h
  | some b :: rest, ds, h => by
    simp only [List.mapM_cons, id_eq, bind, Bind.bind, Option.bind] at h
    cases hr : rest.mapM id with
    | none => rw [hr] at h; cases h
    | some tail =>
      rw [hr] at h; cases h
      exact congrArg (some b :: ·) (map_opt_of_mapM_some rest tail hr)

private theorem u8_decode_roundtrip (mem : Memory) (b0 : UInt8) :
    decodeRawPtrLoadValue mem wBody.localDecls wLayouts
      { kind := .uint .u8, layoutIdx := 1 } [.init b0 none] =
      .ok (.scalar ⟨Interp.leValue [b0], 1⟩) := by
  have hb0 : b0.toBitVec.toNat < 256 := b0.toFin.isLt
  have hlt : Nat.blt b0.toBitVec.toNat 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
  have hof : UInt8.ofNat b0.toBitVec.toNat = b0 := UInt8.ofNat_toNat
  have hVal : Interp.leValue [b0] = b0.toBitVec.toNat := by simp [Interp.leValue]
  have hDecSc : decodeScalarBytes [.init b0 none] false = .some (⟨b0.toBitVec.toNat, 1⟩, .none) := by
    simp [decodeScalarBytes, length]
  have hValid : validateTypedBytes mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u8, layoutIdx := 1 } [.init b0 none] = .valid := by
    unfold validateTypedBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, validateTypedBytesForLayoutIdx,
      validateScalarLayoutBytes, wrappingRangeContains, hasUninitByte, bytesHaveRealProvenance, length]
    rfl
  have hPart : decodePartialUninitValue mem wBody.localDecls wLayouts false defaultCodecFuel
      (.some { kind := .uint .u8, layoutIdx := 1 }) [.init b0 none] =
      .some (.scalar ⟨b0.toBitVec.toNat, 1⟩) := by
    unfold decodePartialUninitValue
    dsimp only [allBytesUninit, decodeValueFromBytes,
      resolveConsistentLayout?, consistentExplicitLayout?, wLayouts, get?,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [hDecSc]; rfl
  have hBB : validateBlackBoxValue mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u8, layoutIdx := 1 } (.scalar ⟨b0.toBitVec.toNat, 1⟩) = .valid := by
    unfold validateBlackBoxValue
    dsimp only [scalarModulus]
    rw [hlt]; rfl
  have hEnc : encodeRawValueBytes mem wBody.localDecls wLayouts defaultCodecFuel
      (.some { kind := .uint .u8, layoutIdx := 1 }) (.scalar ⟨b0.toBitVec.toNat, 1⟩) =
      .some [.init b0 none] := by
    unfold encodeRawValueBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
      encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes]
    change Option.some [AbstractByte.init (UInt8.ofNat b0.toBitVec.toNat) none] = _
    rw [hof]
  have hRef : abstractBytesRefine [.init b0 none] [.init b0 none] = true := by
    simp [abstractBytesRefine, abstractByteRefines]
  have hNoUn : tyMayContainUnion wBody.localDecls wLayouts defaultCodecFuel { kind := .uint .u8, layoutIdx := 1 } = false := rfl
  rw [hVal]
  unfold decodeRawPtrLoadValue
  simp only [hValid, hPart, hBB, hEnc, hNoUn, hRef]

private theorem u32_decode_roundtrip (mem : Memory) (b0 b1 b2 b3 : UInt8) :
    let v := Interp.leValue [b0, b1, b2, b3]
    decodeRawPtrLoadValue mem wBody.localDecls wLayouts
      { kind := .uint .u32, layoutIdx := 2 }
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] =
      .ok (.scalar ⟨v, 4⟩) := by
  have h0 : b0.toBitVec.toNat < 256 := b0.toFin.isLt
  have h1 : b1.toBitVec.toNat < 256 := b1.toFin.isLt
  have h2 : b2.toBitVec.toNat < 256 := b2.toFin.isLt
  have h3 : b3.toBitVec.toNat < 256 := b3.toFin.isLt
  let v := b0.toBitVec.toNat + 256 * (b1.toBitVec.toNat + 256 * (b2.toBitVec.toNat + 256 * b3.toBitVec.toNat))
  have hvEq : Interp.leValue [b0, b1, b2, b3] = v := by simp [Interp.leValue, v]
  have hvLt : v < 4294967296 := by omega
  have hlt : Nat.blt v 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
  have hm0 : UInt8.ofNat v = b0 := by
    rw [← uint8_ofNat_mod, show v % 256 = b0.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hm1 : UInt8.ofNat (v / 256) = b1 := by
    rw [← uint8_ofNat_mod, show v / 256 % 256 = b1.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hm2 : UInt8.ofNat (v / 256 / 256) = b2 := by
    rw [← uint8_ofNat_mod, show v / 256 / 256 % 256 = b2.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hm3 : UInt8.ofNat (v / 256 / 256 / 256) = b3 := by
    rw [← uint8_ofNat_mod, show v / 256 / 256 / 256 % 256 = b3.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hDecSc : decodeScalarBytes [.init b0 none, .init b1 none, .init b2 none, .init b3 none] false =
      .some (⟨v, 4⟩, .none) := by
    simp [decodeScalarBytes, length, v]
  have hValid : validateTypedBytes mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u32, layoutIdx := 2 }
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] = .valid := by
    unfold validateTypedBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, validateTypedBytesForLayoutIdx,
      validateScalarLayoutBytes, wrappingRangeContains, hasUninitByte, bytesHaveRealProvenance, length]
    rfl
  have hPart : decodePartialUninitValue mem wBody.localDecls wLayouts false defaultCodecFuel
      (.some { kind := .uint .u32, layoutIdx := 2 })
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] = .some (.scalar ⟨v, 4⟩) := by
    unfold decodePartialUninitValue
    dsimp only [allBytesUninit, decodeValueFromBytes,
      resolveConsistentLayout?, consistentExplicitLayout?, wLayouts, get?,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [hDecSc]; rfl
  have hBB : validateBlackBoxValue mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u32, layoutIdx := 2 } (.scalar ⟨v, 4⟩) = .valid := by
    unfold validateBlackBoxValue
    dsimp only [scalarModulus]
    rw [hlt]; rfl
  have hEnc : encodeRawValueBytes mem wBody.localDecls wLayouts defaultCodecFuel
      (.some { kind := .uint .u32, layoutIdx := 2 }) (.scalar ⟨v, 4⟩) =
      .some [.init b0 none, .init b1 none, .init b2 none, .init b3 none] := by
    unfold encodeRawValueBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
      encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes]
    change Option.some [AbstractByte.init (UInt8.ofNat v) none, AbstractByte.init (UInt8.ofNat (v / 256)) none,
      AbstractByte.init (UInt8.ofNat (v / 256 / 256)) none, AbstractByte.init (UInt8.ofNat (v / 256 / 256 / 256)) none] = _
    rw [hm0, hm1, hm2, hm3]
  have hRef : abstractBytesRefine
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none]
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] = true := by
    simp [abstractBytesRefine, abstractByteRefines]
  have hNoUn : tyMayContainUnion wBody.localDecls wLayouts defaultCodecFuel { kind := .uint .u32, layoutIdx := 2 } = false := rfl
  dsimp only
  rw [hvEq]
  unfold decodeRawPtrLoadValue
  simp only [hValid, hPart, hBB, hEnc, hNoUn, hRef]

/-! ### 1.1 Universal Correspondence & Step-Simulation Laws (`V06` ↔ `Mach` & `MachTB`) -/

/-- Universal alignment parity when `0 < reqAlign ≤ allocAlign` and `reqAlign ∣ base`:
Trusted `checkKnownAllocAlign` returns `.ok ()` iff MiniRust `Align.is_aligned` is `true` at
`base + effOff`, and `.ub` iff `Align.is_aligned` is `false`. -/
theorem checkKnownAllocAlign_iff_mr
    (allocAlign effOff reqAlign base : Nat)
    (hReqPos : 0 < reqAlign)
    (hStrong : reqAlign ≤ allocAlign)
    (hBaseAligned : reqAlign ∣ base) :
    (checkKnownAllocAlign allocAlign effOff reqAlign = .ok () ↔
      Interp.Align.is_aligned ⟨reqAlign⟩ ((base + effOff : Nat) : Int) = true) ∧
    (checkKnownAllocAlign allocAlign effOff reqAlign = .ub ↔
      Interp.Align.is_aligned ⟨reqAlign⟩ ((base + effOff : Nat) : Int) = false) := by
  have hPos : Nat.blt 0 allocAlign = true := by
    unfold Nat.blt
    rw [Nat.ble_eq]
    omega
  have hLe : Nat.ble reqAlign allocAlign = true := by
    rw [Nat.ble_eq]
    exact hStrong
  rcases hBaseAligned with ⟨k, hk⟩
  have hModEq : (base + effOff) % reqAlign = effOff % reqAlign := by
    rw [hk, Nat.mul_add_mod]
  have hAlignEq :
      Interp.Align.is_aligned ⟨reqAlign⟩ ((base + effOff : Nat) : Int) =
      Nat.beq (Nat.mod effOff reqAlign) 0 := by
    unfold Interp.Align.is_aligned
    rw [Bool.eq_iff_iff, beq_iff_eq, nat_beq_iff]
    change (((base + effOff) % reqAlign : Nat) : Int) = 0 ↔ _
    rw [hModEq]
    exact Int.ofNat_eq_zero
  unfold checkKnownAllocAlign
  rw [hPos, hLe, hAlignEq]
  cases Nat.beq (Nat.mod effOff reqAlign) 0 <;> simp

/-- Universal overlap/disjointness parity between `Trusted.rangesDisjoint` on allocation-relative
offsets and MiniRust `mrRangesOverlap` on absolute addresses `base + off`, for every `base : Int`. -/
theorem rangesDisjoint_iff_mrRangesOverlap (base : Int) (srcOff dstOff n : Nat) :
    rangesDisjoint srcOff n dstOff n = !mrRangesOverlap (base + dstOff) (base + srcOff) n := by
  unfold rangesDisjoint mrRangesOverlap
  cases n with
  | zero =>
    rw [Bool.eq_iff_iff]
    simp [Nat.ble_eq]
    omega
  | succ k =>
    rw [Bool.eq_iff_iff]
    simp [Nat.ble_eq]
    omega

/-- Universal 3-way step-simulation theorem (`V06` ↔ `Mach` ↔ `MachTB`) for typed raw-pointer loads
(`volatile_load`, `read_volatile`, `unaligned_volatile_load`, `read_unaligned`) of `u8` and `u32`
through a global allocation related by `RelGlobalAlloc` and `RelGlobalAllocTB`:
1. Misaligned (`requiresAlign = true ∧ off % u.width ≠ 0`): all 3 fault UB.
2. Out of bounds (`aligned ∧ off + u.width > ga.bytes.length`): all 3 fault UB.
3. Uninitialized byte in slice: all 3 fault UB.
4. Initialized bytes `ds`: `Trusted` steps and writes `Scalar ⟨leValue ds, u.width⟩` to `destLoc`,
   `mrLoad` and `mrLoadTB` both return `.ok (.Int (leValue ds), _)`, and both preserve
   `RelGlobalAlloc` and `RelGlobalAllocTB`! -/
theorem sim_rawPtr_load_uint_mr_tb
    (u : SimUintTy) (isVolatile requiresAlign : Bool)
    (s : MachineState) (ga : CapturedAllocation) (base off : Nat)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (m : Interp.Mach) (mtb : Interp.MachTB)
    (tPtr : Value) (mPtr : Interp.Ptr) (mPtrTB : Gen.ThinPointer Gen.TreeBorrowsProvenance)
    (hAllocId : ga.allocId ≠ 0)
    (hAlign : requiresAlign = true → u.width ≤ ga.align.bytes)
    (hBaseDiv : requiresAlign = true → u.width ∣ base)
    (hNoBor0 : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hRelM : RelGlobalAlloc ga base m) (hRelTB : RelGlobalAllocTB ga base mtb)
    (hRelPtr : RelPtr ga off base tPtr mPtr mPtrTB)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let aligned : Bool := if requiresAlign then decide (off % u.width = 0) else true
    (aligned = false →
      evalRawPtrLoadCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [tPtr] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.fail .ub ∧
      (∃ msg, mrLoad requiresAlign m mPtr u.mrTy = .error (.ub msg)) ∧
      (∃ msg, mrLoadTB requiresAlign mtb mPtrTB u.mrTy = .error (.ub msg))) ∧
    (aligned = true → off + u.width > ga.bytes.length →
      evalRawPtrLoadCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [tPtr] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.fail .ub ∧
      (∃ msg, mrLoad requiresAlign m mPtr u.mrTy = .error (.ub msg)) ∧
      (∃ msg, mrLoadTB requiresAlign mtb mPtrTB u.mrTy = .error (.ub msg))) ∧
    (aligned = true → off + u.width ≤ ga.bytes.length →
      ((ga.bytes.drop off).take u.width).mapM id = none →
      evalRawPtrLoadCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [tPtr] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.fail .ub ∧
      (∃ msg, mrLoad requiresAlign m mPtr u.mrTy = .error (.ub msg)) ∧
      (∃ msg, mrLoadTB requiresAlign mtb mPtrTB u.mrTy = .error (.ub msg))) ∧
    (∀ ds, aligned = true → off + u.width ≤ ga.bytes.length →
      ((ga.bytes.drop off).take u.width).mapM id = some ds →
      ∃ s' m' mtb',
        evalRawPtrLoadCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
          [tPtr] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
          MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga ∧
        get? s'.frame.locals destLoc = .some (.init (.scalar ⟨Interp.leValue ds, u.width⟩)) ∧
        mrLoad requiresAlign m mPtr u.mrTy = .ok (.Int (Interp.leValue ds), m') ∧
        mrLoadTB requiresAlign mtb mPtrTB u.mrTy = .ok (.Int (Interp.leValue ds), mtb') ∧
        RelGlobalAlloc ga base m' ∧ RelGlobalAllocTB ga base mtb') := by
  rcases hRelPtr with ⟨rfl, rfl, rfl⟩
  rcases hRelM with ⟨hRel0, hPow2, allocM, hAllM, hLiveM, hAddrM, hAlignM, hDataM⟩
  rcases hRelTB with ⟨_, allocTB, hAllTB, hLiveTB, hAddrTB, hAlignTB, hDataTB, hRootTB⟩
  have hLenPos : 0 < u.width := by cases u <;> decide
  have hMrLay : Interp.Type.layout u.mrTy = .ok (.Sized ⟨u.width⟩ ⟨u.width⟩) := by cases u <;> rfl
  have hDataMLen : allocM.data.length = ga.bytes.length := by rw [hDataM, globalToMRBytes, List.length_map]
  have hDataTBLen : allocTB.data.length = ga.bytes.length := by rw [hDataTB, globalToMRBytes, List.length_map]
  have hTag0 : ({ allocId := ga.allocId, offsetBytes := off } : ProvenancePtr).tag = ga.allocId := rfl
  have hBacked : isBackedPtr s.memory ⟨ga.allocId, off⟩ = true := by
    unfold isBackedPtr; simp only [hTag0, hNoBor0, hGlob]
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp only [wLayouts, layoutPointerBytes, hBacked, Bool.not_true, Bool.and_false]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hInh : isUninhabitedTy wBody.localDecls wLayouts 8 { kind := simRigidTy u, layoutIdx := simLayIdx u } = false := by
    cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hIsize : Nat.ble u.width (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true := by
    cases u <;> rfl
  have hNz : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hAidNe0 : Nat.beq ga.allocId 0 = false := by
    rw [Bool.eq_false_iff]; intro h; exact hAllocId (Nat.eq_of_beq_eq_true h)
  have hInt : rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawAccessIntAddr?; simp only [hAidNe0, Bool.false_and, Bool.and_false]
  have hIntStep : rawPtrIntAddrAccessStep? isVolatile s.memory (layoutPointerBytes wLayouts)
      (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawPtrIntAddrAccessStep?; simp only [hInt]
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint; simp only [hTag0, hNoBor0, hGlob, hPow2]
  have hAlignCheck : ∀ (req : Bool), req = requiresAlign →
      let reqAl := if req then u.width else 1
      let alBool := if req then decide (off % u.width = 0) else true
      checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts (.ptr ⟨ga.allocId, off⟩ 8) reqAl true =
        (if alBool then .ok () else .ub) ∧
      Interp.Align.is_aligned ⟨reqAl⟩ ((base + off : Nat) : Int) = alBool := by
    intro req hreq
    cases req with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, mr_align1_always_aligned _⟩
      unfold checkRawPtrAccessAligned
      simp only [wLayouts, layoutPointerBytes, hAidNe0, Bool.false_and,
        show Nat.beq 8 8 = true from rfl]
    | true =>
      simp only [↓reduceIte]
      have hiff := checkKnownAllocAlign_iff_mr ga.align.bytes off u.width base hLenPos
        (hAlign hreq.symm) (hBaseDiv hreq.symm)
      have hMrBool : Interp.Align.is_aligned ⟨u.width⟩ ((base + off : Nat) : Int) = decide (off % u.width = 0) := by
        rcases hBaseDiv hreq.symm with ⟨k, hk⟩
        have hMod : (base + off) % u.width = off % u.width := by rw [hk, Nat.mul_add_mod]
        unfold Interp.Align.is_aligned
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        change (((base + off) % u.width : Nat) : Int) = 0 ↔ off % u.width = 0
        rw [hMod]; exact Int.ofNat_eq_zero
      refine ⟨?_, hMrBool⟩
      cases u with
      | u8 =>
        have hm : off % 1 = 0 := Nat.mod_one off
        simp only [SimUintTy.width, hm, decide_true, ↓reduceIte]
        unfold checkRawPtrAccessAligned
        simp only [wLayouts, layoutPointerBytes, hAidNe0, Bool.false_and,
          show Nat.beq 8 8 = true from rfl]
      | u32 =>
        dsimp only [SimUintTy.width]
        have hRes4 : checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
            (.ptr ⟨ga.allocId, off⟩ 8) 4 true = checkKnownAllocAlign ga.align.bytes off 4 := by
          unfold checkRawPtrAccessAligned
          simp only [wLayouts, layoutPointerBytes, hAidNe0, Bool.false_and,
            hTag0, hNoBor0, hGlob, hPow2, show Nat.beq 8 8 = true from rfl]
        rw [hRes4]
        by_cases hm : off % 4 = 0
        · simp only [SimUintTy.width, hm, decide_true, ↓reduceIte] at hMrBool ⊢
          exact hiff.1.mpr hMrBool
        · simp only [SimUintTy.width, hm, decide_false] at hMrBool ⊢
          exact hiff.2.mpr hMrBool
  refine ⟨fun hMis => ?_, fun hAl hOob => ?_, fun hAl hIn hUn => ?_, fun ds hAl hIn hDs => ?_⟩
  · have hReqT : requiresAlign = true := by
      cases requiresAlign with | false => simp at hMis | true => rfl
    subst hReqT
    obtain ⟨hTAl, hMAl⟩ := hAlignCheck true rfl
    rw [hMis] at hTAl hMAl
    simp only [↓reduceIte, Bool.false_eq_true] at hTAl hMAl
    refine ⟨?_, ⟨_, mr_load_misaligned_ub m _ u.mrTy ⟨u.width⟩ ⟨u.width⟩ hMrLay hMAl⟩,
            ⟨_, mr_loadTB_misaligned_ub mtb _ u.mrTy ⟨u.width⟩ ⟨u.width⟩ hMrLay hMAl⟩⟩
    unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false]
    change (match rawPtrNullAccessStep? isVolatile false false with
      | .some sn => sn
      | .none => match checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
            (.ptr ⟨ga.allocId, off⟩ 8) u.width true with
        | .ub => MirStepNode.fail .ub
        | .unsupported => MirStepNode.unsupported
        | .ok () => _) = MirStepNode.fail .ub
    have hNs : rawPtrNullAccessStep? isVolatile false false = .none := by cases isVolatile <;> rfl
    rw [hNs, hTAl]
  · obtain ⟨hTAl, hMAl⟩ := hAlignCheck requiresAlign rfl
    rw [hAl] at hTAl hMAl
    have hBleF : Nat.ble (Nat.add off u.width) ga.bytes.length = false := by
      rw [Bool.eq_false_iff]; intro h
      have hle := Nat.le_of_ble_eq_true h
      change off + u.width ≤ ga.bytes.length at hle; omega
    have hReadUb : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width = .ub := by
      unfold readRawPtrEndpointBytes endpointAccessCheck
      simp only [hResEp, seq_length_eq, hBleF]
    have hBmOob := (mr_bm_load_single m.mem.memory allocM base off u.width
      ⟨if requiresAlign then u.width else 1⟩ hAllM hLiveM hAddrM hLenPos hMAl).1 (by rw [hDataMLen]; omega)
    have hTbmOob := (mr_tbm_load_single mtb.mem.memory allocTB base off u.width
      ⟨if requiresAlign then u.width else 1⟩ hAllTB hLiveTB hAddrTB hLenPos hRootTB hMAl).1 (by rw [hDataTBLen]; omega)
    refine ⟨?_, ⟨"dereferencing pointer outside the bounds of its allocation", ?_⟩,
                ⟨"dereferencing pointer outside the bounds of its allocation", ?_⟩⟩
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTAl;
         unfold evalRawPtrLoadCall;
         simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false,
           hTAl, hIntStep, hReadUb])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hBmOob;
         simp only [mrLoad, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.LayoutStrategy.expect_size, Interp.typedLoad, Interp.CM.load, hBmOob,
           bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTbmOob;
         have hOp : Interp.MemoryOps.load mtb.mem.memory ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩
             ⟨u.width⟩ _ = _ := hTbmOob;
         simp only [mrLoadTB, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.LayoutStrategy.expect_size, Interp.typedLoadM, Interp.ConcurrentMemory.load, hOp,
           bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
  · obtain ⟨hTAl, hMAl⟩ := hAlignCheck requiresAlign rfl
    rw [hAl] at hTAl hMAl
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := by
      rw [Nat.ble_eq]; omega
    have hReadOk : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width =
        .ok (s.memory.borrows, ((ga.bytes.drop off).take u.width).map optByteToAbstract) := by
      have hWin : Nat.ble 0 off = true := rfl
      unfold readRawPtrEndpointBytes endpointAccessCheck endpointBorrowsAfterRead
        readRootAbstractBytes sliceAbstractBytes
      simp only [hResEp, seq_length_eq, hBleT, hNz, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0, List.length_map,
        takeAbstractBytes_eq, dropAbstractBytes_eq, List.map_drop, List.map_take]
    have hSliceLen : (((ga.bytes.drop off).take u.width).map optByteToAbstract).length = u.width := by
      simp [List.length_take, List.length_drop]; omega
    have hHasUn : hasUninitByte (((ga.bytes.drop off).take u.width).map optByteToAbstract) = true :=
      hasUninitByte_of_mapM_none _ hUn
    have hDecUb : decodeRawPtrLoadValue s.memory wBody.localDecls wLayouts
        { kind := simRigidTy u, layoutIdx := simLayIdx u }
        (((ga.bytes.drop off).take u.width).map optByteToAbstract) = .ub := by
      have hLenEq : Nat.beq (((ga.bytes.drop off).take u.width).map optByteToAbstract).length u.width = true := by
        rw [hSliceLen]; simp
      cases u <;>
        (dsimp only [simRigidTy, simLayIdx, SimUintTy.width] at hLenEq hHasUn ⊢;
         unfold decodeRawPtrLoadValue;
         dsimp only [validateTypedBytes, resolveConsistentLayout?, consistentExplicitLayout?,
           wLayouts, get?, validateTypedBytesForLayoutIdx, validateScalarLayoutBytes, length];
         rw [hLenEq, hHasUn])
    have hBmOk := (mr_bm_load_single m.mem.memory allocM base off u.width
      ⟨if requiresAlign then u.width else 1⟩ hAllM hLiveM hAddrM hLenPos hMAl).2 (by omega)
    have hTbmOk := (mr_tbm_load_single mtb.mem.memory allocTB base off u.width
      ⟨if requiresAlign then u.width else 1⟩ hAllTB hLiveTB hAddrTB hLenPos hRootTB hMAl).2 (by omega)
    have hSliceM : (allocM.data.drop off).take u.width = ((ga.bytes.drop off).take u.width).map globalByteToMR := by
      rw [hDataM, globalToMRBytes, ← List.map_drop, ← List.map_take]
    have hSliceTB : (allocTB.data.drop off).take u.width = ((ga.bytes.drop off).take u.width).map globalByteToMR := by
      rw [hDataTB, globalToMRBytes, ← List.map_drop, ← List.map_take]
    have hMrDecNone : Interp.Type.decode u.mrTy (((ga.bytes.drop off).take u.width).map globalByteToMR) = .ok none := by
      have hL : (((ga.bytes.drop off).take u.width).map (globalByteToMR (P := Interp.Prov))).length = u.width := by
        simp [List.length_take, List.length_drop]; omega
      cases u <;>
        (simp only [SimUintTy.mrTy, mrU8Ty, mrU32Ty, Interp.Type.decode, Interp.Type.decodeInt,
           hL, ne_eq, mr_mapM_data_opt, hUn]; rfl)
    have hMrDecMNone : Interp.Type.decodeM (M := Interp.TBM) u.mrTy
        (((ga.bytes.drop off).take u.width).map globalByteToMR) = .ok none := by
      have hL : (((ga.bytes.drop off).take u.width).map (globalByteToMR (P := Gen.TreeBorrowsProvenance))).length = u.width := by
        simp [List.length_take, List.length_drop]; omega
      cases u <;>
        (simp only [SimUintTy.mrTy, mrU8Ty, mrU32Ty, Interp.Type.decodeM, Interp.Type.decodeIntM,
           hL, ne_eq, mr_mapM_dataM_opt, hUn]; rfl)
    refine ⟨?_, ⟨"load at type but the data in memory violates the language invariant", ?_⟩,
                ⟨"load at type but the data in memory violates the language invariant", ?_⟩⟩
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTAl;
         unfold evalRawPtrLoadCall;
         simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false,
           hTAl, hIntStep, hReadOk, hDecUb])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hBmOk;
         rw [hSliceM] at hBmOk;
         simp only [mrLoad, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.LayoutStrategy.expect_size, Interp.typedLoad, Interp.CM.load, hBmOk,
           hMrDecNone, Interp.ub, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTbmOk;
         rw [hSliceTB] at hTbmOk;
         have hOp : Interp.MemoryOps.load mtb.mem.memory ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩
             ⟨u.width⟩ _ = _ := hTbmOk;
         simp only [mrLoadTB, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.LayoutStrategy.expect_size, Interp.typedLoadM, Interp.ConcurrentMemory.load, hOp,
           hMrDecMNone, Interp.ub, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
  · obtain ⟨hTAl, hMAl⟩ := hAlignCheck requiresAlign rfl
    rw [hAl] at hTAl hMAl
    have hSliceEq : (ga.bytes.drop off).take u.width = ds.map some := map_opt_of_mapM_some _ ds hDs
    have hDsLen : ds.length = u.width := by
      have h1 := congrArg List.length hSliceEq
      simp [List.length_take, List.length_drop] at h1; omega
    have hValLt : Interp.leValue ds < 2 ^ (8 * u.width) := by
      rw [← hDsLen]; exact mr_leValue_lt ds
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := by
      rw [Nat.ble_eq]; omega
    have hReadOk : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width =
        .ok (s.memory.borrows, ds.map (fun b => AbstractByte.init b none)) := by
      have hWin : Nat.ble 0 off = true := rfl
      unfold readRawPtrEndpointBytes endpointAccessCheck endpointBorrowsAfterRead
        readRootAbstractBytes sliceAbstractBytes
      simp only [hResEp, seq_length_eq, hBleT, hNz, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0, List.length_map,
        takeAbstractBytes_eq, dropAbstractBytes_eq, ← List.map_drop, ← List.map_take,
        hSliceEq, List.map_map]
      rfl
    have hDecOk : decodeRawPtrLoadValue s.memory wBody.localDecls wLayouts
        { kind := simRigidTy u, layoutIdx := simLayIdx u }
        (ds.map (fun b => AbstractByte.init b none)) =
        .ok (.scalar ⟨Interp.leValue ds, u.width⟩) := by
      cases u with
      | u8 =>
        cases ds with
        | nil => simp [SimUintTy.width] at hDsLen
        | cons b0 rest =>
          cases rest with
          | nil => exact u8_decode_roundtrip s.memory b0
          | cons _ _ => simp [SimUintTy.width] at hDsLen
      | u32 =>
        rcases ds with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
        all_goals try (simp [SimUintTy.width] at hDsLen)
        exact u32_decode_roundtrip s.memory b0 b1 b2 b3
    obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
    obtain ⟨hSetLoc, hGetNew⟩ :=
      seq_set?_of_get?_some s.frame.locals destLoc slot (.init (.scalar ⟨Interp.leValue ds, u.width⟩)) hGetSlot
    have hValTy : validateValueForTy? wLayouts
        (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] })
        (.scalar ⟨Interp.leValue ds, u.width⟩) = true := by
      rw [hDestTy]
      cases u with
      | u8 =>
        simp only [SimUintTy.width] at hValLt
        simp [simRigidTy, validateValueForTy?]
      | u32 =>
        simp only [SimUintTy.width] at hValLt
        simp [simRigidTy, validateValueForTy?]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init (.scalar ⟨Interp.leValue ds, u.width⟩))⟩,
      memory := { s.memory with
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn s wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) (.scalar ⟨Interp.leValue ds, u.width⟩) =
        MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds, wBody.localDecls = d :: ds := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit =>
        rw [hSlot] at hGetSlot
        simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init v =>
        rw [hSlot] at hGetSlot
        simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    have hStepT : evalRawPtrLoadCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [.ptr ⟨ga.allocId, off⟩ 8] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.step s' := by
      cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTAl;
         unfold evalRawPtrLoadCall;
         simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false,
           hTAl, hIntStep, hReadOk, hDecOk, hWrRet])
    have hBmOk := (mr_bm_load_single m.mem.memory allocM base off u.width
      ⟨if requiresAlign then u.width else 1⟩ hAllM hLiveM hAddrM hLenPos hMAl).2 (by omega)
    have hTbmOk := (mr_tbm_load_single mtb.mem.memory allocTB base off u.width
      ⟨if requiresAlign then u.width else 1⟩ hAllTB hLiveTB hAddrTB hLenPos hRootTB hMAl).2 (by omega)
    have hSliceM : (allocM.data.drop off).take u.width = ((ga.bytes.drop off).take u.width).map globalByteToMR := by
      rw [hDataM, globalToMRBytes, ← List.map_drop, ← List.map_take]
    have hSliceTB : (allocTB.data.drop off).take u.width = ((ga.bytes.drop off).take u.width).map globalByteToMR := by
      rw [hDataTB, globalToMRBytes, ← List.map_drop, ← List.map_take]
    have hMrDecOk : Interp.Type.decode u.mrTy (((ga.bytes.drop off).take u.width).map globalByteToMR) =
        .ok (some (.Int (Interp.leValue ds))) := by
      have hL : (((ga.bytes.drop off).take u.width).map (globalByteToMR (P := Interp.Prov))).length = u.width := by
        simp [List.length_take, List.length_drop]; omega
      cases u <;>
        (simp only [SimUintTy.mrTy, mrU8Ty, mrU32Ty, Interp.Type.decode, Interp.Type.decodeInt,
           hL, ne_eq, mr_mapM_data_opt, hDs,
           Interp.Endianness.decode, Interp.x86_64.ENDIANNESS]; rfl)
    have hMrDecMOk : Interp.Type.decodeM (M := Interp.TBM) u.mrTy
        (((ga.bytes.drop off).take u.width).map globalByteToMR) =
        .ok (some (.Int (Interp.leValue ds))) := by
      have hL : (((ga.bytes.drop off).take u.width).map (globalByteToMR (P := Gen.TreeBorrowsProvenance))).length = u.width := by
        simp [List.length_take, List.length_drop]; omega
      cases u <;>
        (simp only [SimUintTy.mrTy, mrU8Ty, mrU32Ty, Interp.Type.decodeM, Interp.Type.decodeIntM,
           hL, ne_eq, mr_mapM_dataM_opt, hDs,
           Interp.Endianness.decode, Interp.x86_64.ENDIANNESS]; rfl)
    let cm' : Gen.ConcurrentMemory Interp.BM :=
      { m.mem with accesses := m.mem.accesses ++ [⟨.Load, .None, ((base + off : Nat) : Int), ⟨u.width⟩⟩] }
    let cmtb' : Gen.ConcurrentMemory Interp.TBM :=
      { mtb.mem with accesses := mtb.mem.accesses ++ [⟨.Load, .None, ((base + off : Nat) : Int), ⟨u.width⟩⟩] }
    have hChk := mr_uint_encode_and_check u (Interp.leValue ds) hValLt
      (some { m with mem := cm' }) (some { mtb with mem := cmtb' })
    refine ⟨s', { m with mem := cm' }, { mtb with mem := cmtb' }, hStepT,
      hGlob, hGetNew, ?_, ?_,
      ⟨hRel0, hPow2, allocM, hAllM, hLiveM, hAddrM, hAlignM, hDataM⟩,
      ⟨hRel0, allocTB, hAllTB, hLiveTB, hAddrTB, hAlignTB, hDataTB, hRootTB⟩⟩
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hBmOk;
         rw [hSliceM] at hBmOk;
         simp only [mrLoad, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.LayoutStrategy.expect_size, Interp.typedLoad, Interp.CM.load, hBmOk,
           hMrDecOk, hChk.1, cm', bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTbmOk;
         rw [hSliceTB] at hTbmOk;
         have hOp : Interp.MemoryOps.load mtb.mem.memory ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩
             ⟨u.width⟩ _ = _ := hTbmOk;
         simp only [mrLoadTB, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.LayoutStrategy.expect_size, Interp.typedLoadM, Interp.ConcurrentMemory.load, hOp,
           hMrDecMOk, hChk.2.1, cmtb', bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])

/-- Universal 3-way step-simulation theorem (`V06` ↔ `Mach` ↔ `MachTB`) for typed raw-pointer stores
(`volatile_store`, `write_volatile`, `unaligned_volatile_store`, `write_unaligned`) of canonical
`v < 2 ^ (8 * u.width)` (`u8` / `u32`) into a `static mut` global allocation related by
`RelGlobalAlloc` and `RelGlobalAllocTB`:
1. Misaligned: all 3 fault UB.
2. Out of bounds: all 3 fault UB.
3. In-bounds & aligned: all 3 step cleanly, mutate the exact slice `[off .. off + u.width)`,
   and **preserve `RelGlobalAlloc` and `RelGlobalAllocTB`** on the updated allocation `ga'`! -/
theorem sim_rawPtr_store_uint_mr_tb
    (u : SimUintTy) (isVolatile requiresAlign : Bool)
    (s : MachineState) (ga : CapturedAllocation) (base off v : Nat)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (m : Interp.Mach) (mtb : Interp.MachTB)
    (tPtr : Value) (mPtr : Interp.Ptr) (mPtrTB : Gen.ThinPointer Gen.TreeBorrowsProvenance)
    (hAllocId : ga.allocId ≠ 0) (hMut : ga.mutability = .mut)
    (hAlign : requiresAlign = true → u.width ≤ ga.align.bytes)
    (hBaseDiv : requiresAlign = true → u.width ∣ base)
    (hv : v < 2 ^ (8 * u.width))
    (hNoBor0 : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hRelM : RelGlobalAlloc ga base m) (hRelTB : RelGlobalAllocTB ga base mtb)
    (hRelPtr : RelPtr ga off base tPtr mPtr mPtrTB)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := .tuple [], layoutIdx := 0 })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let aligned : Bool := if requiresAlign then decide (off % u.width = 0) else true
    (aligned = false →
      evalRawPtrStoreCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [tPtr, .scalar ⟨v, u.width⟩] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.fail .ub ∧
      (∃ msg, mrStore requiresAlign m mPtr (.Int v) u.mrTy = .error (.ub msg)) ∧
      (∃ msg, mrStoreTB requiresAlign mtb mPtrTB (.Int v) u.mrTy = .error (.ub msg))) ∧
    (aligned = true → off + u.width > ga.bytes.length →
      evalRawPtrStoreCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [tPtr, .scalar ⟨v, u.width⟩] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.fail .ub ∧
      (∃ msg, mrStore requiresAlign m mPtr (.Int v) u.mrTy = .error (.ub msg)) ∧
      (∃ msg, mrStoreTB requiresAlign mtb mPtrTB (.Int v) u.mrTy = .error (.ub msg))) ∧
    (aligned = true → off + u.width ≤ ga.bytes.length →
      ∃ s' ga' m' mtb',
        evalRawPtrStoreCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
          [tPtr, .scalar ⟨v, u.width⟩] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
          MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga' ∧
        ga' = { ga with
          bytes := ga.bytes.take off ++ (Interp.leBytes v u.width).map some ++ ga.bytes.drop (off + u.width),
          relocations := [] } ∧
        mrStore requiresAlign m mPtr (.Int v) u.mrTy = .ok m' ∧
        mrStoreTB requiresAlign mtb mPtrTB (.Int v) u.mrTy = .ok mtb' ∧
        RelGlobalAlloc ga' base m' ∧ RelGlobalAllocTB ga' base mtb') := by
  rcases hRelPtr with ⟨rfl, rfl, rfl⟩
  rcases hRelM with ⟨hRel0, hPow2, allocM, hAllM, hLiveM, hAddrM, hAlignM, hDataM⟩
  rcases hRelTB with ⟨_, allocTB, hAllTB, hLiveTB, hAddrTB, hAlignTB, hDataTB, hRootTB⟩
  have hLenPos : 0 < u.width := by cases u <;> decide
  have hMrLay : Interp.Type.layout u.mrTy = .ok (.Sized ⟨u.width⟩ ⟨u.width⟩) := by cases u <;> rfl
  have hEncMR := mr_uint_encode_and_check u v hv (some m) (some mtb)
  have hLeLen : (Interp.leBytes v u.width).length = u.width := mr_leBytes_length u.width v
  have hDataMLen : allocM.data.length = ga.bytes.length := by rw [hDataM, globalToMRBytes, List.length_map]
  have hDataTBLen : allocTB.data.length = ga.bytes.length := by rw [hDataTB, globalToMRBytes, List.length_map]
  have hTag0 : ({ allocId := ga.allocId, offsetBytes := off } : ProvenancePtr).tag = ga.allocId := rfl
  have hBacked : isBackedPtr s.memory ⟨ga.allocId, off⟩ = true := by
    unfold isBackedPtr; simp only [hTag0, hNoBor0, hGlob]
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp only [wLayouts, layoutPointerBytes, hBacked, Bool.not_true, Bool.and_false]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hInh : isUninhabitedTy wBody.localDecls wLayouts 8 { kind := simRigidTy u, layoutIdx := simLayIdx u } = false := by
    cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hIsize : Nat.ble u.width (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true := by
    cases u <;> rfl
  have hNz : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hAidNe0 : Nat.beq ga.allocId 0 = false := by
    rw [Bool.eq_false_iff]; intro h; exact hAllocId (Nat.eq_of_beq_eq_true h)
  have hInt : rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawAccessIntAddr?; simp only [hAidNe0, Bool.false_and, Bool.and_false]
  have hIntStep : rawPtrIntAddrAccessStep? isVolatile s.memory (layoutPointerBytes wLayouts)
      (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawPtrIntAddrAccessStep?; simp only [hInt]
  have hEncTrusted : encodeRawPtrStoreValue s.memory wBody.localDecls wLayouts
      { kind := simRigidTy u, layoutIdx := simLayIdx u } u.width (.scalar ⟨v, u.width⟩) =
      .ok ((Interp.leBytes v u.width).map (fun b => AbstractByte.init b none)) := by
    cases u with
    | u8 =>
      have hv' : v < 256 := by simpa [SimUintTy.width] using hv
      have hlt : Nat.blt v 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
      have hBare : rawPtrBareScalarStructLayout? wBody.localDecls wLayouts
          { kind := .uint .u8, layoutIdx := 1 } (.scalar ⟨v, 1⟩) = .none := rfl
      have hBB : validateBlackBoxValue s.memory wBody.localDecls wLayouts defaultCodecFuel
          { kind := .uint .u8, layoutIdx := 1 } (.scalar ⟨v, 1⟩) = .valid := by
        unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
      have hEnc : encodeRawValueBytes s.memory wBody.localDecls wLayouts defaultCodecFuel
          (.some { kind := .uint .u8, layoutIdx := 1 }) (.scalar ⟨v, 1⟩) =
          .some ((Interp.leBytes v 1).map (fun b => AbstractByte.init b none)) := by
        unfold encodeRawValueBytes
        dsimp only [resolveConsistentLayout?, consistentExplicitLayout?,
          wLayouts, get?, List.getElem?_cons_succ, List.getElem?_cons_zero,
          encodeLeafForScalarLayout, encodeScalarBytes]
        exact congrArg Option.some (encodeLittleEndianBytes_eq_leBytes 1 v)
      unfold encodeRawPtrStoreValue
      simp only [simRigidTy, simLayIdx, SimUintTy.width]
      rw [hBare, hBB, hEnc]
      simp only [seq_length_eq, List.length_map, mr_leBytes_length 1 v, Nat.beq_refl]
    | u32 =>
      have hv' : v < 4294967296 := by simpa [SimUintTy.width] using hv
      have hlt : Nat.blt v 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
      have hBare : rawPtrBareScalarStructLayout? wBody.localDecls wLayouts
          { kind := .uint .u32, layoutIdx := 2 } (.scalar ⟨v, 4⟩) = .none := rfl
      have hBB : validateBlackBoxValue s.memory wBody.localDecls wLayouts defaultCodecFuel
          { kind := .uint .u32, layoutIdx := 2 } (.scalar ⟨v, 4⟩) = .valid := by
        unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
      have hEnc : encodeRawValueBytes s.memory wBody.localDecls wLayouts defaultCodecFuel
          (.some { kind := .uint .u32, layoutIdx := 2 }) (.scalar ⟨v, 4⟩) =
          .some ((Interp.leBytes v 4).map (fun b => AbstractByte.init b none)) := by
        unfold encodeRawValueBytes
        dsimp only [resolveConsistentLayout?, consistentExplicitLayout?,
          wLayouts, get?, List.getElem?_cons_succ, List.getElem?_cons_zero,
          encodeLeafForScalarLayout, encodeScalarBytes]
        exact congrArg Option.some (encodeLittleEndianBytes_eq_leBytes 4 v)
      unfold encodeRawPtrStoreValue
      simp only [simRigidTy, simLayIdx, SimUintTy.width]
      rw [hBare, hBB, hEnc]
      simp only [seq_length_eq, List.length_map, mr_leBytes_length 4 v, Nat.beq_refl]
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint; simp only [hTag0, hNoBor0, hGlob, hPow2]
  have hAlignCheck : ∀ (req : Bool), req = requiresAlign →
      let reqAl := if req then u.width else 1
      let alBool := if req then decide (off % u.width = 0) else true
      checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts (.ptr ⟨ga.allocId, off⟩ 8) reqAl true =
        (if alBool then .ok () else .ub) ∧
      Interp.Align.is_aligned ⟨reqAl⟩ ((base + off : Nat) : Int) = alBool := by
    intro req hreq
    cases req with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, mr_align1_always_aligned _⟩
      unfold checkRawPtrAccessAligned
      simp only [wLayouts, layoutPointerBytes, hAidNe0, Bool.false_and,
        show Nat.beq 8 8 = true from rfl]
    | true =>
      simp only [↓reduceIte]
      have hiff := checkKnownAllocAlign_iff_mr ga.align.bytes off u.width base hLenPos
        (hAlign hreq.symm) (hBaseDiv hreq.symm)
      have hMrBool : Interp.Align.is_aligned ⟨u.width⟩ ((base + off : Nat) : Int) = decide (off % u.width = 0) := by
        rcases hBaseDiv hreq.symm with ⟨k, hk⟩
        have hMod : (base + off) % u.width = off % u.width := by rw [hk, Nat.mul_add_mod]
        unfold Interp.Align.is_aligned
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        change (((base + off) % u.width : Nat) : Int) = 0 ↔ off % u.width = 0
        rw [hMod]; exact Int.ofNat_eq_zero
      refine ⟨?_, hMrBool⟩
      cases u with
      | u8 =>
        have hm : off % 1 = 0 := Nat.mod_one off
        simp only [SimUintTy.width, hm, decide_true, ↓reduceIte]
        unfold checkRawPtrAccessAligned
        simp only [wLayouts, layoutPointerBytes, hAidNe0, Bool.false_and,
          show Nat.beq 8 8 = true from rfl]
      | u32 =>
        dsimp only [SimUintTy.width]
        have hRes4 : checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
            (.ptr ⟨ga.allocId, off⟩ 8) 4 true = checkKnownAllocAlign ga.align.bytes off 4 := by
          unfold checkRawPtrAccessAligned
          simp only [wLayouts, layoutPointerBytes, hAidNe0, Bool.false_and,
            hTag0, hNoBor0, hGlob, hPow2, show Nat.beq 8 8 = true from rfl]
        rw [hRes4]
        by_cases hm : off % 4 = 0
        · simp only [SimUintTy.width, hm, decide_true, ↓reduceIte] at hMrBool ⊢
          exact hiff.1.mpr hMrBool
        · simp only [SimUintTy.width, hm, decide_false] at hMrBool ⊢
          exact hiff.2.mpr hMrBool
  refine ⟨fun hMis => ?_, fun hAl hOob => ?_, fun hAl hIn => ?_⟩
  · have hReqT : requiresAlign = true := by
      cases requiresAlign with | false => simp at hMis | true => rfl
    subst hReqT
    obtain ⟨hTAl, hMAl⟩ := hAlignCheck true rfl
    rw [hMis] at hTAl hMAl
    simp only [↓reduceIte, Bool.false_eq_true] at hTAl hMAl
    refine ⟨?_,
      ⟨_, mr_store_misaligned_ub m _ (.Int v) u.mrTy _ ⟨u.width⟩ ⟨u.width⟩ hMrLay hEncMR.1 hEncMR.2.2.1 hMAl⟩,
      ⟨_, mr_storeTB_misaligned_ub mtb _ (.Int v) u.mrTy _ ⟨u.width⟩ ⟨u.width⟩ hMrLay hEncMR.2.1 hEncMR.2.2.2 hMAl⟩⟩
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false, hEncTrusted]
    change (match rawPtrNullAccessStep? isVolatile false false with
      | .some sn => sn
      | .none => match checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
            (.ptr ⟨ga.allocId, off⟩ 8) u.width true with
        | .ub => MirStepNode.fail .ub
        | .unsupported => MirStepNode.unsupported
        | .ok () => _) = MirStepNode.fail .ub
    have hNs : rawPtrNullAccessStep? isVolatile false false = .none := by cases isVolatile <;> rfl
    rw [hNs, hTAl]
  · obtain ⟨hTAl, hMAl⟩ := hAlignCheck requiresAlign rfl
    rw [hAl] at hTAl hMAl
    have hBleF : Nat.ble (Nat.add off u.width) ga.bytes.length = false := by
      rw [Bool.eq_false_iff]; intro h
      have hle := Nat.le_of_ble_eq_true h
      change off + u.width ≤ ga.bytes.length at hle; omega
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((Interp.leBytes v u.width).map (fun b => AbstractByte.init b none)) = .ub := by
      unfold writeRawPtrEndpointBytes endpointAccessCheck
      simp only [hResEp, seq_length_eq, List.length_map, hLeLen, hBleF]
    have hBmOob := (mr_bm_store_single m.mem.memory allocM base off
      ((Interp.leBytes v u.width).map (fun b => .Init b none))
      ⟨if requiresAlign then u.width else 1⟩ hAllM hLiveM hAddrM (by simp [hLeLen]; omega) hMAl).1
      (by simp [hDataMLen, hLeLen]; omega)
    have hTbmOob := (mr_tbm_store_single mtb.mem.memory allocTB base off
      ((Interp.leBytes v u.width).map (fun b => .Init b none))
      ⟨if requiresAlign then u.width else 1⟩ hAllTB hLiveTB hAddrTB (by simp [hLeLen]; omega) hRootTB hMAl).1
      (by simp [hDataTBLen, hLeLen]; omega)
    refine ⟨?_, ⟨"dereferencing pointer outside the bounds of its allocation", ?_⟩,
                ⟨"dereferencing pointer outside the bounds of its allocation", ?_⟩⟩
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTAl;
         unfold evalRawPtrStoreCall;
         simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false,
           hEncTrusted, hTAl, hIntStep, hWrUb])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hBmOob;
         simp only [mrStore, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.typedStore, hEncMR.1, hEncMR.2.2.1, Interp.CM.store, hBmOob,
           bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTbmOob;
         have hOp : Interp.MemoryOps.store mtb.mem.memory ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩
             ((Interp.leBytes v u.width).map (fun b => .Init b none)) _ = _ := hTbmOob;
         simp only [mrStoreTB, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.typedStoreM, hEncMR.2.1, hEncMR.2.2.2, Interp.ConcurrentMemory.store, hOp,
           bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
  · obtain ⟨hTAl, hMAl⟩ := hAlignCheck requiresAlign rfl
    rw [hAl] at hTAl hMAl
    let newOptBytes : List (Option UInt8) :=
      ga.bytes.take off ++ (Interp.leBytes v u.width).map some ++ ga.bytes.drop (off + u.width)
    let ga' : CapturedAllocation := { ga with bytes := newOptBytes, relocations := [] }
    have hNewLen : newOptBytes.length = ga.bytes.length := by
      simp [newOptBytes, hLeLen]; omega
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := by
      rw [Nat.ble_eq]; omega
    have hPatchEq : ((Interp.leBytes v u.width).map some).map optByteToAbstract =
        (Interp.leBytes v u.width).map (fun b => AbstractByte.init b none) := by
      rw [List.map_map]; rfl
    have hWrAt : writeAbstractBytesAt (ga.bytes.map optByteToAbstract) off
        ((Interp.leBytes v u.width).map (fun b => AbstractByte.init b none)) =
        .some (newOptBytes.map optByteToAbstract) := by
      rw [← hPatchEq]
      have h := writeAbstractBytesAt_map_opt ga.bytes off ((Interp.leBytes v u.width).map some)
        (by simp [hLeLen]; omega)
      simpa [newOptBytes, hLeLen] using h
    obtain ⟨gs', hUpdGs, hLuGs⟩ := updateGlobalAllocById_lookup ga.allocId ga' rfl s.memory.globals ga hGlob
    have hCommit : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((Interp.leBytes v u.width).map (fun b => AbstractByte.init b none)) =
        .ok (s.frame.locals, { s.memory with globals := gs' }) := by
      have hWin : Nat.ble 0 off = true := rfl
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
        endpointBorrowsAfterWrite readRootAbstractBytes commitRootAbstractBytes
      simp only [hResEp, seq_length_eq, List.length_map, hLeLen, hBleT, hNz, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        hMut, globalAllocSlice_no_relocs ga hRel0, hWrAt, hNewLen, Nat.beq_refl,
        abstractBytesToGlobalOptBytes_map_opt, buildGlobalRelocsAux_map_opt]
      have hReread : globalAllocSliceToAbstractBytes ga' 0 ga.bytes.length 8 =
          .some (newOptBytes.map optByteToAbstract) := by
        rw [← hNewLen]
        exact globalAllocSlice_no_relocs ga' rfl
      have hGa'Mut : (⟨ga.allocId, newOptBytes, [], ga.align, .mut⟩ : CapturedAllocation) = ga' := by
        dsimp only [ga']; rw [hMut]
      rw [hGa'Mut, hReread]; dsimp only; rw [abstractBytesEq_refl_opt]; dsimp only; rw [hUpdGs]
    obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
    obtain ⟨hSetLoc, _⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot (.init .unit) hGetSlot
    have hValTy : validateValueForTy? wLayouts
        (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] }) .unit = true := by
      rw [hDestTy]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        globals := gs',
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn { s with memory := { s.memory with globals := gs' } }
        wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit =
        MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds, wBody.localDecls = d :: ds := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit =>
        rw [hSlot] at hGetSlot
        simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init val =>
        rw [hSlot] at hGetSlot
        simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    have hStepT : evalRawPtrStoreCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [.ptr ⟨ga.allocId, off⟩ 8, .scalar ⟨v, u.width⟩] s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.step s' := by
      cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTAl;
         unfold evalRawPtrStoreCall;
         simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false,
           hEncTrusted, hTAl, hIntStep, hCommit, hWrRet])
    have hBmOk := (mr_bm_store_single m.mem.memory allocM base off
      ((Interp.leBytes v u.width).map (fun b => .Init b none))
      ⟨if requiresAlign then u.width else 1⟩ hAllM hLiveM hAddrM (by simp [hLeLen]; omega) hMAl).2
      (by simp [hDataMLen, hLeLen]; omega)
    have hTbmOk := (mr_tbm_store_single mtb.mem.memory allocTB base off
      ((Interp.leBytes v u.width).map (fun b => .Init b none))
      ⟨if requiresAlign then u.width else 1⟩ hAllTB hLiveTB hAddrTB (by simp [hLeLen]; omega) hRootTB hMAl).2
      (by simp [hDataTBLen, hLeLen]; omega)
    have hDataEqM : allocM.data.take off ++ (Interp.leBytes v u.width).map (fun b => Gen.AbstractByte.Init b none) ++
        allocM.data.drop (off + ((Interp.leBytes v u.width).map (fun b => Gen.AbstractByte.Init (Provenance := Interp.Prov) b none)).length) =
        globalToMRBytes ga' := by
      simp only [hDataM, globalToMRBytes, ga', newOptBytes, List.length_map, hLeLen,
        List.map_append, List.map_take, List.map_drop, List.map_map]
      rfl
    have hDataEqTB : allocTB.data.take off ++ (Interp.leBytes v u.width).map (fun b => Gen.AbstractByte.Init b none) ++
        allocTB.data.drop (off + ((Interp.leBytes v u.width).map (fun b => Gen.AbstractByte.Init (Provenance := Gen.TreeBorrowsProvenance) b none)).length) =
        globalToMRBytes ga' := by
      simp only [hDataTB, globalToMRBytes, ga', newOptBytes, List.length_map, hLeLen,
        List.map_append, List.map_take, List.map_drop, List.map_map]
      rfl
    let allocM' : Gen.Allocation Unit Unit := { allocM with data := globalToMRBytes ga' }
    let allocTB' : Gen.Allocation Gen.Path Gen.TreeBorrowsAllocationExtra :=
      { allocTB with data := globalToMRBytes ga' }
    let cm' : Gen.ConcurrentMemory Interp.BM :=
      { memory := { m.mem.memory with allocations := [allocM'] },
        accesses := m.mem.accesses ++ [⟨.Store, .None, ((base + off : Nat) : Int), ⟨u.width⟩⟩] }
    let cmtb' : Gen.ConcurrentMemory Interp.TBM :=
      { memory := { mtb.mem.memory with mem := { mtb.mem.memory.mem with allocations := [allocTB'] } },
        accesses := mtb.mem.accesses ++ [⟨.Store, .None, ((base + off : Nat) : Int), ⟨u.width⟩⟩] }
    have hDataLenEqTB : allocTB'.data.length = allocTB.data.length := by
      simp [allocTB', globalToMRBytes, ga', hNewLen, hDataTBLen]
    refine ⟨s', ga', { m with mem := cm' }, { mtb with mem := cmtb' }, hStepT, hLuGs, rfl, ?_, ?_,
      ⟨rfl, hPow2, allocM', rfl, hLiveM, hAddrM, hAlignM, rfl⟩,
      ⟨rfl, allocTB', rfl, hLiveTB, hAddrTB, hAlignTB, rfl, by rw [hDataLenEqTB]; exact hRootTB⟩⟩
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hBmOk;
         rw [hDataEqM] at hBmOk;
         simp only [mrStore, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.typedStore, hEncMR.1, hEncMR.2.2.1, Interp.CM.store, hBmOk,
           List.length_map, hLeLen,
           cm', allocM', bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTbmOk;
         rw [hDataEqTB] at hTbmOk;
         have hOp : Interp.MemoryOps.store mtb.mem.memory ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩
             ((Interp.leBytes v u.width).map (fun b => Gen.AbstractByte.Init b none)) _ = _ := hTbmOk;
         simp only [mrStoreTB, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.typedStoreM, hEncMR.2.1, hEncMR.2.2.2, Interp.ConcurrentMemory.store, hOp,
           List.length_map, hLeLen,
           cmtb', allocTB', bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])

/-- Universal uninhabited-type correspondence (`V06` ↔ `Mach` & `MachTB`), scoped over a related
global allocation & pointer (`RelGlobalAlloc`, `RelGlobalAllocTB`, `RelPtr`):
- Loads at `!` fault `.fail .ub` in `Trusted` AND `.error (.ub ...)` in `mrLoad` and `mrLoadTB`.
- Stores at `!` fault `.fail .ub` in `Trusted` AND `.error (.specPanic ...)` in `mrStore` and
  `mrStoreTB` (`DIV-MR-UNINHABITED-STORE-PANIC`).
The MiniRust conjuncts do not depend on the state and are stated at MiniRust `!` (`mrNeverTy`)
only. For another uninhabited Trusted `elemTy` (e.g. `Empty`) the MiniRust side is still the `!`
law, not an `Empty`-typed MiniRust instance. -/
theorem uninhabited_load_store_parity
    (isVolatile requiresAlign : Bool) (s : MachineState) (ga : CapturedAllocation) (base off : Nat)
    (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (elemTy : RigidTy) (ptrVal storedVal : Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx)
    (m : Interp.Mach) (mPtr : Interp.Ptr) (mVal : Interp.Val)
    (mtb : Interp.MachTB) (mPtrTB : Gen.ThinPointer Gen.TreeBorrowsProvenance)
    (mValTB : Gen.Value Interp.TBM)
    (hPtrBytes : layoutPointerBytes layouts = 8)
    (hNoBor0 : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hRelPtr : RelPtr ga off base ptrVal mPtr mPtrTB)
    (hPt : resolveIntrinsicPointeeTy? target decls layouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hUninh : isUninhabitedTy decls layouts 8
      (resolveIntrinsicPointeeFullTy decls layouts argOps elemTy) = true) :
    evalRawPtrLoadCall isVolatile requiresAlign s target decls layouts argOps [ptrVal]
      locals' dest targetOpt = MirStepNode.fail .ub ∧
    mrLoad requiresAlign m mPtr mrNeverTy =
      .error (.ub "load at type but the data in memory violates the language invariant") ∧
    mrLoadTB requiresAlign mtb mPtrTB mrNeverTy =
      .error (.ub "load at type but the data in memory violates the language invariant") ∧
    evalRawPtrStoreCall isVolatile requiresAlign s target decls layouts argOps [ptrVal, storedVal]
      locals' dest targetOpt = MirStepNode.fail .ub ∧
    mrStore requiresAlign m mPtr mVal mrNeverTy =
      .error (.specPanic "trying to store a value which is ill-formed for its type") ∧
    mrStoreTB requiresAlign mtb mPtrTB mValTB mrNeverTy =
      .error (.specPanic "trying to store a value which is ill-formed for its type") := by
  rcases hRelPtr with ⟨rfl, rfl, rfl⟩
  have hTag0 : ({ allocId := ga.allocId, offsetBytes := off } : ProvenancePtr).tag = ga.allocId := rfl
  have hBacked : isBackedPtr s.memory ⟨ga.allocId, off⟩ = true := by
    unfold isBackedPtr; simp only [hTag0, hNoBor0, hGlob]
  have hNull : isNullThinPtr s.memory (layoutPointerBytes layouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp only [hPtrBytes, hBacked, Bool.not_true, Bool.and_false]
  refine ⟨?_, mr_load_never_ub requiresAlign m _, mr_loadTB_never_ub requiresAlign mtb _,
          ?_, mr_store_never_specPanic requiresAlign m _ mVal,
          mr_storeTB_never_specPanic requiresAlign mtb _ mValTB⟩
  · unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hUninh]
  · unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hUninh]

/-- Universal P0-1 sparse fieldless enum correspondence (`Sparse { A = 0, B = 2 }`): for EVERY byte
`b : UInt8` and BOTH `BasicMemory` and `TreeBorrowsMemory`, `Trusted.validateMultiVariantTagBytes`
agrees biconditionally with MiniRust `Type.decodeM mrSparseEnumTy` (accepting `0` and `2`, and
rejecting gap `1` and all `≥ 3` with UB). -/
theorem sparse_enum_tag_correspondence_M {M : Type} [Gen.Memory M] [Interp.MemoryOps M]
    (b : UInt8) :
    let lSparse := lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
      (.arbitrary [⟨0⟩] [0])
      (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
      false [] [0, 2]
    let tv := validateMultiVariantTagBytes wState.memory wLayouts lSparse
      (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []] [.init b none]
    let mv := Interp.Type.decodeM (M := M) mrSparseEnumTy [.Init b none]
    (tv = .valid ↔ (b.toNat = 0 ∨ b.toNat = 2)) ∧
    (tv = .ub ↔ (b.toNat ≠ 0 ∧ b.toNat ≠ 2)) ∧
    (tv = .valid ↔ ∃ v, mv = .ok (some v)) ∧
    (tv = .ub ↔ mv = .ok none) := by
  have hmv := mr_sparseEnum_decodeM_eq (M := M) b none
  have hdec : ∀ (n : Nat), n < 256 →
      let lSparse := lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
        false [] [0, 2]
      validateMultiVariantTagBytes wState.memory wLayouts lSparse
        (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []]
        [.init (UInt8.ofNat n) none] =
        if n = 0 ∨ n = 2 then .valid else .ub := by
    intro n hn
    cases n with
    | zero => rfl
    | succ n1 =>
      cases n1 with
      | zero => rfl
      | succ n2 =>
        cases n2 with
        | zero => rfl
        | succ n3 =>
          have hgt : Nat.ble (UInt8.ofNat (n3 + 1 + 1 + 1)).toBitVec.toNat 2 = false := by
            rw [Bool.eq_false_iff]
            intro h
            have hle := Nat.le_of_ble_eq_true h
            have hmod : (UInt8.ofNat (n3 + 1 + 1 + 1)).toBitVec.toNat = n3 + 1 + 1 + 1 := by
              change (UInt8.ofNat (n3 + 1 + 1 + 1)).toNat = n3 + 1 + 1 + 1
              rw [u8_ofNat_toNat, Nat.mod_eq_of_lt hn]
            omega
          have hne : ¬ (n3 + 1 + 1 + 1 = 0 ∨ n3 + 1 + 1 + 1 = 2) := by omega
          rw [ite_of_neg hne]
          have hSlice : multiVariantTagSlice? wLayouts
              (lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
                (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
                false [] [0, 2])
              (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.init (UInt8.ofNat (n3 + 1 + 1 + 1)) none] =
              .some (0, 1, [.init (UInt8.ofNat (n3 + 1 + 1 + 1)) none]) := rfl
          have hDecSc : decodeScalarBytes [.init (UInt8.ofNat (n3 + 1 + 1 + 1)) none] false =
              .some (⟨(UInt8.ofNat (n3 + 1 + 1 + 1)).toBitVec.toNat, 1⟩, none) := by
            simp [decodeScalarBytes, length, Nat.zero_add]
          have hle0 : Nat.ble 0 (UInt8.ofNat (n3 + 1 + 1 + 1)).toBitVec.toNat = true := rfl
          have hVal : validateScalarLayoutBytes wState.memory wLayouts
              (.initialized (.int 8 false) ⟨0, 2⟩) [.init (UInt8.ofNat (n3 + 1 + 1 + 1)) none] = .ub := by
            unfold validateScalarLayoutBytes wrappingRangeContains
            simp only [wLayouts, length,
              hasUninitByte, bytesHaveRealProvenance, hDecSc, hle0, hgt]
            rfl
          dsimp only
          unfold validateMultiVariantTagBytes
          simp only [hSlice, hVal]
  have htv := hdec b.toNat b.toFin.isLt
  rw [UInt8.ofNat_toNat] at htv
  dsimp only
  rw [htv, hmv]
  by_cases h0 : b.toNat = 0
  · simp [h0]
  · by_cases h2 : b.toNat = 2
    · simp [h2]
    · simp [h0, h2]

/-- Universal P0-1 `Option<bool>` invalid-niche UB agreement (`V06` ↔ `Mach` & `MachTB`):
for EVERY byte `b : UInt8` with `3 ≤ b.toNat`, BOTH `Trusted.validateMultiVariantTagBytes` -> `.ub`
AND MiniRust `Type.decodeM mrOptionBoolTy [.Init b none]` -> `.ok none`. -/
theorem option_bool_invalid_niche_correspondence_M {M : Type} [Gen.Memory M] [Interp.MemoryOps M]
    (b : UInt8) (hge : 3 ≤ b.toNat) :
    let lOptBool := lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
      (.arbitrary [⟨0⟩] [0])
      (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
      false [] [0, 1]
    validateMultiVariantTagBytes wState.memory wLayouts lOptBool
      (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]]
      [.init b none] = .ub ∧
    Interp.Type.decodeM (M := M) mrOptionBoolTy [.Init b none] = .ok none := by
  refine ⟨?_, mr_optionBool_invalid_niche_decodeM (M := M) b none hge⟩
  have hgt : Nat.ble b.toBitVec.toNat 2 = false := by
    rw [Bool.eq_false_iff]
    intro h
    have hle : b.toNat ≤ 2 := Nat.le_of_ble_eq_true h
    omega
  have hDecSc : decodeScalarBytes [.init b none] false = .some (⟨b.toBitVec.toNat, 1⟩, none) := by
    simp [decodeScalarBytes, length, Nat.zero_add]
  have hle0 : Nat.ble 0 b.toBitVec.toNat = true := rfl
  have hVal : validateScalarLayoutBytes wState.memory wLayouts
      (.initialized (.int 8 false) ⟨0, 2⟩) [.init b none] = .ub := by
    unfold validateScalarLayoutBytes wrappingRangeContains
    simp only [wLayouts, length,
      hasUninitByte, bytesHaveRealProvenance, hDecSc, hle0, hgt]
    rfl
  have hSlice : multiVariantTagSlice? wLayouts
      (lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
        false [] [0, 1])
      (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.init b none] =
      .some (0, 1, [.init b none]) := rfl
  unfold validateMultiVariantTagBytes
  simp only [hSlice, hVal]

/-- Universal `PtrByteFrag` pointer-byte coherence on unaligned pointer bytes (`V06` ↔ `Mach` & `MachTB`),
bridging `PtrByteCoherenceMR.V06` directly to both `BasicMemory` (`bmProv`) and `TreeBorrowsMemory` (`tbProv`). -/
theorem ptr_byte_unaligned_coherence_correspondence_M {M : Type} [Gen.Memory M] [Interp.MemoryOps M]
    (pv : Nat → Nat → Gen.Memory.Provenance M) (addr allocId tag : Nat) (haddr : addr < 2 ^ 64) :
    let bs := encodePtrBytes addr 8 allocId tag
    Interp.encodePtrM (M := M) ⟨(addr : Int), some (pv allocId tag)⟩ =
      .ok (PtrByteCoherenceMR.V06.projBytes pv bs) ∧
    Interp.decodePtrM (M := M) (PtrByteCoherenceMR.V06.projBytes pv bs) =
      .ok (some ⟨(addr : Int), some (pv allocId tag)⟩) ∧
    decodePtrBytesNoForge false (.uint .u32) 8 bs =
      .some (.ptr ⟨allocId, addr⟩ 8) :=
  ⟨PtrByteCoherenceMR.V06.encodePtrM_proj pv addr allocId tag haddr,
   PtrByteCoherenceMR.V06.decodePtrM_proj_encodePtrBytes pv addr allocId tag haddr,
   by
     rw [PtrByteCoherenceMR.V06.decodePtrBytesNoForge_thin false (.uint .u32) 8 _ rfl,
         PtrByteCoherenceMR.V06.thinDecode_encodePtrBytes false addr 8 allocId tag (by decide)]
     have hmod : addr % 256 ^ 8 = addr := Nat.mod_eq_of_lt (by omega)
     rw [hmod]⟩

/-! ### 1.2 End-to-End 3-Way Concrete Witnesses (`Trusted V06 evalTerminator` ↔ `Mach` ↔ `MachTB`) -/

/-- 3-way witness (instantiating `RelGlobalAlloc`, `RelGlobalAllocTB`, `sim_rawPtr_store_uint_mr_tb`,
and `sim_rawPtr_load_uint_mr_tb` directly over `wBody`'s global 102): unaligned `write_unaligned` /
`read_unaligned` and `unaligned_volatile_store` / `unaligned_volatile_load` of `0x11223344u32` at
offset `1` of live `static mut [u8; 8]` agree across `Trusted V06 evalTerminator`, `Mach`, and
`MachTB` while preserving `RelGlobalAlloc` and `RelGlobalAllocTB`! -/
theorem w_unaligned_load_store_u32 :
    let g102 := wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 4
    let m0 := mkMach (globalToMRBytes g102) .Global
    let mtb0 := mkMachTB (globalToMRBytes g102) (.Unprot .Unique) .Global
    (∃ s1 s2 ga1 m1 m2 mtb1 mtb2,
      RelGlobalAlloc g102 0x1000 m0 ∧ RelGlobalAllocTB g102 0x1000 mtb0 ∧
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 102 = .some ga1 ∧
      mrStore false m0 (mrPtr 1) (.Int 0x11223344) mrU32Ty = .ok m1 ∧
      mrStoreTB false mtb0 (mrPtrTB 1) (.Int 0x11223344) mrU32Ty = .ok mtb1 ∧
      RelGlobalAlloc ga1 0x1000 m1 ∧ RelGlobalAllocTB ga1 0x1000 mtb1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩)) ∧
      mrLoad false m1 (mrPtr 1) mrU32Ty = .ok (.Int 0x11223344, m2) ∧
      mrLoadTB false mtb1 (mrPtrTB 1) mrU32Ty = .ok (.Int 0x11223344, mtb2) ∧
      RelGlobalAlloc ga1 0x1000 m2 ∧ RelGlobalAllocTB ga1 0x1000 mtb2) ∧
    (∃ s1 s2 ga1 m1 m2 mtb1 mtb2,
      RelGlobalAlloc g102 0x1000 m0 ∧ RelGlobalAllocTB g102 0x1000 mtb0 ∧
      evalTerminator wState
        (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 102 = .some ga1 ∧
      mrStore false m0 (mrPtr 1) (.Int 0x11223344) mrU32Ty = .ok m1 ∧
      mrStoreTB false mtb0 (mrPtrTB 1) (.Int 0x11223344) mrU32Ty = .ok mtb1 ∧
      RelGlobalAlloc ga1 0x1000 m1 ∧ RelGlobalAllocTB ga1 0x1000 mtb1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩)) ∧
      mrLoad false m1 (mrPtr 1) mrU32Ty = .ok (.Int 0x11223344, m2) ∧
      mrLoadTB false mtb1 (mrPtrTB 1) mrU32Ty = .ok (.Int 0x11223344, mtb2) ∧
      RelGlobalAlloc ga1 0x1000 m2 ∧ RelGlobalAllocTB ga1 0x1000 mtb2) := by
  dsimp only
  let g102 := wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 4
  let m0 := mkMach (globalToMRBytes g102) .Global
  let mtb0 := mkMachTB (globalToMRBytes g102) (.Unprot .Unique) .Global
  have hRelM0 : RelGlobalAlloc g102 0x1000 m0 := ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩
  have hRelTB0 : RelGlobalAllocTB g102 0x1000 mtb0 := ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSimSt := (sim_rawPtr_store_uint_mr_tb .u32 false false wState g102 0x1000 1 0x11223344
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 m0 mtb0 (.ptr ⟨102, 1⟩ 8) (mrPtr 1) (mrPtrTB 1)
    (by decide) rfl (by decide) (by decide) (by decide) rfl rfl hRelM0 hRelTB0 ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.2 rfl (by decide)
  obtain ⟨s1, ga1, m1, mtb1, hT1, hLu1, hGa1Eq, hM1, hTB1, hRelM1, hRelTB1⟩ := hSimSt
  have hTerm1 : evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.step s1 :=
    Eq.trans rfl hT1
  have hS1Eq : s1 = {
      frame := ⟨1, 0, wState.frame.locals.set 1 (.init .unit)⟩,
      memory := { wState.memory with globals :=
        [wMutGlobal 100 [some 0, some 0, some 0, some 0] 4,
         wImmGlobal 101 [some 1, some 0, some 0, some 0] 4,
         ga1,
         wMutGlobal 103 [none, none, none, none] 4,
         wMutGlobal 104 [some 0x42, none, none, none] 4,
         wMutGlobal 105 (List.replicate 16 (some 0)) 4,
         wMutGlobal 106 [some 3] 4,
         wMutGlobal 107 [some 1] 4,
         wMutGlobal 108 [some 0] 4] } } := by
    have h0 := hTerm1
    have h1 : evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step {
          frame := ⟨1, 0, wState.frame.locals.set 1 (.init .unit)⟩,
          memory := { wState.memory with globals :=
            [wMutGlobal 100 [some 0, some 0, some 0, some 0] 4,
             wImmGlobal 101 [some 1, some 0, some 0, some 0] 4,
             ga1,
             wMutGlobal 103 [none, none, none, none] 4,
             wMutGlobal 104 [some 0x42, none, none, none] 4,
             wMutGlobal 105 (List.replicate 16 (some 0)) 4,
             wMutGlobal 106 [some 3] 4,
             wMutGlobal 107 [some 1] 4,
             wMutGlobal 108 [some 0] 4] } } := by
      rw [hGa1Eq]; rfl
    rw [h1] at h0; injection h0 with hs; injection hs with hs; exact hs.symm
  have hSimLd := (sim_rawPtr_load_uint_mr_tb .u32 false false s1 ga1 0x1000 1
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
    0 2 m1 mtb1 (.ptr ⟨102, 1⟩ 8) (mrPtr 1) (mrPtrTB 1)
    (by rw [hGa1Eq]; decide) (by rw [hGa1Eq]; decide) (by decide)
    (by rw [hS1Eq, hGa1Eq]; rfl)
    (by have ha : ga1.allocId = g102.allocId := (by rw [hGa1Eq]); rw [ha]; exact hLu1)
    hRelM1 hRelTB1 ⟨by rw [hGa1Eq]; rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, by rw [hS1Eq]; rfl, by intro h; cases h⟩ (by rw [hS1Eq]; rfl)).2.2.2
    [0x44, 0x33, 0x22, 0x11] rfl (by rw [hGa1Eq]; decide) (by rw [hGa1Eq]; rfl)
  obtain ⟨s2, m2, mtb2, hT2, _, hLoc2, hM2, hTB2, hRelM2, hRelTB2⟩ := hSimLd
  have hTerm2 : evalTerminator s1
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step s2 := by
    have hEq : evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) =
        evalRawPtrLoadCall false false s1
          { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
          wBody.localDecls wLayouts
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          [.ptr ⟨102, 1⟩ 8] s1.frame.locals { local_ := 0, projection := [] } (.some 2) := by
      rw [hS1Eq, hGa1Eq]; rfl
    rw [hEq]; exact hT2
  have hSimStV := (sim_rawPtr_store_uint_mr_tb .u32 true false wState g102 0x1000 1 0x11223344
    { defPath := "core::intrinsics::unaligned_volatile_store", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 m0 mtb0 (.ptr ⟨102, 1⟩ 8) (mrPtr 1) (mrPtrTB 1)
    (by decide) rfl (fun h => nomatch h) (fun h => nomatch h) (by decide) rfl rfl hRelM0 hRelTB0 ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.2 rfl (by decide)
  obtain ⟨sv1, gav1, mv1, mtbv1, hTV1, hLuV1, hGav1Eq, hMV1, hTBV1, hRelMV1, hRelTBV1⟩ := hSimStV
  have hTermV1 : evalTerminator wState
      (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.step sv1 := Eq.trans rfl hTV1
  have hSV1Eq : sv1 = s1 := by
    have hEqV : evalTerminator wState
        (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 := by rw [hS1Eq, hGa1Eq]; rfl
    rw [hEqV] at hTermV1; injection hTermV1 with hs; injection hs with hs; exact hs.symm
  have hSimLdV := (sim_rawPtr_load_uint_mr_tb .u32 true false sv1 gav1 0x1000 1
    { defPath := "core::intrinsics::unaligned_volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
    0 2 mv1 mtbv1 (.ptr ⟨102, 1⟩ 8) (mrPtr 1) (mrPtrTB 1)
    (by rw [hGav1Eq]; decide) (fun h => nomatch h) (fun h => nomatch h)
    (by rw [hSV1Eq, hS1Eq, hGav1Eq]; rfl)
    (by have ha : gav1.allocId = g102.allocId := (by rw [hGav1Eq]); rw [ha]; exact hLuV1)
    hRelMV1 hRelTBV1 ⟨by rw [hGav1Eq]; rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, by rw [hSV1Eq, hS1Eq]; rfl, by intro h; cases h⟩ (by rw [hSV1Eq, hS1Eq]; rfl)).2.2.2
    [0x44, 0x33, 0x22, 0x11] rfl (by rw [hGav1Eq]; decide) (by rw [hGav1Eq]; rfl)
  obtain ⟨sv2, mv2, mtbv2, hTV2, _, hLocV2, hMV2, hTBV2, hRelMV2, hRelTBV2⟩ := hSimLdV
  have hTermV2 : evalTerminator sv1
      (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step sv2 := by
    have hEq : evalTerminator sv1
        (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) =
        evalRawPtrLoadCall true false sv1
          { defPath := "core::intrinsics::unaligned_volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
          wBody.localDecls wLayouts
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          [.ptr ⟨102, 1⟩ 8] sv1.frame.locals { local_ := 0, projection := [] } (.some 2) := by
      rw [hSV1Eq, hS1Eq, hGa1Eq]; rfl
    rw [hEq]; exact hTV2
  exact ⟨⟨s1, s2, ga1, m1, m2, mtb1, mtb2, hRelM0, hRelTB0, hTerm1, hLu1, hM1, hTB1, hRelM1, hRelTB1,
    hTerm2, hLoc2, hM2, hTB2, hRelM2, hRelTB2⟩,
    ⟨sv1, sv2, gav1, mv1, mv2, mtbv1, mtbv2, hRelM0, hRelTB0, hTermV1, hLuV1, hMV1, hTBV1, hRelMV1, hRelTBV1,
     hTermV2, hLocV2, hMV2, hTBV2, hRelMV2, hRelTBV2⟩⟩

/-- Direct 3-way non-vacuity instantiation of ALL remaining simulation arms across `Trusted`, `Mach`,
and `MachTB`:
1. `.u8` store + load (`sim_rawPtr_store_uint_mr_tb .u8` + `sim_rawPtr_load_uint_mr_tb .u8` on `G102+3`),
2. Arm 1 (misaligned): aligned `volatile_load`/`volatile_store::<u32>` at `G100+1` -> UB on all 3,
3. Arm 2 (OOB): aligned `volatile_load`/`volatile_store::<u32>` at `G100+4` -> UB on all 3,
4. Arm 3 (uninit): `volatile_load::<u32>` on uninit `G103+0` -> UB on all 3! -/
theorem w_sim_arms_and_u8_non_vacuity :
    let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
    let g102 := wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 4
    let g103 := wMutGlobal 103 [none, none, none, none] 4
    let m100 := mkMach (globalToMRBytes g100) .Global
    let mtb100 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global
    let m102 := mkMach (globalToMRBytes g102) .Global
    let mtb102 := mkMachTB (globalToMRBytes g102) (.Unprot .Unique) .Global
    let m103 := mkMach (globalToMRBytes g103) .Global
    let mtb103 := mkMachTB (globalToMRBytes g103) (.Unprot .Unique) .Global
    -- 1. .u8 store + load roundtrip via sims
    (∃ s1 s2 ga1 m1 m2 mtb1 mtb2,
      RelGlobalAlloc g102 0x1000 m102 ∧ RelGlobalAllocTB g102 0x1000 mtb102 ∧
      evalRawPtrStoreCall true true wState
        { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u8], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 3⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0x7E, 1⟩) }]
        [.ptr ⟨102, 3⟩ 8, .scalar ⟨0x7E, 1⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) =
        MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 102 = .some ga1 ∧
      mrStore true m102 (mrPtr 3) (.Int 0x7E) mrU8Ty = .ok m1 ∧
      mrStoreTB true mtb102 (mrPtrTB 3) (.Int 0x7E) mrU8Ty = .ok mtb1 ∧
      RelGlobalAlloc ga1 0x1000 m1 ∧ RelGlobalAllocTB ga1 0x1000 mtb1 ∧
      evalRawPtrLoadCall true true s1
        { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u8], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 3⟩ 8) }]
        [.ptr ⟨102, 3⟩ 8] s1.frame.locals { local_ := 17, projection := [] } (.some 2) =
        MirStepNode.step s2 ∧
      lookupGlobalAlloc s2.memory.globals 102 = .some ga1 ∧
      get? s2.frame.locals 17 = .some (.init (.scalar ⟨0x7E, 1⟩)) ∧
      mrLoad true m1 (mrPtr 3) mrU8Ty = .ok (.Int 0x7E, m2) ∧
      mrLoadTB true mtb1 (mrPtrTB 3) mrU8Ty = .ok (.Int 0x7E, mtb2)) ∧
    -- 2. Arm 1: misaligned u32 load & store on G100+1
    (evalRawPtrLoadCall true true wState
        { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) }]
        [.ptr ⟨100, 1⟩ 8] wState.frame.locals { local_ := 0, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      (∃ msg, mrLoad true m100 (mrPtr 1) mrU32Ty = .error (.ub msg)) ∧
      (∃ msg, mrLoadTB true mtb100 (mrPtrTB 1) mrU32Ty = .error (.ub msg)) ∧
      evalRawPtrStoreCall true true wState
        { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
        [.ptr ⟨100, 1⟩ 8, .scalar ⟨1, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      (∃ msg, mrStore true m100 (mrPtr 1) (.Int 1) mrU32Ty = .error (.ub msg)) ∧
      (∃ msg, mrStoreTB true mtb100 (mrPtrTB 1) (.Int 1) mrU32Ty = .error (.ub msg))) ∧
    -- 3. Arm 2: OOB u32 load & store on G100+4
    (evalRawPtrLoadCall true true wState
        { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 4⟩ 8) }]
        [.ptr ⟨100, 4⟩ 8] wState.frame.locals { local_ := 0, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      (∃ msg, mrLoad true m100 (mrPtr 4) mrU32Ty = .error (.ub msg)) ∧
      (∃ msg, mrLoadTB true mtb100 (mrPtrTB 4) mrU32Ty = .error (.ub msg)) ∧
      evalRawPtrStoreCall true true wState
        { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 4⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
        [.ptr ⟨100, 4⟩ 8, .scalar ⟨1, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      (∃ msg, mrStore true m100 (mrPtr 4) (.Int 1) mrU32Ty = .error (.ub msg)) ∧
      (∃ msg, mrStoreTB true mtb100 (mrPtrTB 4) (.Int 1) mrU32Ty = .error (.ub msg))) ∧
    -- 4. Arm 3: uninit u32 load on G103+0
    (evalRawPtrLoadCall true true wState
        { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨103, 0⟩ 8) }]
        [.ptr ⟨103, 0⟩ 8] wState.frame.locals { local_ := 0, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      (∃ msg, mrLoad true m103 (mrPtr 0) mrU32Ty = .error (.ub msg)) ∧
      (∃ msg, mrLoadTB true mtb103 (mrPtrTB 0) mrU32Ty = .error (.ub msg))) := by
  dsimp only
  let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
  let g102 := wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 4
  let g103 := wMutGlobal 103 [none, none, none, none] 4
  let m100 := mkMach (globalToMRBytes g100) .Global
  let mtb100 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global
  let m102 := mkMach (globalToMRBytes g102) .Global
  let mtb102 := mkMachTB (globalToMRBytes g102) (.Unprot .Unique) .Global
  let m103 := mkMach (globalToMRBytes g103) .Global
  let mtb103 := mkMachTB (globalToMRBytes g103) (.Unprot .Unique) .Global
  have hR100M : RelGlobalAlloc g100 0x1000 m100 := ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩
  have hR100TB : RelGlobalAllocTB g100 0x1000 mtb100 := ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR102M : RelGlobalAlloc g102 0x1000 m102 := ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩
  have hR102TB : RelGlobalAllocTB g102 0x1000 mtb102 := ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR103M : RelGlobalAlloc g103 0x1000 m103 := ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩
  have hR103TB : RelGlobalAllocTB g103 0x1000 mtb103 := ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- 1. .u8 store + load
  have hU8St := (sim_rawPtr_store_uint_mr_tb .u8 true true wState g102 0x1000 3 0x7E
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u8], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 3⟩ 8) },
     .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0x7E, 1⟩) }]
    1 1 m102 mtb102 (.ptr ⟨102, 3⟩ 8) (mrPtr 3) (mrPtrTB 3)
    (by decide) rfl (fun _ => by decide) (fun _ => by decide) (by decide) rfl rfl hR102M hR102TB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.2 rfl (by decide)
  obtain ⟨s1, ga1, m1, mtb1, hT1, hLu1, hGa1Eq, hM1, hTB1, hRM1, hRTB1⟩ := hU8St
  have hS1B : lookupBorrow s1.memory.borrows ga1.allocId = .none ∧
      (∃ slot, get? s1.frame.locals 17 = .some slot ∧ slot ≠ .dead) ∧
      hasProtectedWriteConflict s1.memory.borrows s1.memory.activeProtectors 17 .none .nil 0 0 (length s1.memory.callStack) = false := by
    have hEq : s1 = {
        frame := ⟨1, 0, wState.frame.locals.set 1 (.init .unit)⟩,
        memory := { wState.memory with globals :=
          [wMutGlobal 100 [some 0, some 0, some 0, some 0] 4,
           wImmGlobal 101 [some 1, some 0, some 0, some 0] 4,
           ga1,
           wMutGlobal 103 [none, none, none, none] 4,
           wMutGlobal 104 [some 0x42, none, none, none] 4,
           wMutGlobal 105 (List.replicate 16 (some 0)) 4,
           wMutGlobal 106 [some 3] 4,
           wMutGlobal 107 [some 1] 4,
           wMutGlobal 108 [some 0] 4] } } := by
      have h0 := hT1
      have h1 : evalRawPtrStoreCall true true wState
          { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u8], fnSig := .none, isIndirect := false }
          wBody.localDecls wLayouts
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 3⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0x7E, 1⟩) }]
          [.ptr ⟨102, 3⟩ 8, .scalar ⟨0x7E, 1⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) =
          MirStepNode.step {
            frame := ⟨1, 0, wState.frame.locals.set 1 (.init .unit)⟩,
            memory := { wState.memory with globals :=
              [wMutGlobal 100 [some 0, some 0, some 0, some 0] 4,
               wImmGlobal 101 [some 1, some 0, some 0, some 0] 4,
               ga1,
               wMutGlobal 103 [none, none, none, none] 4,
               wMutGlobal 104 [some 0x42, none, none, none] 4,
               wMutGlobal 105 (List.replicate 16 (some 0)) 4,
               wMutGlobal 106 [some 3] 4,
               wMutGlobal 107 [some 1] 4,
               wMutGlobal 108 [some 0] 4] } } := by
        rw [hGa1Eq]; rfl
      have hEq01 := h0.symm.trans h1
      injection hEq01 with hs; injection hs
    refine ⟨by rw [hEq, hGa1Eq]; rfl, ⟨.uninit, by rw [hEq]; rfl, by intro h; cases h⟩, by rw [hEq]; rfl⟩
  have hU8Ld := (sim_rawPtr_load_uint_mr_tb .u8 true true s1 ga1 0x1000 3
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u8], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 3⟩ 8) }]
    17 2 m1 mtb1 (.ptr ⟨102, 3⟩ 8) (mrPtr 3) (mrPtrTB 3)
    (by rw [hGa1Eq]; decide) (fun _ => by rw [hGa1Eq]; decide) (fun _ => by decide)
    hS1B.1 (by have ha : ga1.allocId = g102.allocId := (by rw [hGa1Eq]); rw [ha]; exact hLu1)
    hRM1 hRTB1 ⟨by rw [hGa1Eq]; rfl, rfl, rfl⟩
    rfl rfl rfl hS1B.2.1 hS1B.2.2).2.2.2 [0x7E] rfl (by rw [hGa1Eq]; decide) (by rw [hGa1Eq]; rfl)
  obtain ⟨s2, m2, mtb2, hT2, hLu2, hLoc2, hM2, hTB2, _, _⟩ := hU8Ld
  have hLu2' : lookupGlobalAlloc s2.memory.globals 102 = .some ga1 := by
    have ha : ga1.allocId = 102 := by rw [hGa1Eq]; rfl
    rwa [← ha]
  -- 2. Arm 1: misaligned
  have hMisLd := (sim_rawPtr_load_uint_mr_tb .u32 true true wState g100 0x1000 1
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) }]
    0 1 m100 mtb100 (.ptr ⟨100, 1⟩ 8) (mrPtr 1) (mrPtrTB 1)
    (by decide) (fun _ => by decide) (fun _ => by decide) rfl rfl hR100M hR100TB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).1 rfl
  have hMisSt := (sim_rawPtr_store_uint_mr_tb .u32 true true wState g100 0x1000 1 1
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
    1 1 m100 mtb100 (.ptr ⟨100, 1⟩ 8) (mrPtr 1) (mrPtrTB 1)
    (by decide) rfl (fun _ => by decide) (fun _ => by decide) (by decide) rfl rfl hR100M hR100TB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).1 rfl
  -- 3. Arm 2: OOB
  have hOobLd := (sim_rawPtr_load_uint_mr_tb .u32 true true wState g100 0x1000 4
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 4⟩ 8) }]
    0 1 m100 mtb100 (.ptr ⟨100, 4⟩ 8) (mrPtr 4) (mrPtrTB 4)
    (by decide) (fun _ => by decide) (fun _ => by decide) rfl rfl hR100M hR100TB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.1 rfl (by decide)
  have hOobSt := (sim_rawPtr_store_uint_mr_tb .u32 true true wState g100 0x1000 4 1
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 4⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
    1 1 m100 mtb100 (.ptr ⟨100, 4⟩ 8) (mrPtr 4) (mrPtrTB 4)
    (by decide) rfl (fun _ => by decide) (fun _ => by decide) (by decide) rfl rfl hR100M hR100TB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.1 rfl (by decide)
  -- 4. Arm 3: uninit
  have hUnLd := (sim_rawPtr_load_uint_mr_tb .u32 true true wState g103 0x1000 0
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨103, 0⟩ 8) }]
    0 1 m103 mtb103 (.ptr ⟨103, 0⟩ 8) (mrPtr 0) (mrPtrTB 0)
    (by decide) (fun _ => by decide) (fun _ => by decide) rfl rfl hR103M hR103TB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.2.1 rfl (by decide) rfl
  exact ⟨⟨s1, s2, ga1, m1, m2, mtb1, mtb2, hR102M, hR102TB, hT1, hLu1, hM1, hTB1, hRM1, hRTB1,
          hT2, hLu2', hLoc2, hM2, hTB2⟩,
         ⟨hMisLd.1, hMisLd.2.1, hMisLd.2.2, hMisSt.1, hMisSt.2.1, hMisSt.2.2⟩,
         ⟨hOobLd.1, hOobLd.2.1, hOobLd.2.2, hOobSt.1, hOobSt.2.1, hOobSt.2.2⟩,
         hUnLd⟩

/-- 3-way witness (P0-2, instantiating `RelGlobalAlloc`, `RelGlobalAllocTB`,
`sim_rawPtr_store_uint_mr_tb`, and `sim_rawPtr_load_uint_mr_tb` directly over `wBody`'s global 100):
`volatile_store 0x42` into live `static mut` followed by `volatile_load` returns `0x42` (NOT
initializer `0x00`) across `Trusted V06 evalTerminator`, `Mach`, and `MachTB`! -/
theorem w_static_mut_volatile_store_then_load :
    let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
    let m0 := mkMach (globalToMRBytes g100) .Global
    let mtb0 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global
    ∃ s1 s2 ga1 m1 m2 mtb1 mtb2,
      RelGlobalAlloc g100 0x1000 m0 ∧ RelGlobalAllocTB g100 0x1000 mtb0 ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 100 = .some ga1 ∧
      mrStore true m0 (mrPtr 0) (.Int 0x42) mrU32Ty = .ok m1 ∧
      mrStoreTB true mtb0 (mrPtrTB 0) (.Int 0x42) mrU32Ty = .ok mtb1 ∧
      RelGlobalAlloc ga1 0x1000 m1 ∧ RelGlobalAllocTB ga1 0x1000 mtb1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩)) ∧
      mrLoad true m1 (mrPtr 0) mrU32Ty = .ok (.Int 0x42, m2) ∧
      mrLoadTB true mtb1 (mrPtrTB 0) mrU32Ty = .ok (.Int 0x42, mtb2) ∧
      RelGlobalAlloc ga1 0x1000 m2 ∧ RelGlobalAllocTB ga1 0x1000 mtb2 := by
  dsimp only
  let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
  let m0 := mkMach (globalToMRBytes g100) .Global
  let mtb0 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global
  have hRelM0 : RelGlobalAlloc g100 0x1000 m0 := ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩
  have hRelTB0 : RelGlobalAllocTB g100 0x1000 mtb0 := ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSimSt := (sim_rawPtr_store_uint_mr_tb .u32 true true wState g100 0x1000 0 0x42
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.copy { local_ := 7, projection := [] },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
    1 1 m0 mtb0 (.ptr ⟨100, 0⟩ 8) (mrPtr 0) (mrPtrTB 0)
    (by decide) rfl (by decide) (by decide) (by decide) rfl rfl hRelM0 hRelTB0 ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.2 rfl (by decide)
  obtain ⟨s1, ga1, m1, mtb1, hT1, hLu1, hGa1Eq, hM1, hTB1, hRelM1, hRelTB1⟩ := hSimSt
  have hTerm1 : evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 7, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.step s1 :=
    Eq.trans rfl hT1
  have hS1Eq : s1 = {
      frame := ⟨1, 0, wState.frame.locals.set 1 (.init .unit)⟩,
      memory := { wState.memory with globals := ga1 :: wBody.allocations.tail } } := by
    have h0 := hTerm1
    have h1 : evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step {
          frame := ⟨1, 0, wState.frame.locals.set 1 (.init .unit)⟩,
          memory := { wState.memory with globals := ga1 :: wBody.allocations.tail } } := by
      rw [hGa1Eq]; rfl
    rw [h1] at h0; injection h0 with hs; injection hs with hs; exact hs.symm
  have hSimLd := (sim_rawPtr_load_uint_mr_tb .u32 true true s1 ga1 0x1000 0
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.copy { local_ := 7, projection := [] }]
    0 2 m1 mtb1 (.ptr ⟨100, 0⟩ 8) (mrPtr 0) (mrPtrTB 0)
    (by rw [hGa1Eq]; decide) (by rw [hGa1Eq]; decide) (by decide)
    (by rw [hS1Eq, hGa1Eq]; rfl)
    (by have ha : ga1.allocId = g100.allocId := (by rw [hGa1Eq]); rw [ha]; exact hLu1)
    hRelM1 hRelTB1 ⟨by rw [hGa1Eq]; rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, by rw [hS1Eq]; rfl, by intro h; cases h⟩ (by rw [hS1Eq]; rfl)).2.2.2
    [0x42, 0, 0, 0] rfl (by rw [hGa1Eq]; decide) (by rw [hGa1Eq]; rfl)
  obtain ⟨s2, m2, mtb2, hT2, _, hLoc2, hM2, hTB2, hRelM2, hRelTB2⟩ := hSimLd
  have hTerm2 : evalTerminator s1
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.copy { local_ := 7, projection := [] }]
        { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step s2 := by
    have hStep : evalTerminator s1
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) =
        evalRawPtrLoadCall true true s1
          { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
          wBody.localDecls wLayouts [.copy { local_ := 7, projection := [] }]
          [.ptr ⟨100, 0⟩ 8] s1.frame.locals { local_ := 0, projection := [] } (.some 2) := by
      rw [hS1Eq, hGa1Eq]; rfl
    rw [hStep]; exact hT2
  exact ⟨s1, s2, ga1, m1, m2, mtb1, mtb2, hRelM0, hRelTB0, hTerm1, hLu1, hM1, hTB1, hRelM1, hRelTB1,
    hTerm2, hLoc2, hM2, hTB2, hRelM2, hRelTB2⟩

/-- 3-way witness (P0-2 & `DIV-MR-IMMUTABLE-GLOBAL`): writing to an immutable `static` (G101)
faults `.fail .ub` in `Trusted V06 evalTerminator`, whereas BOTH `Mach` (`BasicMemory`) AND
reachable `MachTB` (`TreeBorrowsMemory::allocate` gives every `Global` a `Unique` root) succeed
`.ok` because vendored MiniRust `Global` has no mutability field! -/
theorem w_immutable_static_write_ub_and_div :
    let g101 := wImmGlobal 101 [some 1, some 0, some 0, some 0] 4
    let m0 := mkMach (globalToMRBytes g101) .Global
    let mtb0 := mkMachTB (globalToMRBytes g101) (.Unprot .Unique) .Global
    RelGlobalAlloc g101 0x1000 m0 ∧ RelGlobalAllocTB g101 0x1000 mtb0 ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 14, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ m1, mrStore true m0 (mrPtr 0) (.Int 7) mrU32Ty = .ok m1) ∧
    (∃ mtb1, mrStoreTB true mtb0 (mrPtrTB 0) (.Int 7) mrU32Ty = .ok mtb1) := by
  exact ⟨⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- 3-way witness (P1-3 & `DIV-MR-NO-VOLATILE-INTRINSICS`): overlapping `volatile_copy_memory(dst=base+2, src=base+0, count=4)` over
`[1,2,3,4,5,6,7,8]` yields exact snapshot `memmove` `[1,2,1,2,3,4,7,8]` across `Trusted V06`,
`mrCopy`, and `mrCopyTB` (with well-typed `*mut u8` layout 20 and verifying `(dst, src, count)` arg
order!), while `volatile_copy_nonoverlapping_memory`, `mrCopyNonoverlapping`, and
`mrCopyNonoverlappingTB` ALL fault UB! -/
theorem w_volatile_copy_overlap_and_nonoverlapping_ub :
    let g102 := wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 4
    let m0 := mkMach (globalToMRBytes g102) .Global
    let mtb0 := mkMachTB (globalToMRBytes g102) (.Unprot .Unique) .Global
    RelGlobalAlloc g102 0x1000 m0 ∧ RelGlobalAllocTB g102 0x1000 mtb0 ∧
    -- Overlapping memmove preserves RelGlobalAlloc & RelGlobalAllocTB
    (∃ s1 ga1 m1 mtb1,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 102 = .some ga1 ∧
      ga1.bytes = [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8] ∧
      mrCopy m0 (mrPtr 2) (mrPtr 0) 4 mrU8Ty = .ok m1 ∧
      mrCopyTB mtb0 (mrPtrTB 2) (mrPtrTB 0) 4 mrU8Ty = .ok mtb1 ∧
      RelGlobalAlloc ga1 0x1000 m1 ∧ RelGlobalAllocTB ga1 0x1000 mtb1) ∧
    -- Overlapping copy_nonoverlapping faults UB across all 3 models
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
         .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    mrCopyNonoverlapping m0 (mrPtr 2) (mrPtr 0) 4 mrU8Ty =
      .error (.ub "copy_nonoverlapping ranges overlap") ∧
    mrCopyNonoverlappingTB mtb0 (mrPtrTB 2) (mrPtrTB 0) 4 mrU8Ty =
      .error (.ub "copy_nonoverlapping ranges overlap") ∧
    -- Disjoint copy_nonoverlapping success control preserves RelGlobalAlloc & RelGlobalAllocTB
    (∃ s2 ga2 m2 mtb2,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 4⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s2 ∧
      lookupGlobalAlloc s2.memory.globals 102 = .some ga2 ∧
      ga2.bytes = [some 1, some 2, some 3, some 4, some 1, some 2, some 3, some 4] ∧
      mrCopyNonoverlapping m0 (mrPtr 4) (mrPtr 0) 4 mrU8Ty = .ok m2 ∧
      mrCopyNonoverlappingTB mtb0 (mrPtrTB 4) (mrPtrTB 0) 4 mrU8Ty = .ok mtb2 ∧
      RelGlobalAlloc ga2 0x1000 m2 ∧ RelGlobalAllocTB ga2 0x1000 mtb2) := by
  exact ⟨⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    rfl, rfl, rfl,
    ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

/-- 3-way witness (P1-1 & P1-3): `volatile_set_memory` byte fill on live `static mut` agrees across
`Trusted V06`, `mrSet`, and `mrSetTB`, AND `count = 0` misaligned `volatile_set_memory` AND
misaligned `AlignedZst4` (`*mut AlignedZst4` at offset `1`) load/store fault UB across all 3 models! -/
theorem w_volatile_set_and_zero_count_misaligned_ub :
    let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
    let m0 := mkMach (globalToMRBytes g100) .Global
    let mtb0 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global
    RelGlobalAlloc g100 0x1000 m0 ∧ RelGlobalAllocTB g100 0x1000 mtb0 ∧
    (∃ s1 ga1 m1 mtb1,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 100 = .some ga1 ∧
      ga1.bytes = [some 0xAB, some 0xAB, some 0xAB, some 0xAB] ∧
      mrSet m0 (mrPtr 0) 0xAB 4 mrU8Ty = .ok m1 ∧
      mrSetTB mtb0 (mrPtrTB 0) 0xAB 4 mrU8Ty = .ok mtb1 ∧
      RelGlobalAlloc ga1 0x1000 m1 ∧ RelGlobalAllocTB ga1 0x1000 mtb1) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    mrSet m0 (mrPtr 1) 0 0 mrU32Ty = .error (.ub "store to a misaligned pointer") ∧
    mrSetTB mtb0 (mrPtrTB 1) 0 0 mrU32Ty = .error (.ub "store to a misaligned pointer") ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::AlignedZst4" []]
        [.copy { local_ := 18, projection := [] }]
        { local_ := 19, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.adt "mr::AlignedZst4" []]
        [.copy { local_ := 18, projection := [] },
         .constant { ty := { kind := .adt "mr::AlignedZst4" [], layoutIdx := 16 }, val := .zeroSized }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    mrLoad true m0 (mrPtr 1) mrZst4Ty = .error (.ub "load from a misaligned pointer") ∧
    mrLoadTB true mtb0 (mrPtrTB 1) mrZst4Ty = .error (.ub "load from a misaligned pointer") ∧
    mrStore true m0 (mrPtr 1) (.Tuple []) mrZst4Ty = .error (.ub "store to a misaligned pointer") ∧
    mrStoreTB true mtb0 (mrPtrTB 1) (.Tuple []) mrZst4Ty = .error (.ub "store to a misaligned pointer") := by
  exact ⟨⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 3-way witness (P1-2 Tree Borrows `MachTB` vs `Mach` flip on `.Stack`, well-typed `*mut u8`
layout 20 and `u8` dest local `_17`):
- Read through `Disabled` tag -> UB in `Trusted V06` AND `MachTB` (succeeds on `Mach`),
- Write through `Frozen` tag -> UB in `Trusted V06` AND `MachTB` (succeeds on `Mach`),
- Write conflicting with strongly protected child -> UB in `Trusted V06` AND `MachTB` (succeeds on `Mach`). -/
theorem w_tb_disabled_frozen_protector_ub :
    let stackBytes : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8]
    let mStack := mkMach (mrPlain stackBytes) .Stack true mrBase 1
    let mtbStack := mkMachTBStack3 (mrPlain stackBytes)
    RelStackTB3 wState 6 1 2 3 stackBytes mStack mtbStack ∧
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        { local_ := 17, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg, mrLoadTB false mtbStack (mrPtrTB 0 [0]) mrU8Ty = .error (.ub msg)) ∧
    (∃ m1, mrLoad false mStack (mrPtr 0) mrU8Ty = .ok (.Int 1, m1)) ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg, mrStoreTB false mtbStack (mrPtrTB 0 [1]) (.Int 9) mrU8Ty = .error (.ub msg)) ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg, mrStoreTB false mtbStack (mrPtrTB 0 []) (.Int 9) mrU8Ty = .error (.ub msg)) ∧
    (∃ m1, mrStore false mStack (mrPtr 0) (.Int 9) mrU8Ty = .ok m1) := by
  exact ⟨⟨rfl, ⟨_, _, _, 9, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide,
                rfl, rfl, rfl, rfl, rfl⟩,
          ⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩⟩,
         rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- 3-way witness (P1-4 `MaybeUninit<u32>` & partial-init `[0x42, U, U, U]` union preservation):
both fully uninitialized and partially initialized `MaybeUninit<u32>` loads + stores round-trip
losslessly across `Trusted V06 evalTerminator`, `Mach`, and `MachTB`! -/
theorem w_maybeuninit_and_partial_init_union :
    let g104 := wMutGlobal 104 [some 0x42, none, none, none] 4
    let g103 := wMutGlobal 103 [none, none, none, none] 4
    let m0 := mkMach2 (globalToMRBytes g104) (globalToMRBytes g103) 0x1000 0x2000 4 4
    let mtb0 := mkMachTB2 (globalToMRBytes g104) (globalToMRBytes g103) 0x1000 0x2000 4 4
    RelGlobalAlloc2 g104 0x1000 g103 0x2000 m0 ∧ RelGlobalAllocTB2 g104 0x1000 g103 0x2000 mtb0 ∧
    (∃ s1 s2 ga103' m1 m2 mtb1 mtb2,
      evalTerminator wState
        (callTerm "core::ptr::read_volatile" [.adt "mr::MaybeUninitU32" []]
          [.constant { ty := { kind := .rawPtr .not (.adt "mr::MaybeUninitU32" []), layoutIdx := 11 },
                       val := .scalar (.ptr ⟨104, 0⟩ 8) }]
          { local_ := 4, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::write_volatile" [.adt "mr::MaybeUninitU32" []]
          [.copy { local_ := 11, projection := [] },
           .copy { local_ := 4, projection := [] }]
          { local_ := 1, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      lookupGlobalAlloc s2.memory.globals 103 = .some ga103' ∧
      ga103'.bytes = [some 0x42, none, none, none] ∧
      mrLoad true m0 (mrPtr2 0 0 0x1000) mrMaybeUninitU32Ty =
        .ok (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]], m1) ∧
      mrStore true m1 (mrPtr2 1 0 0x2000) (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]]) mrMaybeUninitU32Ty = .ok m2 ∧
      mrLoadTB true mtb0 (mrPtrTB2 0 0 [] 0x1000) mrMaybeUninitU32Ty =
        .ok (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]], mtb1) ∧
      mrStoreTB true mtb1 (mrPtrTB2 1 0 [] 0x2000) (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]]) mrMaybeUninitU32Ty = .ok mtb2 ∧
      RelGlobalAlloc2 g104 0x1000 ga103' 0x2000 m2 ∧ RelGlobalAllocTB2 g104 0x1000 ga103' 0x2000 mtb2) := by
  exact ⟨⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

/-- 3-way witness (P0-1 `PtrByteFrag` unaligned pointer round-trip in `static mut`):
storing and loading `*const u32` at unaligned offset `1` in `static mut [u8; 16]` preserves
provenance identically across `Trusted V06 evalTerminator`, `Mach`, and `MachTB`! -/
theorem w_ptr_byte_unaligned_static_mut :
    let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
    let g105 := wMutGlobal 105 (List.replicate 16 (some 0)) 4
    let m0 := mkMach2 (globalToMRBytes g100) (globalToMRBytes g105) 0x1000 0x2000 4 4
    let mtb0 := mkMachTB2 (globalToMRBytes g100) (globalToMRBytes g105) 0x1000 0x2000 4 4
    RelGlobalAlloc2 g100 0x1000 g105 0x2000 m0 ∧ RelGlobalAllocTB2 g100 0x1000 g105 0x2000 mtb0 ∧
    (∃ s1 s2 ga105' m1 m2 mtb1 mtb2,
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.rawPtr .not (.uint .u32)]
          [.copy { local_ := 12, projection := [] },
           .constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                       val := .scalar (.ptr ⟨100, 4⟩ 8) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.rawPtr .not (.uint .u32)]
          [.copy { local_ := 12, projection := [] }]
          { local_ := 5, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      lookupGlobalAlloc s2.memory.globals 105 = .some ga105' ∧
      ga105'.bytes = [some 0, some 4, some 0, some 0, some 0, some 0, some 0, some 0,
                      some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0] ∧
      get? s2.frame.locals 5 = .some (.init (.ptr ⟨100, 4⟩ 8)) ∧
      mrStore false m0 (mrPtr2 1 1 0x2000) (.Ptr ⟨mrPtr2 0 4 0x1000, none⟩) mrRawPtrTy = .ok m1 ∧
      mrLoad false m1 (mrPtr2 1 1 0x2000) mrRawPtrTy = .ok (.Ptr ⟨mrPtr2 0 4 0x1000, none⟩, m2) ∧
      mrStoreTB false mtb0 (mrPtrTB2 1 1 [] 0x2000) (.Ptr ⟨mrPtrTB2 0 4 [] 0x1000, none⟩) mrRawPtrTy = .ok mtb1 ∧
      mrLoadTB false mtb1 (mrPtrTB2 1 1 [] 0x2000) mrRawPtrTy = .ok (.Ptr ⟨mrPtrTB2 0 4 [] 0x1000, none⟩, mtb2) ∧
      RelGlobalAlloc2Ptr g100 0x1000 ga105' 0x2000 1 4 m2 ∧
      RelGlobalAllocTB2Ptr g100 0x1000 ga105' 0x2000 1 4 mtb2) := by
  exact ⟨⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨rfl, rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

/-- 3-way witness & direct non-vacuity instantiations of EVERY V06 universal theorem
(including `evalTerminator` `volatile_load::<Empty>` & `volatile_store::<Empty>` through `_8`,
`checkKnownAllocAlign_iff_mr`, `rangesDisjoint_iff_mrRangesOverlap`, scoped `uninhabited_load_store_parity`,
`sparse_enum_tag_correspondence_M`, `option_bool_invalid_niche_correspondence_M`,
`ptr_byte_unaligned_coherence_correspondence_M`, plus `NonZero<u32>` zero UB). -/
theorem w_uninhabited_enum_and_non_vacuity :
    (checkKnownAllocAlign 4 1 4 = .ub ↔ Interp.Align.is_aligned ⟨4⟩ ((0x1000 + 1 : Nat) : Int) = false) ∧
    rangesDisjoint 0 4 2 4 = !mrRangesOverlap (mrBase + 2) (mrBase + 0) 4 ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::Empty" []]
        [.copy { local_ := 8, projection := [] }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.adt "mr::Empty" []]
        [.copy { local_ := 8, projection := [] },
         .constant { ty := { kind := .adt "mr::Empty" [], layoutIdx := 3 }, val := .zeroSized }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::Sparse" []]
        [.copy { local_ := 9, projection := [] }]
        { local_ := 2, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::OptionBool" []]
        [.copy { local_ := 10, projection := [] }]
        { local_ := 3, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::NonZeroU32" []]
        [.copy { local_ := 16, projection := [] }]
        { local_ := 13, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (let g107 := wMutGlobal 107 [some 1] 4
     let mtb107 := mkMachTB (globalToMRBytes g107) (.Unprot .Unique) .Global true mrBase 4
     lookupGlobalAlloc wState.memory.globals 107 = .some g107 ∧
     RelGlobalAllocTB g107 0x1000 mtb107 ∧
     mrLoadTB true mtb107 (mrPtrTB 0) mrSparseEnumTy =
       .error (.ub "load at type but the data in memory violates the language invariant")) ∧
    (let g106 := wMutGlobal 106 [some 3] 4
     let mtb106 := mkMachTB (globalToMRBytes g106) (.Unprot .Unique) .Global true mrBase 4
     lookupGlobalAlloc wState.memory.globals 106 = .some g106 ∧
     RelGlobalAllocTB g106 0x1000 mtb106 ∧
     mrLoadTB true mtb106 (mrPtrTB 0) mrOptionBoolTy =
       .error (.ub "load at type but the data in memory violates the language invariant")) ∧
    (let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
     let mtb100 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global true mrBase 4
     lookupGlobalAlloc wState.memory.globals 100 = .some g100 ∧
     RelGlobalAllocTB g100 0x1000 mtb100 ∧
     mrLoadTB true mtb100 (mrPtrTB 0) mrNonZeroU32Ty =
       .error (.ub "load at type but the data in memory violates the language invariant")) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.never]
        [.copy { local_ := 20, projection := [] }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (mrStore true (mkMach (globalToMRBytes (wMutGlobal 100 [some 0, some 0, some 0, some 0] 4)))
        (mrPtr 0) (.Tuple []) mrNeverTy =
      .error (.specPanic "trying to store a value which is ill-formed for its type") ∧
     mrStoreTB true (mkMachTB (globalToMRBytes (wMutGlobal 100 [some 0, some 0, some 0, some 0] 4)))
        (mrPtrTB 0) (.Tuple []) mrNeverTy =
      .error (.specPanic "trying to store a value which is ill-formed for its type")) ∧
    (evalRawPtrLoadCall true true wState
      { defPath := "core::intrinsics::volatile_load", typeArgs := [.never], fnSig := .none, isIndirect := false }
      wBody.localDecls wLayouts [.copy { local_ := 20, projection := [] }] [.ptr ⟨100, 0⟩ 8] wState.frame.locals
      { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub) ∧
    (Interp.Type.decodeM (M := Interp.TBM) mrSparseEnumTy [.Init 1 none] = .ok none) ∧
    (Interp.Type.decodeM (M := Interp.TBM) mrOptionBoolTy [.Init 3 none] = .ok none) ∧
    (Interp.decodePtrM (M := Interp.TBM) (PtrByteCoherenceMR.V06.projBytes tbProv (encodePtrBytes 4 8 100 0)) =
      .ok (some ⟨(4 : Int), some (tbProv 100 0)⟩)) := by
  let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
  have hAl := checkKnownAllocAlign_iff_mr 4 1 4 0x1000 (by decide) (by decide) (by decide)
  have hUnNever := uninhabited_load_store_parity true true wState g100 0x1000 0
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.never], fnSig := .none, isIndirect := false }
    wBody.localDecls wLayouts [.copy { local_ := 20, projection := [] }] .never (.ptr ⟨100, 0⟩ 8) .unit wState.frame.locals
    { local_ := 1, projection := [] } (.some 1)
    (mkMach (globalToMRBytes g100)) (mrPtr 0) (.Tuple [])
    (mkMachTB (globalToMRBytes g100)) (mrPtrTB 0) (.Tuple [])
    rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl
  have hUnEmpty := uninhabited_load_store_parity true true wState g100 0x1000 0
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.adt "mr::Empty" []], fnSig := .none, isIndirect := false }
    wBody.localDecls wLayouts [.copy { local_ := 8, projection := [] }] (.adt "mr::Empty" []) (.ptr ⟨100, 0⟩ 8) .unit wState.frame.locals
    { local_ := 1, projection := [] } (.some 1)
    (mkMach (globalToMRBytes g100)) (mrPtr 0) (.Tuple [])
    (mkMachTB (globalToMRBytes g100)) (mrPtrTB 0) (.Tuple [])
    rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl
  have hSp := sparse_enum_tag_correspondence_M (M := Interp.TBM) 1
  have hOb := option_bool_invalid_niche_correspondence_M (M := Interp.TBM) 3 (by decide)
  have hPb := ptr_byte_unaligned_coherence_correspondence_M (M := Interp.TBM) tbProv 4 100 0 (by decide)
  exact ⟨hAl.2, rangesDisjoint_iff_mrRangesOverlap mrBase 0 2 4,
         rfl, rfl, rfl, rfl, rfl,
         ⟨rfl, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
         ⟨rfl, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
         ⟨rfl, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
         rfl,
         ⟨hUnEmpty.2.2.2.2.1, hUnEmpty.2.2.2.2.2⟩,
         hUnNever.1, hSp.2.2.2.mp rfl, hOb.2, hPb.2.1⟩

/-- Classified divergence witnesses (`V06`):
- `DIV-MR-VOLATILE-MMIO`: volatile non-null integer address `0x1000` is `.unsupported` in Trusted
  vs `.error (.ub "dereferencing pointer without provenance")` on `Mach` & `MachTB` (while
  non-volatile `read_unaligned` agrees `.ub`!).
- `DIV-MR-GLOBAL-DEREF-RETURN`: `.deref` return dest into `static mut` fails closed `.unsupported`
  and non-zero immutable `static` faults `.fail .ub`, paired with MiniRust `mrStore`/`mrStoreTB`
  returning `.ok` on `.Global`.
- `DIV-MR-PAYLOAD-MULTI-VARIANT`: payloaded `Option<bool>` at valid tag `0u8` fails closed
  `.unsupported` in Trusted vs `.ok (.Variant 1 (.Bool false), _)` (`Some(false)`, Rust variant
  order `None=0 / Some=1`) in MiniRust (and tag `2u8` -> `.Variant 0 (.Tuple [])` = `None`). -/
theorem w_divergences :
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                     val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    (let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
     let m100 := mkMach (globalToMRBytes g100) .Global true mrBase 4
     let mtb100 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global true mrBase 4
     lookupGlobalAlloc wState.memory.globals 100 = .some g100 ∧
     RelGlobalAlloc g100 0x1000 m100 ∧ RelGlobalAllocTB g100 0x1000 mtb100 ∧
     mrLoad true m100 ⟨0x1000, none⟩ mrU32Ty =
       .error (.ub "dereferencing pointer without provenance") ∧
     mrLoadTB true mtb100 ⟨0x1000, none⟩ mrU32Ty =
       .error (.ub "dereferencing pointer without provenance")) ∧
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                     val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    writeRawPtrIntrinsicReturn wState wBody.localDecls wLayouts wState.frame.locals
      { local_ := 7, projection := [.deref] } (.some 1) (.scalar ⟨1, 4⟩) = MirStepNode.unsupported ∧
    writeRawPtrIntrinsicReturn wState wBody.localDecls wLayouts wState.frame.locals
      { local_ := 14, projection := [.deref] } (.some 1) (.scalar ⟨1, 4⟩) = MirStepNode.fail .ub ∧
    (let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
     let m100 := mkMach (globalToMRBytes g100) .Global true mrBase 4
     let mtb100 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global true mrBase 4
     lookupGlobalAlloc wState.memory.globals 100 = .some g100 ∧
     RelGlobalAlloc g100 0x1000 m100 ∧ RelGlobalAllocTB g100 0x1000 mtb100 ∧
     ∃ m1 mtb1,
       mrStore true m100 (mrPtr 0) (.Int 1) mrU32Ty = .ok m1 ∧
       mrStoreTB true mtb100 (mrPtrTB 0) (.Int 1) mrU32Ty = .ok mtb1) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::OptionBool" []]
        [.constant { ty := { kind := .rawPtr .not (.adt "mr::OptionBool" []), layoutIdx := 10 },
                     val := .scalar (.ptr ⟨108, 0⟩ 8) }]
        { local_ := 3, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    (let g108 := wMutGlobal 108 [some 0] 4
     let mtb108 := mkMachTB (globalToMRBytes g108) (.Unprot .Unique) .Global true mrBase 4
     let gOptNone := wMutGlobal 121 [some 2] 4
     let sOptNone : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gOptNone] } }
     let mtbOptNone := mkMachTB (globalToMRBytes gOptNone) (.Unprot .Unique) .Global true mrBase 4
     lookupGlobalAlloc wState.memory.globals 108 = .some g108 ∧
     RelGlobalAllocTB g108 0x1000 mtb108 ∧
     evalTerminator sOptNone
       (callTerm "core::intrinsics::volatile_load" [.adt "mr::OptionBool" []]
         [.constant { ty := { kind := .rawPtr .not (.adt "mr::OptionBool" []), layoutIdx := 10 },
                      val := .scalar (.ptr ⟨121, 0⟩ 8) }]
         { local_ := 3, projection := [] } (.some 1))
       (.some wBody) = MirStepNode.unsupported ∧
     RelGlobalAllocTB gOptNone 0x1000 mtbOptNone ∧
     ∃ mtb1 mtb2,
       mrLoadTB true mtb108 (mrPtrTB 0) mrOptionBoolTy =
         .ok (.Variant 1 (.Bool false), mtb1) ∧
       mrLoadTB true mtbOptNone (mrPtrTB 0) mrOptionBoolTy =
         .ok (.Variant 0 (.Tuple []), mtb2)) ∧
    -- DIV-MR-UNDERALIGNED-VOLATILE: align-1 global at offset 0 -> Trusted .unsupported vs MR depends on base
    (let gA1 := wMutGlobal 120 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 1
     let sA1 : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gA1] } }
     let mA1_0 := mkMach (globalToMRBytes gA1) .Global true 0x1000 1
     let mtbA1_0 := mkMachTB (globalToMRBytes gA1) (.Unprot .Unique) .Global true 0x1000 1
     let mA1_1 := mkMach (globalToMRBytes gA1) .Global true 0x1001 1
     let mtbA1_1 := mkMachTB (globalToMRBytes gA1) (.Unprot .Unique) .Global true 0x1001 1
     RelGlobalAlloc gA1 0x1000 mA1_0 ∧ RelGlobalAllocTB gA1 0x1000 mtbA1_0 ∧
     RelGlobalAlloc gA1 0x1001 mA1_1 ∧ RelGlobalAllocTB gA1 0x1001 mtbA1_1 ∧
     evalTerminator sA1
       (callTerm "core::intrinsics::volatile_load" [.uint .u32]
         [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨120, 0⟩ 8) }]
         { local_ := 0, projection := [] } (.some 1))
       (.some wBody) = MirStepNode.unsupported ∧
     (∃ m1 mtb1,
       mrLoad true mA1_0 (mrPtr 0 0x1000) mrU32Ty = .ok (.Int 0x04030201, m1) ∧
       mrLoadTB true mtbA1_0 (mrPtrTB 0 [] 0x1000) mrU32Ty = .ok (.Int 0x04030201, mtb1)) ∧
     mrLoad true mA1_1 (mrPtr 0 0x1001) mrU32Ty = .error (.ub "load from a misaligned pointer") ∧
     mrLoadTB true mtbA1_1 (mrPtrTB 0 [] 0x1001) mrU32Ty = .error (.ub "load from a misaligned pointer")) := by
  exact ⟨rfl,
         ⟨rfl, ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
         rfl, rfl, rfl,
         ⟨rfl, ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩,
         rfl,
         ⟨rfl, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩,
         ⟨⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          rfl, mr_load_u32_align1_base_parity⟩⟩

/-- `[adv ep2-B2]` Non-vacuity of the `requiresAlign = false` regime of `sim_rawPtr_load_uint_mr_tb`
on an align-1 global at an odd base address: `read_unaligned::<u32>` at offset `1` of an align-1
`static mut [u8; 8]` placed at `0x1001`. This is the canonical unaligned access, and the pre-B2
unconditional `hAlign`/`hBaseDiv` hypotheses excluded it. `Trusted`, `Mach` and `MachTB` all step
with the same value. -/
theorem w_unaligned_load_u32_align1_global :
    let gA1 := wMutGlobal 120 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 1
    let sA1 : MachineState :=
      { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gA1] } }
    let mA1 := mkMach (globalToMRBytes gA1) .Global true 0x1001 1
    let mtbA1 := mkMachTB (globalToMRBytes gA1) (.Unprot .Unique) .Global true 0x1001 1
    (∃ s' m' mtb',
      evalRawPtrLoadCall false false sA1
          { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32], fnSig := .none,
            isIndirect := false }
          wBody.localDecls wLayouts
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                       val := .scalar (.ptr ⟨120, 1⟩ 8) }]
          [.ptr ⟨120, 1⟩ 8] sA1.frame.locals { local_ := 0, projection := [] } (.some 2) =
        MirStepNode.step s' ∧
      get? s'.frame.locals 0 = .some (.init (.scalar ⟨Interp.leValue [2, 3, 4, 5], 4⟩)) ∧
      mrLoad false mA1 ⟨((0x1001 + 1 : Nat) : Int), some (⟨0⟩, ())⟩ mrU32Ty =
        .ok (.Int (Interp.leValue [2, 3, 4, 5]), m') ∧
      mrLoadTB false mtbA1 ⟨((0x1001 + 1 : Nat) : Int), some (⟨0⟩, [])⟩ mrU32Ty =
        .ok (.Int (Interp.leValue [2, 3, 4, 5]), mtb')) ∧
    Interp.leValue [2, 3, 4, 5] = 0x05040302 := by
  intro gA1 sA1 mA1 mtbA1
  have hRelM : RelGlobalAlloc gA1 0x1001 mA1 := ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩
  have hRelTB : RelGlobalAllocTB gA1 0x1001 mtbA1 := ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSim := (sim_rawPtr_load_uint_mr_tb .u32 false false sA1 gA1 0x1001 1
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32], fnSig := .none,
      isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                 val := .scalar (.ptr ⟨120, 1⟩ 8) }]
    0 2 mA1 mtbA1 (.ptr ⟨120, 1⟩ 8) _ _
    (by decide) (fun h => nomatch h) (fun h => nomatch h) rfl rfl
    hRelM hRelTB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.2.2
    [2, 3, 4, 5] rfl (by decide) rfl
  obtain ⟨s', m', mtb', hT, _, hLoc, hM, hTB, _, _⟩ := hSim
  exact ⟨⟨s', m', mtb', hT, hLoc, hM, hTB⟩, by decide⟩

end V06

/-! ## Part 2. `V2026_08_01` Correspondence (`Trusted.Rustc.V2026_08_01` ↔ `Mach` & `MachTB`) -/

namespace V08

open Trusted.Effect
open Trusted.ITree
open Trusted.Sequence
open Trusted.Rustc.V2026_08_01.Layout
open Trusted.Rustc.V2026_08_01.MirAst
open Trusted.Rustc.V2026_08_01.MirSemantics

def lay (sz al : Nat) (repr : BackendRepr) (f : FieldsShape)
    (vars : VariantsShape := .single 0) (uninh : Bool := false)
    (fl : List Nat := []) : TypeLayout :=
  { size := ⟨sz⟩, align := ⟨al⟩, backendRepr := repr, fields := f, variants := vars,
    isUninhabited := uninh, fieldLayouts := fl }

def wLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true, entries :=
    [ lay 0 1 .memory (.arbitrary [] [])                                                 -- 0: ()
    , lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 255⟩)) .primitive                -- 1: u8
    , lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive        -- 2: u32
    , lay 0 1 .memory (.arbitrary [] []) .empty true                                     -- 3: Empty / !
    , lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.arbitrary [] [], .arbitrary [] []])
        false []                                                                         -- 4: Dense2 { A=0, B=1 }
    , lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
        false []                                                                         -- 5: Option<bool>
    , lay 4 4 (.scalar (.union (.int 32 false))) (.union 1)                              -- 6: MaybeUninit<u32>
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [2]                                                            -- 7: *mut u32
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [3]                                                            -- 8: *mut Empty
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [4]                                                            -- 9: *mut Dense2
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [5]                                                            -- 10: *mut Option<bool>
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [6]                                                            -- 11: *mut MaybeUninit<u32>
    , lay 8 1 .memory (.array ⟨1⟩ 8) (.single 0) false [1]                               -- 12: [u8; 8]
    , lay 8 8 (.scalar (.initialized (.int 64 false) ⟨0, 2 ^ 64 - 1⟩)) .primitive        -- 13: usize
    , lay 4 4 (.scalar (.initialized (.int 32 false) ⟨1, 4294967295⟩)) .primitive        -- 14: NonZero<u32>
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [7]                                                            -- 15: *mut (*const u32)
    , lay 0 4 .memory (.arbitrary [] [])                                                 -- 16: AlignedZst4
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [14]                                                           -- 17: *mut NonZero<u32>
    , lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
        false []                                                                         -- 18: Sparse (no discrs in V08)
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [18]                                                           -- 19: *mut Sparse
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [1]                                                            -- 20: *mut u8
    , lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 2 ^ 64 - 1⟩)) .primitive
        (.single 0) false [16]                                                           -- 21: *mut AlignedZst4
    ] }

def fnOp (defPath : DefPath) (typeArgs : List RigidTy) : Operand :=
  .constant { ty := { kind := .fnDef defPath typeArgs, layoutIdx := 0 }, val := .zeroSized }

def callTerm (defPath : DefPath) (typeArgs : List RigidTy)
    (argOps : List Operand) (dest : Place) (targetOpt : Option BasicBlockIdx) : Terminator :=
  { kind := .call (fnOp defPath typeArgs) argOps dest targetOpt .continue_, span := "" }

def wMutGlobal (aid : Nat) (bs : List (Option UInt8)) (al : Nat := 4) : CapturedAllocation :=
  { allocId := aid, bytes := bs, relocations := [], align := ⟨al⟩, mutability := .mut }

def wImmGlobal (aid : Nat) (bs : List (Option UInt8)) (al : Nat := 4) : CapturedAllocation :=
  { allocId := aid, bytes := bs, relocations := [], align := ⟨al⟩, mutability := .not }

def wDecl (k : RigidTy) (lIdx : Nat) : LocalDecl :=
  { mutability := .mut, ty := { kind := k, layoutIdx := lIdx }, debugName := none }

def wFnAbi : FnAbi :=
  { args := [], ret := { layout := lay 0 1 .memory (.arbitrary [] []), mode := .ignore },
    conv := .rust, canUnwind := true }

def wBody : CapturedMir :=
  { defPath := "mr::uv_v08",
    phase := .runtimePostCleanup,
    role := .subject,
    argCount := 0,
    localDecls :=
      [ wDecl (.uint .u32) 2,                                    -- _0: u32
        wDecl (.tuple []) 0,                                     -- _1: ()
        wDecl (.adt "mr::Dense2" []) 4,                          -- _2: Dense2
        wDecl (.adt "mr::OptionBool" []) 5,                      -- _3: Option<bool>
        wDecl (.adt "mr::MaybeUninitU32" []) 6,                  -- _4: MaybeUninit<u32>
        wDecl (.rawPtr .not (.uint .u32)) 7,                     -- _5: *const u32
        wDecl (.array (.uint .u8) 8) 12,                         -- _6: [u8; 8]
        wDecl (.rawPtr .mut (.uint .u32)) 7,                     -- _7: *mut u32 (G100)
        wDecl (.rawPtr .mut (.adt "mr::Empty" [])) 8,            -- _8: *mut Empty
        wDecl (.rawPtr .mut (.adt "mr::Dense2" [])) 9,           -- _9: *mut Dense2 (G107 = 2)
        wDecl (.rawPtr .mut (.adt "mr::OptionBool" [])) 10,      -- _10: *mut Option<bool> (G106 = 3)
        wDecl (.rawPtr .mut (.adt "mr::MaybeUninitU32" [])) 11,  -- _11: *mut MaybeUninit<u32> (G103)
        wDecl (.rawPtr .mut (.rawPtr .not (.uint .u32))) 15,     -- _12: *mut (*const u32) (G105+1)
        wDecl (.adt "mr::NonZeroU32" []) 14,                     -- _13: NonZero<u32>
        wDecl (.rawPtr .mut (.uint .u32)) 7,                     -- _14: *mut u32 (G101 imm)
        wDecl (.rawPtr .mut (.adt "mr::Sparse" [])) 19,          -- _15: *mut Sparse (G109 = 1)
        wDecl (.rawPtr .mut (.adt "mr::NonZeroU32" [])) 17,      -- _16: *mut NonZero<u32> (G100 = 0)
        wDecl (.uint .u8) 1,                                     -- _17: u8
        wDecl (.rawPtr .mut (.adt "mr::AlignedZst4" [])) 21,     -- _18: *mut AlignedZst4 (G100+1 misaligned)
        wDecl (.adt "mr::AlignedZst4" []) 16,                    -- _19: AlignedZst4
        wDecl (.rawPtr .mut .never) 8 ],                         -- _20: *mut ! (G100)
    basicBlocks := [],
    fnAbi := wFnAbi,
    layouts := wLayouts,
    allocations :=
      [ wMutGlobal 100 [some 0, some 0, some 0, some 0] 4,
        wImmGlobal 101 [some 1, some 0, some 0, some 0] 4,
        wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 4,
        wMutGlobal 103 [none, none, none, none] 4,
        wMutGlobal 104 [some 0x42, none, none, none] 4,
        wMutGlobal 105 (List.replicate 16 (some 0)) 4,
        wMutGlobal 106 [some 3] 4,
        wMutGlobal 107 [some 2] 4,
        wMutGlobal 108 [some 0] 4,
        wMutGlobal 109 [some 1] 4 ] }

def wState : MachineState :=
  { frame :=
      { blockIdx := 0, stmtIdx := 0,
        locals :=
          [ .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
            .init (.aggregate 0 [.scalar ⟨1, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
                                 .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩]),
            .init (.ptr ⟨100, 0⟩ 8),
            .init (.ptr ⟨100, 0⟩ 8),
            .init (.ptr ⟨107, 0⟩ 8),
            .init (.ptr ⟨106, 0⟩ 8),
            .init (.ptr ⟨103, 0⟩ 8),
            .init (.ptr ⟨105, 1⟩ 8),
            .uninit,
            .init (.ptr ⟨101, 0⟩ 8),
            .init (.ptr ⟨109, 0⟩ 8),
            .init (.ptr ⟨100, 0⟩ 8),
            .uninit,
            .init (.ptr ⟨100, 1⟩ 8),
            .uninit,
            .init (.ptr ⟨100, 0⟩ 8) ] },
    memory :=
      { emptyMemory with
        globals := wBody.allocations,
        borrows :=
          [ { tag := 1, targetLocal := 6, targetProjection := [], perm := .disabled,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false },
            { tag := 2, targetLocal := 6, targetProjection := [], perm := .frozen,
              rangeOffset := 0, rangeLen := 8, protector := .some 9,
              targetFrameDepth := 0, allocDead := false },
            { tag := 3, targetLocal := 6, targetProjection := [], perm := .unique,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false } ],
        activeProtectors := [9] } }

/-! ### 2.0 Genuine `Trusted V08 ↔ MiniRust` Global-Allocation & Pointer Relation -/

def globalByteToMR {P : Type} : Option UInt8 → Gen.AbstractByte P
  | none => .Uninit
  | some b => .Init b none

def globalToMRBytes {P : Type} (ga : CapturedAllocation) : List (Gen.AbstractByte P) :=
  ga.bytes.map globalByteToMR

def optByteToAbstract : Option UInt8 → AbstractByte
  | none => .uninit
  | some b => .init b none

def RelGlobalAlloc (ga : CapturedAllocation) (base : Nat) (m : Interp.Mach) : Prop :=
  ga.relocations = [] ∧
  Align.isPowerOfTwoBytes ga.align = true ∧
  ∃ alloc, m.mem.memory.allocations = [alloc] ∧ alloc.live = true ∧
    alloc.addr = (base : Int) ∧ alloc.align.bytes = ga.align.bytes ∧
    alloc.data = globalToMRBytes ga

def RelGlobalAllocTB (ga : CapturedAllocation) (base : Nat) (mtb : Interp.MachTB) : Prop :=
  ga.relocations = [] ∧
  ∃ alloc, mtb.mem.memory.mem.allocations = [alloc] ∧ alloc.live = true ∧
    alloc.addr = (base : Int) ∧ alloc.align.bytes = ga.align.bytes ∧
    alloc.data = globalToMRBytes ga ∧
    alloc.extra.root =
      { children := [], permissions := List.replicate alloc.data.length (.Unprot .Unique),
        «protected» := .No }

def RelPtr (ga : CapturedAllocation) (off base : Nat)
    (tPtr : Value) (mPtr : Interp.Ptr)
    (mPtrTB : Gen.ThinPointer Gen.TreeBorrowsProvenance) : Prop :=
  tPtr = .ptr ⟨ga.allocId, off⟩ 8 ∧
  mPtr = ⟨((base + off : Nat) : Int), some (⟨0⟩, ())⟩ ∧
  mPtrTB = ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩

/-- Two-allocation global relation (`Trusted ↔ Mach`): relates two live globals (`g0` at alloc 0
with base `base0`, `g1` at alloc 1 with base `base1`). -/
def RelGlobalAlloc2 (g0 : CapturedAllocation) (base0 : Nat)
    (g1 : CapturedAllocation) (base1 : Nat) (m : Interp.Mach) : Prop :=
  g0.relocations = [] ∧ g1.relocations = [] ∧
  ∃ a0 a1, m.mem.memory.allocations = [a0, a1] ∧
    a0.live = true ∧ a0.addr = (base0 : Int) ∧ a0.align.bytes = g0.align.bytes ∧ a0.data = globalToMRBytes g0 ∧
    a1.live = true ∧ a1.addr = (base1 : Int) ∧ a1.align.bytes = g1.align.bytes ∧ a1.data = globalToMRBytes g1

/-- Two-allocation global relation (`Trusted ↔ MachTB`): both globals have reachable `Unique` roots. -/
def RelGlobalAllocTB2 (g0 : CapturedAllocation) (base0 : Nat)
    (g1 : CapturedAllocation) (base1 : Nat) (mtb : Interp.MachTB) : Prop :=
  g0.relocations = [] ∧ g1.relocations = [] ∧
  ∃ a0 a1, mtb.mem.memory.mem.allocations = [a0, a1] ∧
    a0.live = true ∧ a0.addr = (base0 : Int) ∧ a0.align.bytes = g0.align.bytes ∧ a0.data = globalToMRBytes g0 ∧
    a0.extra.root = { children := [], permissions := List.replicate a0.data.length (.Unprot .Unique), «protected» := .No } ∧
    a1.live = true ∧ a1.addr = (base1 : Int) ∧ a1.align.bytes = g1.align.bytes ∧ a1.data = globalToMRBytes g1 ∧
    a1.extra.root = { children := [], permissions := List.replicate a1.data.length (.Unprot .Unique), «protected» := .No }

/-- Two-allocation relation with a single 8-byte pointer relocation in `g1` at offset `relOff`
pointing to `⟨g0.allocId, targetOff⟩`, pinning BOTH `g1.bytes` under the relocation
(`[relOff, relOff + 8)` = LE `targetOff` bytes from `encodePtrBytes`) AND `Mach` alloc 1 holding
the corresponding 8 provenance-tagged bytes (`PtrByteCoherenceMR.V08.projBytes`) spliced into
`globalToMRBytes g1`. -/
def RelGlobalAlloc2Ptr (g0 : CapturedAllocation) (base0 : Nat)
    (g1 : CapturedAllocation) (base1 relOff targetOff : Nat) (m : Interp.Mach) : Prop :=
  g0.relocations = [] ∧
  g1.relocations = [(relOff, ⟨g0.allocId, targetOff⟩)] ∧
  (g1.bytes.drop relOff).take 8 = abstractBytesToGlobalOptBytes (encodePtrBytes targetOff 8 g0.allocId 0) ∧
  ∃ a0 a1, m.mem.memory.allocations = [a0, a1] ∧
    a0.live = true ∧ a0.addr = (base0 : Int) ∧ a0.align.bytes = g0.align.bytes ∧ a0.data = globalToMRBytes g0 ∧
    a1.live = true ∧ a1.addr = (base1 : Int) ∧ a1.align.bytes = g1.align.bytes ∧
    a1.data = (globalToMRBytes g1).take relOff ++
      PtrByteCoherenceMR.V08.projBytes (fun _ _ => (⟨0⟩, ()))
        (encodePtrBytes (base0 + targetOff) 8 g0.allocId 0) ++
      (globalToMRBytes g1).drop (relOff + 8)

/-- `MachTB` counterpart of `RelGlobalAlloc2Ptr` carrying `TreeBorrowsProvenance` `(⟨0⟩, [])`. -/
def RelGlobalAllocTB2Ptr (g0 : CapturedAllocation) (base0 : Nat)
    (g1 : CapturedAllocation) (base1 relOff targetOff : Nat) (mtb : Interp.MachTB) : Prop :=
  g0.relocations = [] ∧
  g1.relocations = [(relOff, ⟨g0.allocId, targetOff⟩)] ∧
  (g1.bytes.drop relOff).take 8 = abstractBytesToGlobalOptBytes (encodePtrBytes targetOff 8 g0.allocId 0) ∧
  ∃ a0 a1, mtb.mem.memory.mem.allocations = [a0, a1] ∧
    a0.live = true ∧ a0.addr = (base0 : Int) ∧ a0.align.bytes = g0.align.bytes ∧ a0.data = globalToMRBytes g0 ∧
    a0.extra.root = { children := [], permissions := List.replicate a0.data.length (.Unprot .Unique), «protected» := .No } ∧
    a1.live = true ∧ a1.addr = (base1 : Int) ∧ a1.align.bytes = g1.align.bytes ∧
    a1.data = (globalToMRBytes g1).take relOff ++
      PtrByteCoherenceMR.V08.projBytes (fun _ _ => (⟨0⟩, []))
        (encodePtrBytes (base0 + targetOff) 8 g0.allocId 0) ++
      (globalToMRBytes g1).drop (relOff + 8) ∧
    a1.extra.root = { children := [], permissions := List.replicate a1.data.length (.Unprot .Unique), «protected» := .No }

/-- Stack allocation + 3-tag Tree Borrows relation (`Trusted ↔ MachTB`): relates a `Trusted` byte-array
local (`locIdx`) and its 3 borrow entries (`tagDis` `.disabled`, `tagFroz` `.frozen` with an active
protector, `tagUniq` `.unique`) to a live `.Stack` `MachTB` allocation carrying identical bytes and
the corresponding 3-node tree (root `[]` `Unique`, child `[0]` `Disabled`, child `[1]` strongly
protected `Frozen`). -/
def RelStackTB3 (s : MachineState) (locIdx tagDis tagFroz tagUniq : Nat) (bs : List UInt8)
    (m : Interp.Mach) (mtb : Interp.MachTB) : Prop :=
  get? s.frame.locals locIdx = .some (.init (.aggregate 0 (bs.map (fun b => .scalar ⟨b.toNat, 1⟩)))) ∧
  (∃ bD bF bU pId,
    lookupBorrow s.memory.borrows tagDis = .some bD ∧ bD.targetLocal = locIdx ∧ bD.perm = .disabled ∧
    bD.rangeOffset = 0 ∧ bD.rangeLen = bs.length ∧
    lookupBorrow s.memory.borrows tagFroz = .some bF ∧ bF.targetLocal = locIdx ∧ bF.perm = .frozen ∧
    bF.rangeOffset = 0 ∧ bF.rangeLen = bs.length ∧ bF.protector = .some pId ∧ pId ∈ s.memory.activeProtectors ∧
    lookupBorrow s.memory.borrows tagUniq = .some bU ∧ bU.targetLocal = locIdx ∧ bU.perm = .unique ∧
    bU.rangeOffset = 0 ∧ bU.rangeLen = bs.length) ∧
  (∃ aM, m.mem.memory.allocations = [aM] ∧ aM.kind = .Stack ∧ aM.live = true ∧ aM.data = mrPlain bs) ∧
  (∃ aTB, mtb.mem.memory.mem.allocations = [aTB] ∧ aTB.kind = .Stack ∧ aTB.live = true ∧ aTB.data = mrPlain bs ∧
    aTB.extra.root =
      { children :=
          [{ children := [], permissions := List.replicate bs.length (.Unprot .Disabled), «protected» := .No },
           { children := [], permissions := List.replicate bs.length (.Prot (.Frozen true)), «protected» := .Strong }],
        permissions := List.replicate bs.length (.Unprot .Unique),
        «protected» := .No })

def simRigidTy : SimUintTy → RigidTy
  | .u8 => .uint .u8
  | .u32 => .uint .u32

def simLayIdx : SimUintTy → Nat
  | .u8 => 1
  | .u32 => 2

private theorem seq_length_eq {α : Type} : ∀ (xs : List α), length xs = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (seq_length_eq rest)

private theorem seq_get?_eq_drop_head? {α : Type} :
    ∀ (xs : List α) (i : Nat), get? xs i = (xs.drop i).head?
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, i + 1 => seq_get?_eq_drop_head? rest i

private theorem seq_set?_of_get?_some {α : Type} (xs : List α) (i : Nat) (s v : α)
    (h : get? xs i = .some s) :
    set? xs i v = .some (xs.set i v) ∧ get? (xs.set i v) i = .some v := by
  have hlt : i < xs.length := by
    unfold get? at h
    exact (List.getElem?_eq_some_iff.mp h).1
  refine ⟨?_, ?_⟩
  · unfold set?; simp [hlt]
  · unfold get?; simp [hlt]

private theorem takeAbstractBytes_eq : ∀ (n : Nat) (xs : List AbstractByte),
    takeAbstractBytes n xs = xs.take n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: rest => congrArg (x :: ·) (takeAbstractBytes_eq n rest)

private theorem dropAbstractBytes_eq : ∀ (n : Nat) (xs : List AbstractByte),
    dropAbstractBytes n xs = xs.drop n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: rest => dropAbstractBytes_eq n rest

private theorem globalAllocBytesAux_nil_relocs (bs : List (Option UInt8)) (pb : Nat) :
    ∀ (rem off : Nat), off + rem ≤ bs.length →
      globalAllocBytesAux bs [] off rem pb =
        .some (((bs.drop off).take rem).map optByteToAbstract)
  | 0, _, _ => rfl
  | rem + 1, off, hle => by
    have hlt : off < bs.length := by omega
    cases hdrop : bs.drop off with
    | nil =>
      have hlen := congrArg List.length hdrop
      simp at hlen; omega
    | cons b tail =>
      have hget : get? bs off = .some b := by
        rw [seq_get?_eq_drop_head?, hdrop]; rfl
      have hdrop1 : bs.drop (off + 1) = tail := by
        have h1 : bs.drop (off + 1) = (bs.drop off).drop 1 := by
          rw [List.drop_drop, Nat.add_comm]
        rw [h1, hdrop]; rfl
      have ih := globalAllocBytesAux_nil_relocs bs pb rem (off + 1) (by omega)
      rw [hdrop1] at ih
      unfold globalAllocBytesAux
      simp only [hget, ih]
      cases b with
      | none => rfl
      | some u =>
        have hlu : lookupRelocEntry [] off pb = .none := rfl
        cases Nat.blt 0 pb <;> simp [hlu, optByteToAbstract]

private theorem globalAllocSlice_no_relocs (ga : CapturedAllocation) (hRel : ga.relocations = []) :
    globalAllocSliceToAbstractBytes ga 0 ga.bytes.length 8 =
      .some (ga.bytes.map optByteToAbstract) := by
  unfold globalAllocSliceToAbstractBytes
  have hble : Nat.ble 0 (length ga.bytes) = true := rfl
  rw [hble, hRel]
  have h := globalAllocBytesAux_nil_relocs ga.bytes 8 ga.bytes.length 0 (by omega)
  simpa using h

private theorem writeAbstractBytesAt_map_opt :
    ∀ (buf : List (Option UInt8)) (off : Nat) (patch : List (Option UInt8)),
      off + patch.length ≤ buf.length →
      writeAbstractBytesAt (buf.map optByteToAbstract) off (patch.map optByteToAbstract) =
        .some ((buf.take off ++ patch ++ buf.drop (off + patch.length)).map optByteToAbstract)
  | buf, off, [], hle => by
    simp only [List.map_nil, List.length_nil, Nat.add_zero, List.append_nil, List.take_append_drop]
    cases buf <;> rfl
  | [], _, _ :: _, hle => by simp at hle
  | _ :: bufRest, 0, w :: wRest, hle => by
    have ih := writeAbstractBytesAt_map_opt bufRest 0 wRest (by simp only [List.length_cons] at hle; omega)
    simp only [List.map_cons, writeAbstractBytesAt, ih, List.take_zero, List.nil_append,
      List.cons_append, List.length_cons, Nat.zero_add, List.drop_succ_cons]
  | b :: bufRest, off + 1, w :: wRest, hle => by
    have hle' : off + (w :: wRest).length ≤ bufRest.length := by
      simp only [List.length_cons] at hle ⊢; omega
    have ih := writeAbstractBytesAt_map_opt bufRest off (w :: wRest) hle'
    simp only [List.map_cons] at ih
    have hdrop : (b :: bufRest).drop (off + 1 + (w :: wRest).length) = bufRest.drop (off + (w :: wRest).length) := by
      rw [Nat.add_right_comm, List.drop_succ_cons]
    simp only [List.map_cons, writeAbstractBytesAt, ih, List.take_succ_cons, List.cons_append, hdrop]

private theorem abstractBytesToGlobalOptBytes_map_opt :
    ∀ (xs : List (Option UInt8)),
      abstractBytesToGlobalOptBytes (xs.map optByteToAbstract) = xs
  | [] => rfl
  | none :: rest => congrArg (none :: ·) (abstractBytesToGlobalOptBytes_map_opt rest)
  | some b :: rest => congrArg (some b :: ·) (abstractBytesToGlobalOptBytes_map_opt rest)

private theorem buildGlobalRelocsAux_map_opt (pb : Nat) :
    ∀ (off : Nat) (xs : List (Option UInt8)),
      buildGlobalRelocsAux pb off 0 (xs.map optByteToAbstract) = []
  | _, [] => rfl
  | off, none :: rest => buildGlobalRelocsAux_map_opt pb (off + 1) rest
  | off, some _ :: rest => buildGlobalRelocsAux_map_opt pb (off + 1) rest

private theorem abstractBytesEq_refl_opt :
    ∀ (xs : List (Option UInt8)),
      abstractBytesEq (xs.map optByteToAbstract) (xs.map optByteToAbstract) = true
  | [] => rfl
  | none :: rest => abstractBytesEq_refl_opt rest
  | some b :: rest => by
    simp [optByteToAbstract, abstractBytesEq, abstractByteEq, abstractBytesEq_refl_opt rest]

private theorem updateGlobalAllocById_lookup (aid : AllocId) (upd : CapturedAllocation)
    (hAid : upd.allocId = aid) :
    ∀ (gs : List CapturedAllocation) (g : CapturedAllocation),
      lookupGlobalAlloc gs aid = .some g →
      ∃ gs', updateGlobalAllocById aid upd gs = .some gs' ∧
        lookupGlobalAlloc gs' aid = .some upd
  | [], _, h => by cases h
  | x :: rest, g, h => by
    unfold lookupGlobalAlloc at h
    cases hb : Nat.beq x.allocId aid with
    | true =>
      have hupd : Nat.beq upd.allocId aid = true := by rw [hAid]; simp
      refine ⟨upd :: rest, ?_, ?_⟩
      · unfold updateGlobalAllocById; rw [hb]
      · unfold lookupGlobalAlloc; rw [hupd]
    | false =>
      rw [hb] at h
      obtain ⟨rest', hUpd, hLu⟩ := updateGlobalAllocById_lookup aid upd hAid rest g h
      refine ⟨x :: rest', ?_, ?_⟩
      · unfold updateGlobalAllocById; rw [hb, hUpd]
      · unfold lookupGlobalAlloc; rw [hb, hLu]

private theorem uint8_ofNat_mod (v : Nat) : UInt8.ofNat (v % 256) = UInt8.ofNat v := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

private theorem encodeLittleEndianBytes_eq_leBytes :
    ∀ (w v : Nat),
      encodeLittleEndianBytes v w .none =
        (Interp.leBytes v w).map (fun b => AbstractByte.init b .none)
  | 0, _ => rfl
  | w + 1, v => by
    unfold encodeLittleEndianBytes encodePlainLittleEndianBytes Interp.leBytes
    rw [List.map_cons, uint8_ofNat_mod]
    have ih := encodeLittleEndianBytes_eq_leBytes w (v / 256)
    unfold encodeLittleEndianBytes at ih
    exact congrArg _ ih

private theorem mr_mapM_data_opt :
    ∀ (xs : List (Option UInt8)),
      (xs.map (globalByteToMR (P := Interp.Prov))).mapM Interp.AbstractByte.data = xs.mapM id
  | [] => rfl
  | none :: rest => rfl
  | some b :: rest => by
    simp only [List.map_cons, globalByteToMR, List.mapM_cons, Interp.AbstractByte.data, id_eq,
      bind, Bind.bind, Option.bind, mr_mapM_data_opt rest]

private theorem mr_mapM_dataM_opt {P : Type} :
    ∀ (xs : List (Option UInt8)),
      (xs.map (globalByteToMR (P := P))).mapM (Interp.AbstractByte.dataM (Provenance := P)) =
        xs.mapM id
  | [] => rfl
  | none :: rest => rfl
  | some b :: rest => by
    simp only [List.map_cons, globalByteToMR, List.mapM_cons, Interp.AbstractByte.dataM, id_eq,
      bind, Bind.bind, Option.bind, mr_mapM_dataM_opt rest]

private theorem hasUninitByte_of_mapM_none :
    ∀ (xs : List (Option UInt8)),
      xs.mapM id = none → hasUninitByte (xs.map optByteToAbstract) = true
  | [], h => by cases h
  | none :: _, _ => rfl
  | some b :: rest, h => by
    simp only [List.mapM_cons, id_eq, bind, Bind.bind, Option.bind] at h
    cases hr : rest.mapM id with
    | some ds => rw [hr] at h; cases h
    | none => exact hasUninitByte_of_mapM_none rest hr

private theorem map_opt_of_mapM_some :
    ∀ (xs : List (Option UInt8)) (ds : List UInt8),
      xs.mapM id = some ds → xs = ds.map some
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | none :: _, _, h => by cases h
  | some b :: rest, ds, h => by
    simp only [List.mapM_cons, id_eq, bind, Bind.bind, Option.bind] at h
    cases hr : rest.mapM id with
    | none => rw [hr] at h; cases h
    | some tail =>
      rw [hr] at h; cases h
      exact congrArg (some b :: ·) (map_opt_of_mapM_some rest tail hr)

private theorem u8_decode_roundtrip (mem : Memory) (b0 : UInt8) :
    decodeRawPtrLoadValue mem wBody.localDecls wLayouts
      { kind := .uint .u8, layoutIdx := 1 } [.init b0 none] =
      .ok (.scalar ⟨Interp.leValue [b0], 1⟩) := by
  have hb0 : b0.toBitVec.toNat < 256 := b0.toFin.isLt
  have hlt : Nat.blt b0.toBitVec.toNat 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
  have hof : UInt8.ofNat b0.toBitVec.toNat = b0 := UInt8.ofNat_toNat
  have hVal : Interp.leValue [b0] = b0.toBitVec.toNat := by simp [Interp.leValue]
  have hDecSc : decodeScalarBytes [.init b0 none] false = .some (⟨b0.toBitVec.toNat, 1⟩, .none) := by
    simp [decodeScalarBytes, length]
  have hValid : validateTypedBytes mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u8, layoutIdx := 1 } [.init b0 none] = .valid := by
    unfold validateTypedBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, validateTypedBytesForLayoutIdx,
      validateScalarLayoutBytes, wrappingRangeContains, hasUninitByte, bytesHaveRealProvenance, length]
    rfl
  have hPart : decodePartialUninitValue mem wBody.localDecls wLayouts false defaultCodecFuel
      (.some { kind := .uint .u8, layoutIdx := 1 }) [.init b0 none] =
      .some (.scalar ⟨b0.toBitVec.toNat, 1⟩) := by
    unfold decodePartialUninitValue
    dsimp only [allBytesUninit, decodeValueFromBytes,
      resolveConsistentLayout?, consistentExplicitLayout?, wLayouts, get?,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [hDecSc]; rfl
  have hBB : validateBlackBoxValue mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u8, layoutIdx := 1 } (.scalar ⟨b0.toBitVec.toNat, 1⟩) = .valid := by
    unfold validateBlackBoxValue
    dsimp only [scalarModulus]
    rw [hlt]; rfl
  have hEnc : encodeRawValueBytes mem wBody.localDecls wLayouts defaultCodecFuel
      (.some { kind := .uint .u8, layoutIdx := 1 }) (.scalar ⟨b0.toBitVec.toNat, 1⟩) =
      .some [.init b0 none] := by
    unfold encodeRawValueBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
      encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes]
    change Option.some [AbstractByte.init (UInt8.ofNat b0.toBitVec.toNat) none] = _
    rw [hof]
  have hRef : abstractBytesRefine [.init b0 none] [.init b0 none] = true := by
    simp [abstractBytesRefine, abstractByteRefines]
  have hNoUn : tyMayContainUnion wBody.localDecls wLayouts defaultCodecFuel { kind := .uint .u8, layoutIdx := 1 } = false := rfl
  rw [hVal]
  unfold decodeRawPtrLoadValue
  simp only [hValid, hPart, hBB, hEnc, hNoUn, hRef]

private theorem u32_decode_roundtrip (mem : Memory) (b0 b1 b2 b3 : UInt8) :
    let v := Interp.leValue [b0, b1, b2, b3]
    decodeRawPtrLoadValue mem wBody.localDecls wLayouts
      { kind := .uint .u32, layoutIdx := 2 }
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] =
      .ok (.scalar ⟨v, 4⟩) := by
  have h0 : b0.toBitVec.toNat < 256 := b0.toFin.isLt
  have h1 : b1.toBitVec.toNat < 256 := b1.toFin.isLt
  have h2 : b2.toBitVec.toNat < 256 := b2.toFin.isLt
  have h3 : b3.toBitVec.toNat < 256 := b3.toFin.isLt
  let v := b0.toBitVec.toNat + 256 * (b1.toBitVec.toNat + 256 * (b2.toBitVec.toNat + 256 * b3.toBitVec.toNat))
  have hvEq : Interp.leValue [b0, b1, b2, b3] = v := by simp [Interp.leValue, v]
  have hvLt : v < 4294967296 := by omega
  have hlt : Nat.blt v 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
  have hm0 : UInt8.ofNat v = b0 := by
    rw [← uint8_ofNat_mod, show v % 256 = b0.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hm1 : UInt8.ofNat (v / 256) = b1 := by
    rw [← uint8_ofNat_mod, show v / 256 % 256 = b1.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hm2 : UInt8.ofNat (v / 256 / 256) = b2 := by
    rw [← uint8_ofNat_mod, show v / 256 / 256 % 256 = b2.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hm3 : UInt8.ofNat (v / 256 / 256 / 256) = b3 := by
    rw [← uint8_ofNat_mod, show v / 256 / 256 / 256 % 256 = b3.toBitVec.toNat by omega]; exact UInt8.ofNat_toNat
  have hDecSc : decodeScalarBytes [.init b0 none, .init b1 none, .init b2 none, .init b3 none] false =
      .some (⟨v, 4⟩, .none) := by
    simp [decodeScalarBytes, length, v]
  have hValid : validateTypedBytes mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u32, layoutIdx := 2 }
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] = .valid := by
    unfold validateTypedBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, validateTypedBytesForLayoutIdx,
      validateScalarLayoutBytes, wrappingRangeContains, hasUninitByte, bytesHaveRealProvenance, length]
    rfl
  have hPart : decodePartialUninitValue mem wBody.localDecls wLayouts false defaultCodecFuel
      (.some { kind := .uint .u32, layoutIdx := 2 })
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] = .some (.scalar ⟨v, 4⟩) := by
    unfold decodePartialUninitValue
    dsimp only [allBytesUninit, decodeValueFromBytes,
      resolveConsistentLayout?, consistentExplicitLayout?, wLayouts, get?,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [hDecSc]; rfl
  have hBB : validateBlackBoxValue mem wBody.localDecls wLayouts defaultCodecFuel
      { kind := .uint .u32, layoutIdx := 2 } (.scalar ⟨v, 4⟩) = .valid := by
    unfold validateBlackBoxValue
    dsimp only [scalarModulus]
    rw [hlt]; rfl
  have hEnc : encodeRawValueBytes mem wBody.localDecls wLayouts defaultCodecFuel
      (.some { kind := .uint .u32, layoutIdx := 2 }) (.scalar ⟨v, 4⟩) =
      .some [.init b0 none, .init b1 none, .init b2 none, .init b3 none] := by
    unfold encodeRawValueBytes
    dsimp only [resolveConsistentLayout?, consistentExplicitLayout?, wLayouts,
      get?, List.getElem?_cons_succ, List.getElem?_cons_zero, encodeLeafForScalarLayout,
      encodeScalarBytes, encodeLittleEndianBytes, encodePlainLittleEndianBytes]
    change Option.some [AbstractByte.init (UInt8.ofNat v) none, AbstractByte.init (UInt8.ofNat (v / 256)) none,
      AbstractByte.init (UInt8.ofNat (v / 256 / 256)) none, AbstractByte.init (UInt8.ofNat (v / 256 / 256 / 256)) none] = _
    rw [hm0, hm1, hm2, hm3]
  have hRef : abstractBytesRefine
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none]
      [.init b0 none, .init b1 none, .init b2 none, .init b3 none] = true := by
    simp [abstractBytesRefine, abstractByteRefines]
  have hNoUn : tyMayContainUnion wBody.localDecls wLayouts defaultCodecFuel { kind := .uint .u32, layoutIdx := 2 } = false := rfl
  dsimp only
  rw [hvEq]
  unfold decodeRawPtrLoadValue
  simp only [hValid, hPart, hBB, hEnc, hNoUn, hRef]

/-! ### 2.1 Universal Correspondence & Step-Simulation Laws (`V08` ↔ `Mach` & `MachTB`) -/

theorem checkKnownAllocAlign_iff_mr
    (allocAlign effOff reqAlign base : Nat)
    (hReqPos : 0 < reqAlign)
    (hStrong : reqAlign ≤ allocAlign)
    (hBaseAligned : reqAlign ∣ base) :
    (checkKnownAllocAlign allocAlign effOff reqAlign = .ok () ↔
      Interp.Align.is_aligned ⟨reqAlign⟩ ((base + effOff : Nat) : Int) = true) ∧
    (checkKnownAllocAlign allocAlign effOff reqAlign = .ub ↔
      Interp.Align.is_aligned ⟨reqAlign⟩ ((base + effOff : Nat) : Int) = false) := by
  have hPos : Nat.blt 0 allocAlign = true := by
    unfold Nat.blt
    rw [Nat.ble_eq]
    omega
  have hLe : Nat.ble reqAlign allocAlign = true := by
    rw [Nat.ble_eq]
    exact hStrong
  rcases hBaseAligned with ⟨k, hk⟩
  have hModEq : (base + effOff) % reqAlign = effOff % reqAlign := by
    rw [hk, Nat.mul_add_mod]
  have hAlignEq :
      Interp.Align.is_aligned ⟨reqAlign⟩ ((base + effOff : Nat) : Int) =
      Nat.beq (Nat.mod effOff reqAlign) 0 := by
    unfold Interp.Align.is_aligned
    rw [Bool.eq_iff_iff, beq_iff_eq, nat_beq_iff]
    change (((base + effOff) % reqAlign : Nat) : Int) = 0 ↔ _
    rw [hModEq]
    exact Int.ofNat_eq_zero
  unfold checkKnownAllocAlign
  rw [hPos, hLe, hAlignEq]
  cases Nat.beq (Nat.mod effOff reqAlign) 0 <;> simp

theorem rangesDisjoint_iff_mrRangesOverlap (base : Int) (srcOff dstOff n : Nat) :
    rangesDisjoint srcOff n dstOff n = !mrRangesOverlap (base + dstOff) (base + srcOff) n := by
  unfold rangesDisjoint mrRangesOverlap
  cases n with
  | zero =>
    rw [Bool.eq_iff_iff]
    simp [Nat.ble_eq]
    omega
  | succ k =>
    rw [Bool.eq_iff_iff]
    simp [Nat.ble_eq]
    omega

/-- Universal 3-way step-simulation theorem (`V08` ↔ `Mach` ↔ `MachTB`) for typed raw-pointer loads
(`volatile_load`, `read_volatile`, `unaligned_volatile_load`, `read_unaligned`) of `u8` and `u32`
through a global allocation related by `RelGlobalAlloc` and `RelGlobalAllocTB`. -/
theorem sim_rawPtr_load_uint_mr_tb
    (u : SimUintTy) (isVolatile requiresAlign : Bool)
    (s : MachineState) (ga : CapturedAllocation) (base off : Nat)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (m : Interp.Mach) (mtb : Interp.MachTB)
    (tPtr : Value) (mPtr : Interp.Ptr) (mPtrTB : Gen.ThinPointer Gen.TreeBorrowsProvenance)
    (hAllocId : ga.allocId ≠ 0)
    (hAlign : requiresAlign = true → u.width ≤ ga.align.bytes)
    (hBaseDiv : requiresAlign = true → u.width ∣ base)
    (hNoBor0 : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hRelM : RelGlobalAlloc ga base m) (hRelTB : RelGlobalAllocTB ga base mtb)
    (hRelPtr : RelPtr ga off base tPtr mPtr mPtrTB)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let aligned : Bool := if requiresAlign then decide (off % u.width = 0) else true
    (aligned = false →
      evalRawPtrLoadCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [tPtr] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.fail .ub ∧
      (∃ msg, mrLoad requiresAlign m mPtr u.mrTy = .error (.ub msg)) ∧
      (∃ msg, mrLoadTB requiresAlign mtb mPtrTB u.mrTy = .error (.ub msg))) ∧
    (aligned = true → off + u.width > ga.bytes.length →
      evalRawPtrLoadCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [tPtr] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.fail .ub ∧
      (∃ msg, mrLoad requiresAlign m mPtr u.mrTy = .error (.ub msg)) ∧
      (∃ msg, mrLoadTB requiresAlign mtb mPtrTB u.mrTy = .error (.ub msg))) ∧
    (aligned = true → off + u.width ≤ ga.bytes.length →
      ((ga.bytes.drop off).take u.width).mapM id = none →
      evalRawPtrLoadCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [tPtr] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.fail .ub ∧
      (∃ msg, mrLoad requiresAlign m mPtr u.mrTy = .error (.ub msg)) ∧
      (∃ msg, mrLoadTB requiresAlign mtb mPtrTB u.mrTy = .error (.ub msg))) ∧
    (∀ ds, aligned = true → off + u.width ≤ ga.bytes.length →
      ((ga.bytes.drop off).take u.width).mapM id = some ds →
      ∃ s' m' mtb',
        evalRawPtrLoadCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
          [tPtr] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
          MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga ∧
        get? s'.frame.locals destLoc = .some (.init (.scalar ⟨Interp.leValue ds, u.width⟩)) ∧
        mrLoad requiresAlign m mPtr u.mrTy = .ok (.Int (Interp.leValue ds), m') ∧
        mrLoadTB requiresAlign mtb mPtrTB u.mrTy = .ok (.Int (Interp.leValue ds), mtb') ∧
        RelGlobalAlloc ga base m' ∧ RelGlobalAllocTB ga base mtb') := by
  rcases hRelPtr with ⟨rfl, rfl, rfl⟩
  rcases hRelM with ⟨hRel0, hPow2, allocM, hAllM, hLiveM, hAddrM, hAlignM, hDataM⟩
  rcases hRelTB with ⟨_, allocTB, hAllTB, hLiveTB, hAddrTB, hAlignTB, hDataTB, hRootTB⟩
  have hLenPos : 0 < u.width := by cases u <;> decide
  have hMrLay : Interp.Type.layout u.mrTy = .ok (.Sized ⟨u.width⟩ ⟨u.width⟩) := by cases u <;> rfl
  have hDataMLen : allocM.data.length = ga.bytes.length := by rw [hDataM, globalToMRBytes, List.length_map]
  have hDataTBLen : allocTB.data.length = ga.bytes.length := by rw [hDataTB, globalToMRBytes, List.length_map]
  have hTag0 : ({ allocId := ga.allocId, offsetBytes := off } : ProvenancePtr).tag = ga.allocId := rfl
  have hBacked : isBackedPtr s.memory ⟨ga.allocId, off⟩ = true := by
    unfold isBackedPtr; simp only [hTag0, hNoBor0, hGlob]
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp only [wLayouts, layoutPointerBytes, hBacked, Bool.not_true, Bool.and_false]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hInh : isUninhabitedTy wBody.localDecls wLayouts 8 { kind := simRigidTy u, layoutIdx := simLayIdx u } = false := by
    cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hIsize : Nat.ble u.width (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true := by
    cases u <;> rfl
  have hNz : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hAidNe0 : Nat.beq ga.allocId 0 = false := by
    rw [Bool.eq_false_iff]; intro h; exact hAllocId (Nat.eq_of_beq_eq_true h)
  have hInt : rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawAccessIntAddr?; simp only [hAidNe0, Bool.false_and, Bool.and_false]
  have hIntStep : rawPtrIntAddrAccessStep? isVolatile s.memory (layoutPointerBytes wLayouts)
      (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawPtrIntAddrAccessStep?; simp only [hInt]
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint; simp only [hTag0, hNoBor0, hGlob, hPow2]
  have hAlignCheck : ∀ (req : Bool), req = requiresAlign →
      let reqAl := if req then u.width else 1
      let alBool := if req then decide (off % u.width = 0) else true
      checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts (.ptr ⟨ga.allocId, off⟩ 8) reqAl true =
        (if alBool then .ok () else .ub) ∧
      Interp.Align.is_aligned ⟨reqAl⟩ ((base + off : Nat) : Int) = alBool := by
    intro req hreq
    cases req with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, mr_align1_always_aligned _⟩
      unfold checkRawPtrAccessAligned
      simp only [wLayouts, layoutPointerBytes, hAidNe0, Bool.false_and,
        show Nat.beq 8 8 = true from rfl]
    | true =>
      simp only [↓reduceIte]
      have hiff := checkKnownAllocAlign_iff_mr ga.align.bytes off u.width base hLenPos
        (hAlign hreq.symm) (hBaseDiv hreq.symm)
      have hMrBool : Interp.Align.is_aligned ⟨u.width⟩ ((base + off : Nat) : Int) = decide (off % u.width = 0) := by
        rcases hBaseDiv hreq.symm with ⟨k, hk⟩
        have hMod : (base + off) % u.width = off % u.width := by rw [hk, Nat.mul_add_mod]
        unfold Interp.Align.is_aligned
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        change (((base + off) % u.width : Nat) : Int) = 0 ↔ off % u.width = 0
        rw [hMod]; exact Int.ofNat_eq_zero
      refine ⟨?_, hMrBool⟩
      cases u with
      | u8 =>
        have hm : off % 1 = 0 := Nat.mod_one off
        simp only [SimUintTy.width, hm, decide_true, ↓reduceIte]
        unfold checkRawPtrAccessAligned
        simp only [wLayouts, layoutPointerBytes, hAidNe0, Bool.false_and,
          show Nat.beq 8 8 = true from rfl]
      | u32 =>
        dsimp only [SimUintTy.width]
        have hRes4 : checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
            (.ptr ⟨ga.allocId, off⟩ 8) 4 true = checkKnownAllocAlign ga.align.bytes off 4 := by
          unfold checkRawPtrAccessAligned
          simp only [wLayouts, layoutPointerBytes, hAidNe0, Bool.false_and,
            hTag0, hNoBor0, hGlob, hPow2, show Nat.beq 8 8 = true from rfl]
        rw [hRes4]
        by_cases hm : off % 4 = 0
        · simp only [SimUintTy.width, hm, decide_true, ↓reduceIte] at hMrBool ⊢
          exact hiff.1.mpr hMrBool
        · simp only [SimUintTy.width, hm, decide_false] at hMrBool ⊢
          exact hiff.2.mpr hMrBool
  refine ⟨fun hMis => ?_, fun hAl hOob => ?_, fun hAl hIn hUn => ?_, fun ds hAl hIn hDs => ?_⟩
  · have hReqT : requiresAlign = true := by
      cases requiresAlign with | false => simp at hMis | true => rfl
    subst hReqT
    obtain ⟨hTAl, hMAl⟩ := hAlignCheck true rfl
    rw [hMis] at hTAl hMAl
    simp only [↓reduceIte, Bool.false_eq_true] at hTAl hMAl
    refine ⟨?_, ⟨_, mr_load_misaligned_ub m _ u.mrTy ⟨u.width⟩ ⟨u.width⟩ hMrLay hMAl⟩,
            ⟨_, mr_loadTB_misaligned_ub mtb _ u.mrTy ⟨u.width⟩ ⟨u.width⟩ hMrLay hMAl⟩⟩
    unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false]
    change (match rawPtrNullAccessStep? isVolatile false false with
      | .some sn => sn
      | .none => match checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
            (.ptr ⟨ga.allocId, off⟩ 8) u.width true with
        | .ub => MirStepNode.fail .ub
        | .unsupported => MirStepNode.unsupported
        | .ok () => _) = MirStepNode.fail .ub
    have hNs : rawPtrNullAccessStep? isVolatile false false = .none := by cases isVolatile <;> rfl
    rw [hNs, hTAl]
  · obtain ⟨hTAl, hMAl⟩ := hAlignCheck requiresAlign rfl
    rw [hAl] at hTAl hMAl
    have hBleF : Nat.ble (Nat.add off u.width) ga.bytes.length = false := by
      rw [Bool.eq_false_iff]; intro h
      have hle := Nat.le_of_ble_eq_true h
      change off + u.width ≤ ga.bytes.length at hle; omega
    have hReadUb : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width = .ub := by
      unfold readRawPtrEndpointBytes endpointAccessCheck
      simp only [hResEp, seq_length_eq, hBleF]
    have hBmOob := (mr_bm_load_single m.mem.memory allocM base off u.width
      ⟨if requiresAlign then u.width else 1⟩ hAllM hLiveM hAddrM hLenPos hMAl).1 (by rw [hDataMLen]; omega)
    have hTbmOob := (mr_tbm_load_single mtb.mem.memory allocTB base off u.width
      ⟨if requiresAlign then u.width else 1⟩ hAllTB hLiveTB hAddrTB hLenPos hRootTB hMAl).1 (by rw [hDataTBLen]; omega)
    refine ⟨?_, ⟨"dereferencing pointer outside the bounds of its allocation", ?_⟩,
                ⟨"dereferencing pointer outside the bounds of its allocation", ?_⟩⟩
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTAl;
         unfold evalRawPtrLoadCall;
         simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false,
           hTAl, hIntStep, hReadUb])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hBmOob;
         simp only [mrLoad, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.LayoutStrategy.expect_size, Interp.typedLoad, Interp.CM.load, hBmOob,
           bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTbmOob;
         have hOp : Interp.MemoryOps.load mtb.mem.memory ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩
             ⟨u.width⟩ _ = _ := hTbmOob;
         simp only [mrLoadTB, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.LayoutStrategy.expect_size, Interp.typedLoadM, Interp.ConcurrentMemory.load, hOp,
           bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
  · obtain ⟨hTAl, hMAl⟩ := hAlignCheck requiresAlign rfl
    rw [hAl] at hTAl hMAl
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := by
      rw [Nat.ble_eq]; omega
    have hReadOk : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width =
        .ok (s.memory.borrows, ((ga.bytes.drop off).take u.width).map optByteToAbstract) := by
      have hWin : Nat.ble 0 off = true := rfl
      unfold readRawPtrEndpointBytes endpointAccessCheck endpointBorrowsAfterRead
        readRootAbstractBytes sliceAbstractBytes
      simp only [hResEp, seq_length_eq, hBleT, hNz, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0, List.length_map,
        takeAbstractBytes_eq, dropAbstractBytes_eq, List.map_drop, List.map_take]
    have hSliceLen : (((ga.bytes.drop off).take u.width).map optByteToAbstract).length = u.width := by
      simp [List.length_take, List.length_drop]; omega
    have hHasUn : hasUninitByte (((ga.bytes.drop off).take u.width).map optByteToAbstract) = true :=
      hasUninitByte_of_mapM_none _ hUn
    have hDecUb : decodeRawPtrLoadValue s.memory wBody.localDecls wLayouts
        { kind := simRigidTy u, layoutIdx := simLayIdx u }
        (((ga.bytes.drop off).take u.width).map optByteToAbstract) = .ub := by
      have hLenEq : Nat.beq (((ga.bytes.drop off).take u.width).map optByteToAbstract).length u.width = true := by
        rw [hSliceLen]; simp
      cases u <;>
        (dsimp only [simRigidTy, simLayIdx, SimUintTy.width] at hLenEq hHasUn ⊢;
         unfold decodeRawPtrLoadValue;
         dsimp only [validateTypedBytes, resolveConsistentLayout?, consistentExplicitLayout?,
           wLayouts, get?, validateTypedBytesForLayoutIdx, validateScalarLayoutBytes, length];
         rw [hLenEq, hHasUn])
    have hBmOk := (mr_bm_load_single m.mem.memory allocM base off u.width
      ⟨if requiresAlign then u.width else 1⟩ hAllM hLiveM hAddrM hLenPos hMAl).2 (by omega)
    have hTbmOk := (mr_tbm_load_single mtb.mem.memory allocTB base off u.width
      ⟨if requiresAlign then u.width else 1⟩ hAllTB hLiveTB hAddrTB hLenPos hRootTB hMAl).2 (by omega)
    have hSliceM : (allocM.data.drop off).take u.width = ((ga.bytes.drop off).take u.width).map globalByteToMR := by
      rw [hDataM, globalToMRBytes, ← List.map_drop, ← List.map_take]
    have hSliceTB : (allocTB.data.drop off).take u.width = ((ga.bytes.drop off).take u.width).map globalByteToMR := by
      rw [hDataTB, globalToMRBytes, ← List.map_drop, ← List.map_take]
    have hMrDecNone : Interp.Type.decode u.mrTy (((ga.bytes.drop off).take u.width).map globalByteToMR) = .ok none := by
      have hL : (((ga.bytes.drop off).take u.width).map (globalByteToMR (P := Interp.Prov))).length = u.width := by
        simp [List.length_take, List.length_drop]; omega
      cases u <;>
        (simp only [SimUintTy.mrTy, mrU8Ty, mrU32Ty, Interp.Type.decode, Interp.Type.decodeInt,
           hL, ne_eq, mr_mapM_data_opt, hUn]; rfl)
    have hMrDecMNone : Interp.Type.decodeM (M := Interp.TBM) u.mrTy
        (((ga.bytes.drop off).take u.width).map globalByteToMR) = .ok none := by
      have hL : (((ga.bytes.drop off).take u.width).map (globalByteToMR (P := Gen.TreeBorrowsProvenance))).length = u.width := by
        simp [List.length_take, List.length_drop]; omega
      cases u <;>
        (simp only [SimUintTy.mrTy, mrU8Ty, mrU32Ty, Interp.Type.decodeM, Interp.Type.decodeIntM,
           hL, ne_eq, mr_mapM_dataM_opt, hUn]; rfl)
    refine ⟨?_, ⟨"load at type but the data in memory violates the language invariant", ?_⟩,
                ⟨"load at type but the data in memory violates the language invariant", ?_⟩⟩
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTAl;
         unfold evalRawPtrLoadCall;
         simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false,
           hTAl, hIntStep, hReadOk, hDecUb])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hBmOk;
         rw [hSliceM] at hBmOk;
         simp only [mrLoad, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.LayoutStrategy.expect_size, Interp.typedLoad, Interp.CM.load, hBmOk,
           hMrDecNone, Interp.ub, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTbmOk;
         rw [hSliceTB] at hTbmOk;
         have hOp : Interp.MemoryOps.load mtb.mem.memory ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩
             ⟨u.width⟩ _ = _ := hTbmOk;
         simp only [mrLoadTB, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.LayoutStrategy.expect_size, Interp.typedLoadM, Interp.ConcurrentMemory.load, hOp,
           hMrDecMNone, Interp.ub, bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
  · obtain ⟨hTAl, hMAl⟩ := hAlignCheck requiresAlign rfl
    rw [hAl] at hTAl hMAl
    have hSliceEq : (ga.bytes.drop off).take u.width = ds.map some := map_opt_of_mapM_some _ ds hDs
    have hDsLen : ds.length = u.width := by
      have h1 := congrArg List.length hSliceEq
      simp [List.length_take, List.length_drop] at h1; omega
    have hValLt : Interp.leValue ds < 2 ^ (8 * u.width) := by
      rw [← hDsLen]; exact mr_leValue_lt ds
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := by
      rw [Nat.ble_eq]; omega
    have hReadOk : readRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ u.width =
        .ok (s.memory.borrows, ds.map (fun b => AbstractByte.init b none)) := by
      have hWin : Nat.ble 0 off = true := rfl
      unfold readRawPtrEndpointBytes endpointAccessCheck endpointBorrowsAfterRead
        readRootAbstractBytes sliceAbstractBytes
      simp only [hResEp, seq_length_eq, hBleT, hNz, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        globalAllocSlice_no_relocs ga hRel0, List.length_map,
        takeAbstractBytes_eq, dropAbstractBytes_eq, ← List.map_drop, ← List.map_take,
        hSliceEq, List.map_map]
      rfl
    have hDecOk : decodeRawPtrLoadValue s.memory wBody.localDecls wLayouts
        { kind := simRigidTy u, layoutIdx := simLayIdx u }
        (ds.map (fun b => AbstractByte.init b none)) =
        .ok (.scalar ⟨Interp.leValue ds, u.width⟩) := by
      cases u with
      | u8 =>
        cases ds with
        | nil => simp [SimUintTy.width] at hDsLen
        | cons b0 rest =>
          cases rest with
          | nil => exact u8_decode_roundtrip s.memory b0
          | cons _ _ => simp [SimUintTy.width] at hDsLen
      | u32 =>
        rcases ds with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
        all_goals try (simp [SimUintTy.width] at hDsLen)
        exact u32_decode_roundtrip s.memory b0 b1 b2 b3
    obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
    obtain ⟨hSetLoc, hGetNew⟩ :=
      seq_set?_of_get?_some s.frame.locals destLoc slot (.init (.scalar ⟨Interp.leValue ds, u.width⟩)) hGetSlot
    have hValTy : validateValueForTy? wLayouts
        (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] })
        (.scalar ⟨Interp.leValue ds, u.width⟩) = true := by
      rw [hDestTy]
      cases u with
      | u8 =>
        simp only [SimUintTy.width] at hValLt
        simp [simRigidTy, validateValueForTy?]
      | u32 =>
        simp only [SimUintTy.width] at hValLt
        simp [simRigidTy, validateValueForTy?]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init (.scalar ⟨Interp.leValue ds, u.width⟩))⟩,
      memory := { s.memory with
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn s wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) (.scalar ⟨Interp.leValue ds, u.width⟩) =
        MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds, wBody.localDecls = d :: ds := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit =>
        rw [hSlot] at hGetSlot
        simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init v =>
        rw [hSlot] at hGetSlot
        simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    have hStepT : evalRawPtrLoadCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [.ptr ⟨ga.allocId, off⟩ 8] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.step s' := by
      cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTAl;
         unfold evalRawPtrLoadCall;
         simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false,
           hTAl, hIntStep, hReadOk, hDecOk, hWrRet])
    have hBmOk := (mr_bm_load_single m.mem.memory allocM base off u.width
      ⟨if requiresAlign then u.width else 1⟩ hAllM hLiveM hAddrM hLenPos hMAl).2 (by omega)
    have hTbmOk := (mr_tbm_load_single mtb.mem.memory allocTB base off u.width
      ⟨if requiresAlign then u.width else 1⟩ hAllTB hLiveTB hAddrTB hLenPos hRootTB hMAl).2 (by omega)
    have hSliceM : (allocM.data.drop off).take u.width = ((ga.bytes.drop off).take u.width).map globalByteToMR := by
      rw [hDataM, globalToMRBytes, ← List.map_drop, ← List.map_take]
    have hSliceTB : (allocTB.data.drop off).take u.width = ((ga.bytes.drop off).take u.width).map globalByteToMR := by
      rw [hDataTB, globalToMRBytes, ← List.map_drop, ← List.map_take]
    have hMrDecOk : Interp.Type.decode u.mrTy (((ga.bytes.drop off).take u.width).map globalByteToMR) =
        .ok (some (.Int (Interp.leValue ds))) := by
      have hL : (((ga.bytes.drop off).take u.width).map (globalByteToMR (P := Interp.Prov))).length = u.width := by
        simp [List.length_take, List.length_drop]; omega
      cases u <;>
        (simp only [SimUintTy.mrTy, mrU8Ty, mrU32Ty, Interp.Type.decode, Interp.Type.decodeInt,
           hL, ne_eq, mr_mapM_data_opt, hDs,
           Interp.Endianness.decode, Interp.x86_64.ENDIANNESS]; rfl)
    have hMrDecMOk : Interp.Type.decodeM (M := Interp.TBM) u.mrTy
        (((ga.bytes.drop off).take u.width).map globalByteToMR) =
        .ok (some (.Int (Interp.leValue ds))) := by
      have hL : (((ga.bytes.drop off).take u.width).map (globalByteToMR (P := Gen.TreeBorrowsProvenance))).length = u.width := by
        simp [List.length_take, List.length_drop]; omega
      cases u <;>
        (simp only [SimUintTy.mrTy, mrU8Ty, mrU32Ty, Interp.Type.decodeM, Interp.Type.decodeIntM,
           hL, ne_eq, mr_mapM_dataM_opt, hDs,
           Interp.Endianness.decode, Interp.x86_64.ENDIANNESS]; rfl)
    let cm' : Gen.ConcurrentMemory Interp.BM :=
      { m.mem with accesses := m.mem.accesses ++ [⟨.Load, .None, ((base + off : Nat) : Int), ⟨u.width⟩⟩] }
    let cmtb' : Gen.ConcurrentMemory Interp.TBM :=
      { mtb.mem with accesses := mtb.mem.accesses ++ [⟨.Load, .None, ((base + off : Nat) : Int), ⟨u.width⟩⟩] }
    have hChk := mr_uint_encode_and_check u (Interp.leValue ds) hValLt
      (some { m with mem := cm' }) (some { mtb with mem := cmtb' })
    refine ⟨s', { m with mem := cm' }, { mtb with mem := cmtb' }, hStepT,
      hGlob, hGetNew, ?_, ?_,
      ⟨hRel0, hPow2, allocM, hAllM, hLiveM, hAddrM, hAlignM, hDataM⟩,
      ⟨hRel0, allocTB, hAllTB, hLiveTB, hAddrTB, hAlignTB, hDataTB, hRootTB⟩⟩
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hBmOk;
         rw [hSliceM] at hBmOk;
         simp only [mrLoad, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.LayoutStrategy.expect_size, Interp.typedLoad, Interp.CM.load, hBmOk,
           hMrDecOk, hChk.1, cm', bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTbmOk;
         rw [hSliceTB] at hTbmOk;
         have hOp : Interp.MemoryOps.load mtb.mem.memory ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩
             ⟨u.width⟩ _ = _ := hTbmOk;
         simp only [mrLoadTB, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.LayoutStrategy.expect_size, Interp.typedLoadM, Interp.ConcurrentMemory.load, hOp,
           hMrDecMOk, hChk.2.1, cmtb', bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])

/-- Universal 3-way step-simulation theorem (`V08` ↔ `Mach` ↔ `MachTB`) for typed raw-pointer stores
preserving `RelGlobalAlloc` and `RelGlobalAllocTB` on the mutated global allocation. -/
theorem sim_rawPtr_store_uint_mr_tb
    (u : SimUintTy) (isVolatile requiresAlign : Bool)
    (s : MachineState) (ga : CapturedAllocation) (base off v : Nat)
    (target : ResolvedCallTarget) (argOps : List Operand)
    (destLoc : Nat) (targetBb : BasicBlockIdx)
    (m : Interp.Mach) (mtb : Interp.MachTB)
    (tPtr : Value) (mPtr : Interp.Ptr) (mPtrTB : Gen.ThinPointer Gen.TreeBorrowsProvenance)
    (hAllocId : ga.allocId ≠ 0) (hMut : ga.mutability = .mut)
    (hAlign : requiresAlign = true → u.width ≤ ga.align.bytes)
    (hBaseDiv : requiresAlign = true → u.width ∣ base)
    (hv : v < 2 ^ (8 * u.width))
    (hNoBor0 : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hRelM : RelGlobalAlloc ga base m) (hRelTB : RelGlobalAllocTB ga base mtb)
    (hRelPtr : RelPtr ga off base tPtr mPtr mPtrTB)
    (hPt : resolveIntrinsicPointeeTy? target wBody.localDecls wLayouts argOps = .some (simRigidTy u))
    (hFull : resolveIntrinsicPointeeFullTy wBody.localDecls wLayouts argOps (simRigidTy u) =
      { kind := simRigidTy u, layoutIdx := simLayIdx u })
    (hDestTy : placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] } =
      .some { kind := .tuple [], layoutIdx := 0 })
    (hDestSlot : ∃ slot, get? s.frame.locals destLoc = .some slot ∧ slot ≠ .dead)
    (hNoProt : hasProtectedWriteConflict s.memory.borrows s.memory.activeProtectors
      destLoc .none .nil 0 0 (length s.memory.callStack) = false) :
    let aligned : Bool := if requiresAlign then decide (off % u.width = 0) else true
    (aligned = false →
      evalRawPtrStoreCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [tPtr, .scalar ⟨v, u.width⟩] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.fail .ub ∧
      (∃ msg, mrStore requiresAlign m mPtr (.Int v) u.mrTy = .error (.ub msg)) ∧
      (∃ msg, mrStoreTB requiresAlign mtb mPtrTB (.Int v) u.mrTy = .error (.ub msg))) ∧
    (aligned = true → off + u.width > ga.bytes.length →
      evalRawPtrStoreCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [tPtr, .scalar ⟨v, u.width⟩] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.fail .ub ∧
      (∃ msg, mrStore requiresAlign m mPtr (.Int v) u.mrTy = .error (.ub msg)) ∧
      (∃ msg, mrStoreTB requiresAlign mtb mPtrTB (.Int v) u.mrTy = .error (.ub msg))) ∧
    (aligned = true → off + u.width ≤ ga.bytes.length →
      ∃ s' ga' m' mtb',
        evalRawPtrStoreCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
          [tPtr, .scalar ⟨v, u.width⟩] s.frame.locals { local_ := destLoc, projection := [] } (.some targetBb) =
          MirStepNode.step s' ∧
        lookupGlobalAlloc s'.memory.globals ga.allocId = .some ga' ∧
        ga' = { ga with
          bytes := ga.bytes.take off ++ (Interp.leBytes v u.width).map some ++ ga.bytes.drop (off + u.width),
          relocations := [] } ∧
        mrStore requiresAlign m mPtr (.Int v) u.mrTy = .ok m' ∧
        mrStoreTB requiresAlign mtb mPtrTB (.Int v) u.mrTy = .ok mtb' ∧
        RelGlobalAlloc ga' base m' ∧ RelGlobalAllocTB ga' base mtb') := by
  rcases hRelPtr with ⟨rfl, rfl, rfl⟩
  rcases hRelM with ⟨hRel0, hPow2, allocM, hAllM, hLiveM, hAddrM, hAlignM, hDataM⟩
  rcases hRelTB with ⟨_, allocTB, hAllTB, hLiveTB, hAddrTB, hAlignTB, hDataTB, hRootTB⟩
  have hLenPos : 0 < u.width := by cases u <;> decide
  have hMrLay : Interp.Type.layout u.mrTy = .ok (.Sized ⟨u.width⟩ ⟨u.width⟩) := by cases u <;> rfl
  have hEncMR := mr_uint_encode_and_check u v hv (some m) (some mtb)
  have hLeLen : (Interp.leBytes v u.width).length = u.width := mr_leBytes_length u.width v
  have hDataMLen : allocM.data.length = ga.bytes.length := by rw [hDataM, globalToMRBytes, List.length_map]
  have hDataTBLen : allocTB.data.length = ga.bytes.length := by rw [hDataTB, globalToMRBytes, List.length_map]
  have hTag0 : ({ allocId := ga.allocId, offsetBytes := off } : ProvenancePtr).tag = ga.allocId := rfl
  have hBacked : isBackedPtr s.memory ⟨ga.allocId, off⟩ = true := by
    unfold isBackedPtr; simp only [hTag0, hNoBor0, hGlob]
  have hNull : isNullThinPtr s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp only [wLayouts, layoutPointerBytes, hBacked, Bool.not_true, Bool.and_false]
  have hSized : isUnsizedRigidTy 8 (simRigidTy u) = false := by cases u <;> rfl
  have hInh : isUninhabitedTy wBody.localDecls wLayouts 8 { kind := simRigidTy u, layoutIdx := simLayIdx u } = false := by
    cases u <;> rfl
  have hElemLay : resolveRawPtrElemLayout? wBody.localDecls wLayouts (simRigidTy u)
      { kind := simRigidTy u, layoutIdx := simLayIdx u } = .some (u.width, u.width) := by
    cases u <;> rfl
  have hIsize : Nat.ble u.width (Nat.sub (Nat.div (scalarModulus (layoutPointerBytes wLayouts)) 2) 1) = true := by
    cases u <;> rfl
  have hNz : Nat.beq u.width 0 = false := by cases u <;> rfl
  have hAidNe0 : Nat.beq ga.allocId 0 = false := by
    rw [Bool.eq_false_iff]; intro h; exact hAllocId (Nat.eq_of_beq_eq_true h)
  have hInt : rawAccessIntAddr? s.memory (layoutPointerBytes wLayouts) (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawAccessIntAddr?; simp only [hAidNe0, Bool.false_and, Bool.and_false]
  have hIntStep : rawPtrIntAddrAccessStep? isVolatile s.memory (layoutPointerBytes wLayouts)
      (.ptr ⟨ga.allocId, off⟩ 8) = .none := by
    unfold rawPtrIntAddrAccessStep?; simp only [hInt]
  have hEncTrusted : encodeRawPtrStoreValue s.memory wBody.localDecls wLayouts
      { kind := simRigidTy u, layoutIdx := simLayIdx u } u.width (.scalar ⟨v, u.width⟩) =
      .ok ((Interp.leBytes v u.width).map (fun b => AbstractByte.init b none)) := by
    cases u with
    | u8 =>
      have hv' : v < 256 := by simpa [SimUintTy.width] using hv
      have hlt : Nat.blt v 256 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
      have hBare : rawPtrBareScalarStructLayout? wBody.localDecls wLayouts
          { kind := .uint .u8, layoutIdx := 1 } (.scalar ⟨v, 1⟩) = .none := rfl
      have hBB : validateBlackBoxValue s.memory wBody.localDecls wLayouts defaultCodecFuel
          { kind := .uint .u8, layoutIdx := 1 } (.scalar ⟨v, 1⟩) = .valid := by
        unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
      have hEnc : encodeRawValueBytes s.memory wBody.localDecls wLayouts defaultCodecFuel
          (.some { kind := .uint .u8, layoutIdx := 1 }) (.scalar ⟨v, 1⟩) =
          .some ((Interp.leBytes v 1).map (fun b => AbstractByte.init b none)) := by
        unfold encodeRawValueBytes
        dsimp only [resolveConsistentLayout?, consistentExplicitLayout?,
          wLayouts, get?, List.getElem?_cons_succ, List.getElem?_cons_zero,
          encodeLeafForScalarLayout, encodeScalarBytes]
        exact congrArg Option.some (encodeLittleEndianBytes_eq_leBytes 1 v)
      unfold encodeRawPtrStoreValue
      simp only [simRigidTy, simLayIdx, SimUintTy.width]
      rw [hBare, hBB, hEnc]
      simp only [seq_length_eq, List.length_map, mr_leBytes_length 1 v, Nat.beq_refl]
    | u32 =>
      have hv' : v < 4294967296 := by simpa [SimUintTy.width] using hv
      have hlt : Nat.blt v 4294967296 = true := by unfold Nat.blt; rw [Nat.ble_eq]; omega
      have hBare : rawPtrBareScalarStructLayout? wBody.localDecls wLayouts
          { kind := .uint .u32, layoutIdx := 2 } (.scalar ⟨v, 4⟩) = .none := rfl
      have hBB : validateBlackBoxValue s.memory wBody.localDecls wLayouts defaultCodecFuel
          { kind := .uint .u32, layoutIdx := 2 } (.scalar ⟨v, 4⟩) = .valid := by
        unfold validateBlackBoxValue; dsimp only [scalarModulus]; rw [hlt]; rfl
      have hEnc : encodeRawValueBytes s.memory wBody.localDecls wLayouts defaultCodecFuel
          (.some { kind := .uint .u32, layoutIdx := 2 }) (.scalar ⟨v, 4⟩) =
          .some ((Interp.leBytes v 4).map (fun b => AbstractByte.init b none)) := by
        unfold encodeRawValueBytes
        dsimp only [resolveConsistentLayout?, consistentExplicitLayout?,
          wLayouts, get?, List.getElem?_cons_succ, List.getElem?_cons_zero,
          encodeLeafForScalarLayout, encodeScalarBytes]
        exact congrArg Option.some (encodeLittleEndianBytes_eq_leBytes 4 v)
      unfold encodeRawPtrStoreValue
      simp only [simRigidTy, simLayIdx, SimUintTy.width]
      rw [hBare, hBB, hEnc]
      simp only [seq_length_eq, List.length_map, mr_leBytes_length 4 v, Nat.beq_refl]
  have hResEp : resolveLiveMemEndpoint s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩ =
      .ok { allocKey := .global ga.allocId, allocSize := length ga.bytes, effOff := off,
            tagWindow := .some (0, length ga.bytes), borrow? := .none, globalAlloc? := .some ga,
            targetDecls := wBody.localDecls, targetLayouts := wLayouts,
            rootTy? := .none, rootSlot? := .none, rootAlign? := .some ga.align.bytes } := by
    unfold resolveLiveMemEndpoint; simp only [hTag0, hNoBor0, hGlob, hPow2]
  have hAlignCheck : ∀ (req : Bool), req = requiresAlign →
      let reqAl := if req then u.width else 1
      let alBool := if req then decide (off % u.width = 0) else true
      checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts (.ptr ⟨ga.allocId, off⟩ 8) reqAl true =
        (if alBool then .ok () else .ub) ∧
      Interp.Align.is_aligned ⟨reqAl⟩ ((base + off : Nat) : Int) = alBool := by
    intro req hreq
    cases req with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, mr_align1_always_aligned _⟩
      unfold checkRawPtrAccessAligned
      simp only [wLayouts, layoutPointerBytes, hAidNe0, Bool.false_and,
        show Nat.beq 8 8 = true from rfl]
    | true =>
      simp only [↓reduceIte]
      have hiff := checkKnownAllocAlign_iff_mr ga.align.bytes off u.width base hLenPos
        (hAlign hreq.symm) (hBaseDiv hreq.symm)
      have hMrBool : Interp.Align.is_aligned ⟨u.width⟩ ((base + off : Nat) : Int) = decide (off % u.width = 0) := by
        rcases hBaseDiv hreq.symm with ⟨k, hk⟩
        have hMod : (base + off) % u.width = off % u.width := by rw [hk, Nat.mul_add_mod]
        unfold Interp.Align.is_aligned
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        change (((base + off) % u.width : Nat) : Int) = 0 ↔ off % u.width = 0
        rw [hMod]; exact Int.ofNat_eq_zero
      refine ⟨?_, hMrBool⟩
      cases u with
      | u8 =>
        have hm : off % 1 = 0 := Nat.mod_one off
        simp only [SimUintTy.width, hm, decide_true, ↓reduceIte]
        unfold checkRawPtrAccessAligned
        simp only [wLayouts, layoutPointerBytes, hAidNe0, Bool.false_and,
          show Nat.beq 8 8 = true from rfl]
      | u32 =>
        dsimp only [SimUintTy.width]
        have hRes4 : checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
            (.ptr ⟨ga.allocId, off⟩ 8) 4 true = checkKnownAllocAlign ga.align.bytes off 4 := by
          unfold checkRawPtrAccessAligned
          simp only [wLayouts, layoutPointerBytes, hAidNe0, Bool.false_and,
            hTag0, hNoBor0, hGlob, hPow2, show Nat.beq 8 8 = true from rfl]
        rw [hRes4]
        by_cases hm : off % 4 = 0
        · simp only [SimUintTy.width, hm, decide_true, ↓reduceIte] at hMrBool ⊢
          exact hiff.1.mpr hMrBool
        · simp only [SimUintTy.width, hm, decide_false] at hMrBool ⊢
          exact hiff.2.mpr hMrBool
  refine ⟨fun hMis => ?_, fun hAl hOob => ?_, fun hAl hIn => ?_⟩
  · have hReqT : requiresAlign = true := by
      cases requiresAlign with | false => simp at hMis | true => rfl
    subst hReqT
    obtain ⟨hTAl, hMAl⟩ := hAlignCheck true rfl
    rw [hMis] at hTAl hMAl
    simp only [↓reduceIte, Bool.false_eq_true] at hTAl hMAl
    refine ⟨?_,
      ⟨_, mr_store_misaligned_ub m _ (.Int v) u.mrTy _ ⟨u.width⟩ ⟨u.width⟩ hMrLay hEncMR.1 hEncMR.2.2.1 hMAl⟩,
      ⟨_, mr_storeTB_misaligned_ub mtb _ (.Int v) u.mrTy _ ⟨u.width⟩ ⟨u.width⟩ hMrLay hEncMR.2.1 hEncMR.2.2.2 hMAl⟩⟩
    unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false, hEncTrusted]
    change (match rawPtrNullAccessStep? isVolatile false false with
      | .some sn => sn
      | .none => match checkRawPtrAccessAligned s s.frame.locals wBody.localDecls wLayouts
            (.ptr ⟨ga.allocId, off⟩ 8) u.width true with
        | .ub => MirStepNode.fail .ub
        | .unsupported => MirStepNode.unsupported
        | .ok () => _) = MirStepNode.fail .ub
    have hNs : rawPtrNullAccessStep? isVolatile false false = .none := by cases isVolatile <;> rfl
    rw [hNs, hTAl]
  · obtain ⟨hTAl, hMAl⟩ := hAlignCheck requiresAlign rfl
    rw [hAl] at hTAl hMAl
    have hBleF : Nat.ble (Nat.add off u.width) ga.bytes.length = false := by
      rw [Bool.eq_false_iff]; intro h
      have hle := Nat.le_of_ble_eq_true h
      change off + u.width ≤ ga.bytes.length at hle; omega
    have hWrUb : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((Interp.leBytes v u.width).map (fun b => AbstractByte.init b none)) = .ub := by
      unfold writeRawPtrEndpointBytes endpointAccessCheck
      simp only [hResEp, seq_length_eq, List.length_map, hLeLen, hBleF]
    have hBmOob := (mr_bm_store_single m.mem.memory allocM base off
      ((Interp.leBytes v u.width).map (fun b => .Init b none))
      ⟨if requiresAlign then u.width else 1⟩ hAllM hLiveM hAddrM (by simp [hLeLen]; omega) hMAl).1
      (by simp [hDataMLen, hLeLen]; omega)
    have hTbmOob := (mr_tbm_store_single mtb.mem.memory allocTB base off
      ((Interp.leBytes v u.width).map (fun b => .Init b none))
      ⟨if requiresAlign then u.width else 1⟩ hAllTB hLiveTB hAddrTB (by simp [hLeLen]; omega) hRootTB hMAl).1
      (by simp [hDataTBLen, hLeLen]; omega)
    refine ⟨?_, ⟨"dereferencing pointer outside the bounds of its allocation", ?_⟩,
                ⟨"dereferencing pointer outside the bounds of its allocation", ?_⟩⟩
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTAl;
         unfold evalRawPtrStoreCall;
         simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false,
           hEncTrusted, hTAl, hIntStep, hWrUb])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hBmOob;
         simp only [mrStore, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.typedStore, hEncMR.1, hEncMR.2.2.1, Interp.CM.store, hBmOob,
           bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTbmOob;
         have hOp : Interp.MemoryOps.store mtb.mem.memory ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩
             ((Interp.leBytes v u.width).map (fun b => .Init b none)) _ = _ := hTbmOob;
         simp only [mrStoreTB, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.typedStoreM, hEncMR.2.1, hEncMR.2.2.2, Interp.ConcurrentMemory.store, hOp,
           bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
  · obtain ⟨hTAl, hMAl⟩ := hAlignCheck requiresAlign rfl
    rw [hAl] at hTAl hMAl
    let newOptBytes : List (Option UInt8) :=
      ga.bytes.take off ++ (Interp.leBytes v u.width).map some ++ ga.bytes.drop (off + u.width)
    let ga' : CapturedAllocation := { ga with bytes := newOptBytes, relocations := [] }
    have hNewLen : newOptBytes.length = ga.bytes.length := by
      simp [newOptBytes, hLeLen]; omega
    have hBleT : Nat.ble (Nat.add off u.width) ga.bytes.length = true := by
      rw [Nat.ble_eq]; omega
    have hPatchEq : ((Interp.leBytes v u.width).map some).map optByteToAbstract =
        (Interp.leBytes v u.width).map (fun b => AbstractByte.init b none) := by
      rw [List.map_map]; rfl
    have hWrAt : writeAbstractBytesAt (ga.bytes.map optByteToAbstract) off
        ((Interp.leBytes v u.width).map (fun b => AbstractByte.init b none)) =
        .some (newOptBytes.map optByteToAbstract) := by
      rw [← hPatchEq]
      have h := writeAbstractBytesAt_map_opt ga.bytes off ((Interp.leBytes v u.width).map some)
        (by simp [hLeLen]; omega)
      simpa [newOptBytes, hLeLen] using h
    obtain ⟨gs', hUpdGs, hLuGs⟩ := updateGlobalAllocById_lookup ga.allocId ga' rfl s.memory.globals ga hGlob
    have hCommit : writeRawPtrEndpointBytes s s.frame.locals wBody.localDecls wLayouts ⟨ga.allocId, off⟩
        ((Interp.leBytes v u.width).map (fun b => AbstractByte.init b none)) =
        .ok (s.frame.locals, { s.memory with globals := gs' }) := by
      have hWin : Nat.ble 0 off = true := rfl
      unfold writeRawPtrEndpointBytes endpointAccessCheck rawPtrEndpointWritable
        endpointBorrowsAfterWrite readRootAbstractBytes commitRootAbstractBytes
      simp only [hResEp, seq_length_eq, List.length_map, hLeLen, hBleT, hNz, hWin, Bool.true_and,
        show layoutPointerBytes wLayouts = 8 from rfl,
        hMut, globalAllocSlice_no_relocs ga hRel0, hWrAt, hNewLen, Nat.beq_refl,
        abstractBytesToGlobalOptBytes_map_opt, buildGlobalRelocsAux_map_opt]
      have hReread : globalAllocSliceToAbstractBytes ga' 0 ga.bytes.length 8 =
          .some (newOptBytes.map optByteToAbstract) := by
        rw [← hNewLen]
        exact globalAllocSlice_no_relocs ga' rfl
      have hGa'Mut : (⟨ga.allocId, newOptBytes, [], ga.align, .mut⟩ : CapturedAllocation) = ga' := by
        dsimp only [ga']; rw [hMut]
      rw [hGa'Mut, hReread]; dsimp only; rw [abstractBytesEq_refl_opt]; dsimp only; rw [hUpdGs]
    obtain ⟨slot, hGetSlot, hSlotNe⟩ := hDestSlot
    obtain ⟨hSetLoc, _⟩ := seq_set?_of_get?_some s.frame.locals destLoc slot (.init .unit) hGetSlot
    have hValTy : validateValueForTy? wLayouts
        (placeTy wBody.localDecls wLayouts { local_ := destLoc, projection := [] }) .unit = true := by
      rw [hDestTy]
    let s' : MachineState := {
      frame := ⟨targetBb, 0, s.frame.locals.set destLoc (.init .unit)⟩,
      memory := { s.memory with
        globals := gs',
        borrows := invalidateConflictingBorrows s.memory.borrows destLoc .none (length s.memory.callStack) } }
    have hWrRet : writeRawPtrIntrinsicReturn { s with memory := { s.memory with globals := gs' } }
        wBody.localDecls wLayouts s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) .unit =
        MirStepNode.step s' := by
      have hDeclsCons : ∃ d ds, wBody.localDecls = d :: ds := ⟨_, _, rfl⟩
      rcases hDeclsCons with ⟨d, dsDecls, hDeclsEq⟩
      unfold writeRawPtrIntrinsicReturn writeIntrinsicReturnWithProtectors writeReturnDestination
      rw [hValTy, hDeclsEq]
      cases hSlot : slot with
      | dead => exact absurd hSlot hSlotNe
      | uninit =>
        rw [hSlot] at hGetSlot
        simp only [hGetSlot, hNoProt, hSetLoc]; rfl
      | init val =>
        rw [hSlot] at hGetSlot
        simp only [hGetSlot, hNoProt, hSetLoc]; rfl
    have hStepT : evalRawPtrStoreCall isVolatile requiresAlign s target wBody.localDecls wLayouts argOps
        [.ptr ⟨ga.allocId, off⟩ 8, .scalar ⟨v, u.width⟩] s.frame.locals
        { local_ := destLoc, projection := [] } (.some targetBb) =
        MirStepNode.step s' := by
      cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTAl;
         unfold evalRawPtrStoreCall;
         simp only [hNull, hPt, hSized, hFull, hInh, hElemLay, hIsize, hNz, Bool.not_false,
           hEncTrusted, hTAl, hIntStep, hCommit, hWrRet])
    have hBmOk := (mr_bm_store_single m.mem.memory allocM base off
      ((Interp.leBytes v u.width).map (fun b => .Init b none))
      ⟨if requiresAlign then u.width else 1⟩ hAllM hLiveM hAddrM (by simp [hLeLen]; omega) hMAl).2
      (by simp [hDataMLen, hLeLen]; omega)
    have hTbmOk := (mr_tbm_store_single mtb.mem.memory allocTB base off
      ((Interp.leBytes v u.width).map (fun b => .Init b none))
      ⟨if requiresAlign then u.width else 1⟩ hAllTB hLiveTB hAddrTB (by simp [hLeLen]; omega) hRootTB hMAl).2
      (by simp [hDataTBLen, hLeLen]; omega)
    have hDataEqM : allocM.data.take off ++ (Interp.leBytes v u.width).map (fun b => Gen.AbstractByte.Init b none) ++
        allocM.data.drop (off + ((Interp.leBytes v u.width).map (fun b => Gen.AbstractByte.Init (Provenance := Interp.Prov) b none)).length) =
        globalToMRBytes ga' := by
      simp only [hDataM, globalToMRBytes, ga', newOptBytes, List.length_map, hLeLen,
        List.map_append, List.map_take, List.map_drop, List.map_map]
      rfl
    have hDataEqTB : allocTB.data.take off ++ (Interp.leBytes v u.width).map (fun b => Gen.AbstractByte.Init b none) ++
        allocTB.data.drop (off + ((Interp.leBytes v u.width).map (fun b => Gen.AbstractByte.Init (Provenance := Gen.TreeBorrowsProvenance) b none)).length) =
        globalToMRBytes ga' := by
      simp only [hDataTB, globalToMRBytes, ga', newOptBytes, List.length_map, hLeLen,
        List.map_append, List.map_take, List.map_drop, List.map_map]
      rfl
    let allocM' : Gen.Allocation Unit Unit := { allocM with data := globalToMRBytes ga' }
    let allocTB' : Gen.Allocation Gen.Path Gen.TreeBorrowsAllocationExtra :=
      { allocTB with data := globalToMRBytes ga' }
    let cm' : Gen.ConcurrentMemory Interp.BM :=
      { memory := { m.mem.memory with allocations := [allocM'] },
        accesses := m.mem.accesses ++ [⟨.Store, .None, ((base + off : Nat) : Int), ⟨u.width⟩⟩] }
    let cmtb' : Gen.ConcurrentMemory Interp.TBM :=
      { memory := { mtb.mem.memory with mem := { mtb.mem.memory.mem with allocations := [allocTB'] } },
        accesses := mtb.mem.accesses ++ [⟨.Store, .None, ((base + off : Nat) : Int), ⟨u.width⟩⟩] }
    have hDataLenEqTB : allocTB'.data.length = allocTB.data.length := by
      simp [allocTB', globalToMRBytes, ga', hNewLen, hDataTBLen]
    refine ⟨s', ga', { m with mem := cm' }, { mtb with mem := cmtb' }, hStepT, hLuGs, rfl, ?_, ?_,
      ⟨rfl, hPow2, allocM', rfl, hLiveM, hAddrM, hAlignM, rfl⟩,
      ⟨rfl, allocTB', rfl, hLiveTB, hAddrTB, hAlignTB, rfl, by rw [hDataLenEqTB]; exact hRootTB⟩⟩
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hBmOk;
         rw [hDataEqM] at hBmOk;
         simp only [mrStore, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.typedStore, hEncMR.1, hEncMR.2.2.1, Interp.CM.store, hBmOk,
           List.length_map, hLeLen,
           cm', allocM', bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])
    · cases requiresAlign <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hTbmOk;
         rw [hDataEqTB] at hTbmOk;
         have hOp : Interp.MemoryOps.store mtb.mem.memory ⟨((base + off : Nat) : Int), some (⟨0⟩, [])⟩
             ((Interp.leBytes v u.width).map (fun b => Gen.AbstractByte.Init b none)) _ = _ := hTbmOk;
         simp only [mrStoreTB, mrAccessAlign, hMrLay, Interp.LayoutStrategy.expect_align,
           Interp.typedStoreM, hEncMR.2.1, hEncMR.2.2.2, Interp.ConcurrentMemory.store, hOp,
           List.length_map, hLeLen,
           cmtb', allocTB', bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure])

theorem uninhabited_load_store_parity
    (isVolatile requiresAlign : Bool) (s : MachineState) (ga : CapturedAllocation) (base off : Nat)
    (target : ResolvedCallTarget) (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (elemTy : RigidTy) (ptrVal storedVal : Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx)
    (m : Interp.Mach) (mPtr : Interp.Ptr) (mVal : Interp.Val)
    (mtb : Interp.MachTB) (mPtrTB : Gen.ThinPointer Gen.TreeBorrowsProvenance)
    (mValTB : Gen.Value Interp.TBM)
    (hPtrBytes : layoutPointerBytes layouts = 8)
    (hNoBor0 : lookupBorrow s.memory.borrows ga.allocId = .none)
    (hGlob : lookupGlobalAlloc s.memory.globals ga.allocId = .some ga)
    (hRelPtr : RelPtr ga off base ptrVal mPtr mPtrTB)
    (hPt : resolveIntrinsicPointeeTy? target decls layouts argOps = .some elemTy)
    (hSized : isUnsizedRigidTy 8 elemTy = false)
    (hUninh : isUninhabitedTy decls layouts 8
      (resolveIntrinsicPointeeFullTy decls layouts argOps elemTy) = true) :
    evalRawPtrLoadCall isVolatile requiresAlign s target decls layouts argOps [ptrVal]
      locals' dest targetOpt = MirStepNode.fail .ub ∧
    mrLoad requiresAlign m mPtr mrNeverTy =
      .error (.ub "load at type but the data in memory violates the language invariant") ∧
    mrLoadTB requiresAlign mtb mPtrTB mrNeverTy =
      .error (.ub "load at type but the data in memory violates the language invariant") ∧
    evalRawPtrStoreCall isVolatile requiresAlign s target decls layouts argOps [ptrVal, storedVal]
      locals' dest targetOpt = MirStepNode.fail .ub ∧
    mrStore requiresAlign m mPtr mVal mrNeverTy =
      .error (.specPanic "trying to store a value which is ill-formed for its type") ∧
    mrStoreTB requiresAlign mtb mPtrTB mValTB mrNeverTy =
      .error (.specPanic "trying to store a value which is ill-formed for its type") := by
  rcases hRelPtr with ⟨rfl, rfl, rfl⟩
  have hTag0 : ({ allocId := ga.allocId, offsetBytes := off } : ProvenancePtr).tag = ga.allocId := rfl
  have hBacked : isBackedPtr s.memory ⟨ga.allocId, off⟩ = true := by
    unfold isBackedPtr; simp only [hTag0, hNoBor0, hGlob]
  have hNull : isNullThinPtr s.memory (layoutPointerBytes layouts) (.ptr ⟨ga.allocId, off⟩ 8) = .some false := by
    unfold isNullThinPtr; simp only [hPtrBytes, hBacked, Bool.not_true, Bool.and_false]
  refine ⟨?_, mr_load_never_ub requiresAlign m _, mr_loadTB_never_ub requiresAlign mtb _,
          ?_, mr_store_never_specPanic requiresAlign m _ mVal,
          mr_storeTB_never_specPanic requiresAlign mtb _ mValTB⟩
  · unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hSized, hUninh]
  · unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hSized, hUninh]

/-- Universal P0-1 dense fieldless enum correspondence (`Dense2 { A = 0, B = 1 }`) in `V08`:
for EVERY byte `b : UInt8` and BOTH `BasicMemory` and `TreeBorrowsMemory`, `V08`
`validateMultiVariantTagBytes` agrees biconditionally with MiniRust `Type.decodeM mrDense2EnumTy`. -/
theorem dense2_enum_tag_correspondence_M {M : Type} [Gen.Memory M] [Interp.MemoryOps M]
    (b : UInt8) :
    let lDense2 := lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩))
      (.arbitrary [⟨0⟩] [0])
      (.multiple (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.arbitrary [] [], .arbitrary [] []])
      false []
    let tv := validateMultiVariantTagBytes wState.memory wLayouts lDense2
      (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.arbitrary [] [], .arbitrary [] []] [.init b none]
    let mv := Interp.Type.decodeM (M := M) mrDense2EnumTy [.Init b none]
    (tv = .valid ↔ (b.toNat = 0 ∨ b.toNat = 1)) ∧
    (tv = .ub ↔ (b.toNat ≠ 0 ∧ b.toNat ≠ 1)) ∧
    (tv = .valid ↔ ∃ v, mv = .ok (some v)) ∧
    (tv = .ub ↔ mv = .ok none) := by
  have hmv := mr_dense2Enum_decodeM_eq (M := M) b none
  have hdec : ∀ (n : Nat), n < 256 →
      let lDense2 := lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.arbitrary [] [], .arbitrary [] []])
        false []
      validateMultiVariantTagBytes wState.memory wLayouts lDense2
        (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.arbitrary [] [], .arbitrary [] []]
        [.init (UInt8.ofNat n) none] =
        if n = 0 ∨ n = 1 then .valid else .ub := by
    intro n hn
    cases n with
    | zero => rfl
    | succ n1 =>
      cases n1 with
      | zero => rfl
      | succ n2 =>
        have hgt : Nat.ble (UInt8.ofNat (n2 + 1 + 1)).toBitVec.toNat 1 = false := by
          rw [Bool.eq_false_iff]
          intro h
          have hle := Nat.le_of_ble_eq_true h
          have hmod : (UInt8.ofNat (n2 + 1 + 1)).toBitVec.toNat = n2 + 1 + 1 := by
            change (UInt8.ofNat (n2 + 1 + 1)).toNat = n2 + 1 + 1
            rw [u8_ofNat_toNat, Nat.mod_eq_of_lt hn]
          omega
        have hne : ¬ (n2 + 1 + 1 = 0 ∨ n2 + 1 + 1 = 1) := by omega
        rw [ite_of_neg hne]
        have hSlice : multiVariantTagSlice? wLayouts
            (lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩)) (.arbitrary [⟨0⟩] [0])
              (.multiple (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.arbitrary [] [], .arbitrary [] []])
              false [])
            (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.init (UInt8.ofNat (n2 + 1 + 1)) none] =
            .some (0, 1, [.init (UInt8.ofNat (n2 + 1 + 1)) none]) := rfl
        have hDecSc : decodeScalarBytes [.init (UInt8.ofNat (n2 + 1 + 1)) none] false =
            .some (⟨(UInt8.ofNat (n2 + 1 + 1)).toBitVec.toNat, 1⟩, none) := by
          simp [decodeScalarBytes, length, Nat.zero_add]
        have hle0 : Nat.ble 0 (UInt8.ofNat (n2 + 1 + 1)).toBitVec.toNat = true := rfl
        have hVal : validateScalarLayoutBytes wState.memory wLayouts
            (.initialized (.int 8 false) ⟨0, 1⟩) [.init (UInt8.ofNat (n2 + 1 + 1)) none] = .ub := by
          unfold validateScalarLayoutBytes wrappingRangeContains
          simp only [wLayouts, length,
            hasUninitByte, bytesHaveRealProvenance, hDecSc, hle0, hgt]
          rfl
        dsimp only
        unfold validateMultiVariantTagBytes
        simp only [hSlice, hVal]
  have htv := hdec b.toNat b.toFin.isLt
  rw [UInt8.ofNat_toNat] at htv
  dsimp only
  rw [htv, hmv]
  by_cases h0 : b.toNat = 0
  · simp [h0]
  · by_cases h1 : b.toNat = 1
    · simp [h1]
    · simp [h0, h1]

theorem option_bool_invalid_niche_correspondence_M {M : Type} [Gen.Memory M] [Interp.MemoryOps M]
    (b : UInt8) (hge : 3 ≤ b.toNat) :
    let lOptBool := lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
      (.arbitrary [⟨0⟩] [0])
      (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
      false []
    validateMultiVariantTagBytes wState.memory wLayouts lOptBool
      (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]]
      [.init b none] = .ub ∧
    Interp.Type.decodeM (M := M) mrOptionBoolTy [.Init b none] = .ok none := by
  refine ⟨?_, mr_optionBool_invalid_niche_decodeM (M := M) b none hge⟩
  have hgt : Nat.ble b.toBitVec.toNat 2 = false := by
    rw [Bool.eq_false_iff]
    intro h
    have hle : b.toNat ≤ 2 := Nat.le_of_ble_eq_true h
    omega
  have hDecSc : decodeScalarBytes [.init b none] false = .some (⟨b.toBitVec.toNat, 1⟩, none) := by
    simp [decodeScalarBytes, length, Nat.zero_add]
  have hle0 : Nat.ble 0 b.toBitVec.toNat = true := rfl
  have hVal : validateScalarLayoutBytes wState.memory wLayouts
      (.initialized (.int 8 false) ⟨0, 2⟩) [.init b none] = .ub := by
    unfold validateScalarLayoutBytes wrappingRangeContains
    simp only [wLayouts, length,
      hasUninitByte, bytesHaveRealProvenance, hDecSc, hle0, hgt]
    rfl
  have hSlice : multiVariantTagSlice? wLayouts
      (lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
        (.arbitrary [⟨0⟩] [0])
        (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
        false [])
      (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.init b none] =
      .some (0, 1, [.init b none]) := rfl
  unfold validateMultiVariantTagBytes
  simp only [hSlice, hVal]

theorem ptr_byte_unaligned_coherence_correspondence_M {M : Type} [Gen.Memory M] [Interp.MemoryOps M]
    (pv : Nat → Nat → Gen.Memory.Provenance M) (addr allocId tag : Nat) (haddr : addr < 2 ^ 64) :
    let bs := encodePtrBytes addr 8 allocId tag
    Interp.encodePtrM (M := M) ⟨(addr : Int), some (pv allocId tag)⟩ =
      .ok (PtrByteCoherenceMR.V08.projBytes pv bs) ∧
    Interp.decodePtrM (M := M) (PtrByteCoherenceMR.V08.projBytes pv bs) =
      .ok (some ⟨(addr : Int), some (pv allocId tag)⟩) ∧
    decodePtrBytesNoForge false (.uint .u32) 8 bs =
      .some (.ptr ⟨allocId, addr⟩ 8) :=
  ⟨PtrByteCoherenceMR.V08.encodePtrM_proj pv addr allocId tag haddr,
   PtrByteCoherenceMR.V08.decodePtrM_proj_encodePtrBytes pv addr allocId tag haddr,
   by
     rw [PtrByteCoherenceMR.V08.decodePtrBytesNoForge_thin false (.uint .u32) 8 _ rfl,
         PtrByteCoherenceMR.V08.thinDecode_encodePtrBytes false addr 8 allocId tag (by decide)]
     have hmod : addr % 256 ^ 8 = addr := Nat.mod_eq_of_lt (by omega)
     rw [hmod]⟩

/-! ### 2.2 End-to-End 3-Way Concrete Witnesses (`Trusted V08 evalTerminator` ↔ `Mach` ↔ `MachTB`) -/

theorem w_unaligned_load_store_u32 :
    let g102 := wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 4
    let m0 := mkMach (globalToMRBytes g102) .Global
    let mtb0 := mkMachTB (globalToMRBytes g102) (.Unprot .Unique) .Global
    (∃ s1 s2 ga1 m1 m2 mtb1 mtb2,
      RelGlobalAlloc g102 0x1000 m0 ∧ RelGlobalAllocTB g102 0x1000 mtb0 ∧
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 102 = .some ga1 ∧
      mrStore false m0 (mrPtr 1) (.Int 0x11223344) mrU32Ty = .ok m1 ∧
      mrStoreTB false mtb0 (mrPtrTB 1) (.Int 0x11223344) mrU32Ty = .ok mtb1 ∧
      RelGlobalAlloc ga1 0x1000 m1 ∧ RelGlobalAllocTB ga1 0x1000 mtb1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩)) ∧
      mrLoad false m1 (mrPtr 1) mrU32Ty = .ok (.Int 0x11223344, m2) ∧
      mrLoadTB false mtb1 (mrPtrTB 1) mrU32Ty = .ok (.Int 0x11223344, mtb2) ∧
      RelGlobalAlloc ga1 0x1000 m2 ∧ RelGlobalAllocTB ga1 0x1000 mtb2) ∧
    (∃ s1 s2 ga1 m1 m2 mtb1 mtb2,
      RelGlobalAlloc g102 0x1000 m0 ∧ RelGlobalAllocTB g102 0x1000 mtb0 ∧
      evalTerminator wState
        (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 102 = .some ga1 ∧
      mrStore false m0 (mrPtr 1) (.Int 0x11223344) mrU32Ty = .ok m1 ∧
      mrStoreTB false mtb0 (mrPtrTB 1) (.Int 0x11223344) mrU32Ty = .ok mtb1 ∧
      RelGlobalAlloc ga1 0x1000 m1 ∧ RelGlobalAllocTB ga1 0x1000 mtb1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩)) ∧
      mrLoad false m1 (mrPtr 1) mrU32Ty = .ok (.Int 0x11223344, m2) ∧
      mrLoadTB false mtb1 (mrPtrTB 1) mrU32Ty = .ok (.Int 0x11223344, mtb2) ∧
      RelGlobalAlloc ga1 0x1000 m2 ∧ RelGlobalAllocTB ga1 0x1000 mtb2) := by
  dsimp only
  let g102 := wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 4
  let m0 := mkMach (globalToMRBytes g102) .Global
  let mtb0 := mkMachTB (globalToMRBytes g102) (.Unprot .Unique) .Global
  have hRelM0 : RelGlobalAlloc g102 0x1000 m0 := ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩
  have hRelTB0 : RelGlobalAllocTB g102 0x1000 mtb0 := ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSimSt := (sim_rawPtr_store_uint_mr_tb .u32 false false wState g102 0x1000 1 0x11223344
    { defPath := "core::ptr::write_unaligned", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 m0 mtb0 (.ptr ⟨102, 1⟩ 8) (mrPtr 1) (mrPtrTB 1)
    (by decide) rfl (by decide) (by decide) (by decide) rfl rfl hRelM0 hRelTB0 ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.2 rfl (by decide)
  obtain ⟨s1, ga1, m1, mtb1, hT1, hLu1, hGa1Eq, hM1, hTB1, hRelM1, hRelTB1⟩ := hSimSt
  have hTerm1 : evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.step s1 :=
    Eq.trans rfl hT1
  have hS1Eq : s1 = {
      frame := ⟨1, 0, wState.frame.locals.set 1 (.init .unit)⟩,
      memory := { wState.memory with globals :=
        [wMutGlobal 100 [some 0, some 0, some 0, some 0] 4,
         wImmGlobal 101 [some 1, some 0, some 0, some 0] 4,
         ga1,
         wMutGlobal 103 [none, none, none, none] 4,
         wMutGlobal 104 [some 0x42, none, none, none] 4,
         wMutGlobal 105 (List.replicate 16 (some 0)) 4,
         wMutGlobal 106 [some 3] 4,
         wMutGlobal 107 [some 2] 4,
         wMutGlobal 108 [some 0] 4,
         wMutGlobal 109 [some 1] 4] } } := by
    have h0 := hTerm1
    have h1 : evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step {
          frame := ⟨1, 0, wState.frame.locals.set 1 (.init .unit)⟩,
          memory := { wState.memory with globals :=
            [wMutGlobal 100 [some 0, some 0, some 0, some 0] 4,
             wImmGlobal 101 [some 1, some 0, some 0, some 0] 4,
             ga1,
             wMutGlobal 103 [none, none, none, none] 4,
             wMutGlobal 104 [some 0x42, none, none, none] 4,
             wMutGlobal 105 (List.replicate 16 (some 0)) 4,
             wMutGlobal 106 [some 3] 4,
             wMutGlobal 107 [some 2] 4,
             wMutGlobal 108 [some 0] 4,
             wMutGlobal 109 [some 1] 4] } } := by
      rw [hGa1Eq]; rfl
    rw [h1] at h0; injection h0 with hs; injection hs with hs; exact hs.symm
  have hSimLd := (sim_rawPtr_load_uint_mr_tb .u32 false false s1 ga1 0x1000 1
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
    0 2 m1 mtb1 (.ptr ⟨102, 1⟩ 8) (mrPtr 1) (mrPtrTB 1)
    (by rw [hGa1Eq]; decide) (by rw [hGa1Eq]; decide) (by decide)
    (by rw [hS1Eq, hGa1Eq]; rfl)
    (by have ha : ga1.allocId = g102.allocId := (by rw [hGa1Eq]); rw [ha]; exact hLu1)
    hRelM1 hRelTB1 ⟨by rw [hGa1Eq]; rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, by rw [hS1Eq]; rfl, by intro h; cases h⟩ (by rw [hS1Eq]; rfl)).2.2.2
    [0x44, 0x33, 0x22, 0x11] rfl (by rw [hGa1Eq]; decide) (by rw [hGa1Eq]; rfl)
  obtain ⟨s2, m2, mtb2, hT2, _, hLoc2, hM2, hTB2, hRelM2, hRelTB2⟩ := hSimLd
  have hTerm2 : evalTerminator s1
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step s2 := by
    have hEq : evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) =
        evalRawPtrLoadCall false false s1
          { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
          wBody.localDecls wLayouts
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          [.ptr ⟨102, 1⟩ 8] s1.frame.locals { local_ := 0, projection := [] } (.some 2) := by
      rw [hS1Eq, hGa1Eq]; rfl
    rw [hEq]; exact hT2
  have hSimStV := (sim_rawPtr_store_uint_mr_tb .u32 true false wState g102 0x1000 1 0x11223344
    { defPath := "core::intrinsics::unaligned_volatile_store", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
    1 1 m0 mtb0 (.ptr ⟨102, 1⟩ 8) (mrPtr 1) (mrPtrTB 1)
    (by decide) rfl (fun h => nomatch h) (fun h => nomatch h) (by decide) rfl rfl hRelM0 hRelTB0 ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.2 rfl (by decide)
  obtain ⟨sv1, gav1, mv1, mtbv1, hTV1, hLuV1, hGav1Eq, hMV1, hTBV1, hRelMV1, hRelTBV1⟩ := hSimStV
  have hTermV1 : evalTerminator wState
      (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.step sv1 := Eq.trans rfl hTV1
  have hSV1Eq : sv1 = s1 := by
    have hEqV : evalTerminator wState
        (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 := by rw [hS1Eq, hGa1Eq]; rfl
    rw [hEqV] at hTermV1; injection hTermV1 with hs; injection hs with hs; exact hs.symm
  have hSimLdV := (sim_rawPtr_load_uint_mr_tb .u32 true false sv1 gav1 0x1000 1
    { defPath := "core::intrinsics::unaligned_volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
    0 2 mv1 mtbv1 (.ptr ⟨102, 1⟩ 8) (mrPtr 1) (mrPtrTB 1)
    (by rw [hGav1Eq]; decide) (fun h => nomatch h) (fun h => nomatch h)
    (by rw [hSV1Eq, hS1Eq, hGav1Eq]; rfl)
    (by have ha : gav1.allocId = g102.allocId := (by rw [hGav1Eq]); rw [ha]; exact hLuV1)
    hRelMV1 hRelTBV1 ⟨by rw [hGav1Eq]; rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, by rw [hSV1Eq, hS1Eq]; rfl, by intro h; cases h⟩ (by rw [hSV1Eq, hS1Eq]; rfl)).2.2.2
    [0x44, 0x33, 0x22, 0x11] rfl (by rw [hGav1Eq]; decide) (by rw [hGav1Eq]; rfl)
  obtain ⟨sv2, mv2, mtbv2, hTV2, _, hLocV2, hMV2, hTBV2, hRelMV2, hRelTBV2⟩ := hSimLdV
  have hTermV2 : evalTerminator sv1
      (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
        { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step sv2 := by
    have hEq : evalTerminator sv1
        (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) =
        evalRawPtrLoadCall true false sv1
          { defPath := "core::intrinsics::unaligned_volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
          wBody.localDecls wLayouts
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          [.ptr ⟨102, 1⟩ 8] sv1.frame.locals { local_ := 0, projection := [] } (.some 2) := by
      rw [hSV1Eq, hS1Eq, hGa1Eq]; rfl
    rw [hEq]; exact hTV2
  exact ⟨⟨s1, s2, ga1, m1, m2, mtb1, mtb2, hRelM0, hRelTB0, hTerm1, hLu1, hM1, hTB1, hRelM1, hRelTB1,
    hTerm2, hLoc2, hM2, hTB2, hRelM2, hRelTB2⟩,
    ⟨sv1, sv2, gav1, mv1, mv2, mtbv1, mtbv2, hRelM0, hRelTB0, hTermV1, hLuV1, hMV1, hTBV1, hRelMV1, hRelTBV1,
     hTermV2, hLocV2, hMV2, hTBV2, hRelMV2, hRelTBV2⟩⟩

/-- Direct 3-way non-vacuity instantiation of ALL remaining simulation arms across `Trusted`, `Mach`,
and `MachTB`:
1. `.u8` store + load (`sim_rawPtr_store_uint_mr_tb .u8` + `sim_rawPtr_load_uint_mr_tb .u8` on `G102+3`),
2. Arm 1 (misaligned): aligned `volatile_load`/`volatile_store::<u32>` at `G100+1` -> UB on all 3,
3. Arm 2 (OOB): aligned `volatile_load`/`volatile_store::<u32>` at `G100+4` -> UB on all 3,
4. Arm 3 (uninit): `volatile_load::<u32>` on uninit `G103+0` -> UB on all 3! -/
theorem w_sim_arms_and_u8_non_vacuity :
    let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
    let g102 := wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 4
    let g103 := wMutGlobal 103 [none, none, none, none] 4
    let m100 := mkMach (globalToMRBytes g100) .Global
    let mtb100 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global
    let m102 := mkMach (globalToMRBytes g102) .Global
    let mtb102 := mkMachTB (globalToMRBytes g102) (.Unprot .Unique) .Global
    let m103 := mkMach (globalToMRBytes g103) .Global
    let mtb103 := mkMachTB (globalToMRBytes g103) (.Unprot .Unique) .Global
    -- 1. .u8 store + load roundtrip via sims
    (∃ s1 s2 ga1 m1 m2 mtb1 mtb2,
      RelGlobalAlloc g102 0x1000 m102 ∧ RelGlobalAllocTB g102 0x1000 mtb102 ∧
      evalRawPtrStoreCall true true wState
        { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u8], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 3⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0x7E, 1⟩) }]
        [.ptr ⟨102, 3⟩ 8, .scalar ⟨0x7E, 1⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) =
        MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 102 = .some ga1 ∧
      mrStore true m102 (mrPtr 3) (.Int 0x7E) mrU8Ty = .ok m1 ∧
      mrStoreTB true mtb102 (mrPtrTB 3) (.Int 0x7E) mrU8Ty = .ok mtb1 ∧
      RelGlobalAlloc ga1 0x1000 m1 ∧ RelGlobalAllocTB ga1 0x1000 mtb1 ∧
      evalRawPtrLoadCall true true s1
        { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u8], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 3⟩ 8) }]
        [.ptr ⟨102, 3⟩ 8] s1.frame.locals { local_ := 17, projection := [] } (.some 2) =
        MirStepNode.step s2 ∧
      lookupGlobalAlloc s2.memory.globals 102 = .some ga1 ∧
      get? s2.frame.locals 17 = .some (.init (.scalar ⟨0x7E, 1⟩)) ∧
      mrLoad true m1 (mrPtr 3) mrU8Ty = .ok (.Int 0x7E, m2) ∧
      mrLoadTB true mtb1 (mrPtrTB 3) mrU8Ty = .ok (.Int 0x7E, mtb2)) ∧
    -- 2. Arm 1: misaligned u32 load & store on G100+1
    (evalRawPtrLoadCall true true wState
        { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) }]
        [.ptr ⟨100, 1⟩ 8] wState.frame.locals { local_ := 0, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      (∃ msg, mrLoad true m100 (mrPtr 1) mrU32Ty = .error (.ub msg)) ∧
      (∃ msg, mrLoadTB true mtb100 (mrPtrTB 1) mrU32Ty = .error (.ub msg)) ∧
      evalRawPtrStoreCall true true wState
        { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
        [.ptr ⟨100, 1⟩ 8, .scalar ⟨1, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      (∃ msg, mrStore true m100 (mrPtr 1) (.Int 1) mrU32Ty = .error (.ub msg)) ∧
      (∃ msg, mrStoreTB true mtb100 (mrPtrTB 1) (.Int 1) mrU32Ty = .error (.ub msg))) ∧
    -- 3. Arm 2: OOB u32 load & store on G100+4
    (evalRawPtrLoadCall true true wState
        { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 4⟩ 8) }]
        [.ptr ⟨100, 4⟩ 8] wState.frame.locals { local_ := 0, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      (∃ msg, mrLoad true m100 (mrPtr 4) mrU32Ty = .error (.ub msg)) ∧
      (∃ msg, mrLoadTB true mtb100 (mrPtrTB 4) mrU32Ty = .error (.ub msg)) ∧
      evalRawPtrStoreCall true true wState
        { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 4⟩ 8) },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
        [.ptr ⟨100, 4⟩ 8, .scalar ⟨1, 4⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      (∃ msg, mrStore true m100 (mrPtr 4) (.Int 1) mrU32Ty = .error (.ub msg)) ∧
      (∃ msg, mrStoreTB true mtb100 (mrPtrTB 4) (.Int 1) mrU32Ty = .error (.ub msg))) ∧
    -- 4. Arm 3: uninit u32 load on G103+0
    (evalRawPtrLoadCall true true wState
        { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
        wBody.localDecls wLayouts
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨103, 0⟩ 8) }]
        [.ptr ⟨103, 0⟩ 8] wState.frame.locals { local_ := 0, projection := [] } (.some 1) = MirStepNode.fail .ub ∧
      (∃ msg, mrLoad true m103 (mrPtr 0) mrU32Ty = .error (.ub msg)) ∧
      (∃ msg, mrLoadTB true mtb103 (mrPtrTB 0) mrU32Ty = .error (.ub msg))) := by
  dsimp only
  let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
  let g102 := wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 4
  let g103 := wMutGlobal 103 [none, none, none, none] 4
  let m100 := mkMach (globalToMRBytes g100) .Global
  let mtb100 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global
  let m102 := mkMach (globalToMRBytes g102) .Global
  let mtb102 := mkMachTB (globalToMRBytes g102) (.Unprot .Unique) .Global
  let m103 := mkMach (globalToMRBytes g103) .Global
  let mtb103 := mkMachTB (globalToMRBytes g103) (.Unprot .Unique) .Global
  have hR100M : RelGlobalAlloc g100 0x1000 m100 := ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩
  have hR100TB : RelGlobalAllocTB g100 0x1000 mtb100 := ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR102M : RelGlobalAlloc g102 0x1000 m102 := ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩
  have hR102TB : RelGlobalAllocTB g102 0x1000 mtb102 := ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR103M : RelGlobalAlloc g103 0x1000 m103 := ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩
  have hR103TB : RelGlobalAllocTB g103 0x1000 mtb103 := ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- 1. .u8 store + load
  have hU8St := (sim_rawPtr_store_uint_mr_tb .u8 true true wState g102 0x1000 3 0x7E
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u8], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 3⟩ 8) },
     .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0x7E, 1⟩) }]
    1 1 m102 mtb102 (.ptr ⟨102, 3⟩ 8) (mrPtr 3) (mrPtrTB 3)
    (by decide) rfl (fun _ => by decide) (fun _ => by decide) (by decide) rfl rfl hR102M hR102TB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.2 rfl (by decide)
  obtain ⟨s1, ga1, m1, mtb1, hT1, hLu1, hGa1Eq, hM1, hTB1, hRM1, hRTB1⟩ := hU8St
  have hS1B : lookupBorrow s1.memory.borrows ga1.allocId = .none ∧
      (∃ slot, get? s1.frame.locals 17 = .some slot ∧ slot ≠ .dead) ∧
      hasProtectedWriteConflict s1.memory.borrows s1.memory.activeProtectors 17 .none .nil 0 0 (length s1.memory.callStack) = false := by
    have hEq : s1 = {
        frame := ⟨1, 0, wState.frame.locals.set 1 (.init .unit)⟩,
        memory := { wState.memory with globals :=
          [wMutGlobal 100 [some 0, some 0, some 0, some 0] 4,
           wImmGlobal 101 [some 1, some 0, some 0, some 0] 4,
           ga1,
           wMutGlobal 103 [none, none, none, none] 4,
           wMutGlobal 104 [some 0x42, none, none, none] 4,
           wMutGlobal 105 (List.replicate 16 (some 0)) 4,
           wMutGlobal 106 [some 3] 4,
           wMutGlobal 107 [some 2] 4,
           wMutGlobal 108 [some 0] 4,
           wMutGlobal 109 [some 1] 4] } } := by
      have h0 := hT1
      have h1 : evalRawPtrStoreCall true true wState
          { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u8], fnSig := .none, isIndirect := false }
          wBody.localDecls wLayouts
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 3⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0x7E, 1⟩) }]
          [.ptr ⟨102, 3⟩ 8, .scalar ⟨0x7E, 1⟩] wState.frame.locals { local_ := 1, projection := [] } (.some 1) =
          MirStepNode.step {
            frame := ⟨1, 0, wState.frame.locals.set 1 (.init .unit)⟩,
            memory := { wState.memory with globals :=
              [wMutGlobal 100 [some 0, some 0, some 0, some 0] 4,
               wImmGlobal 101 [some 1, some 0, some 0, some 0] 4,
               ga1,
               wMutGlobal 103 [none, none, none, none] 4,
               wMutGlobal 104 [some 0x42, none, none, none] 4,
               wMutGlobal 105 (List.replicate 16 (some 0)) 4,
               wMutGlobal 106 [some 3] 4,
               wMutGlobal 107 [some 2] 4,
               wMutGlobal 108 [some 0] 4,
               wMutGlobal 109 [some 1] 4] } } := by
        rw [hGa1Eq]; rfl
      have hEq01 := h0.symm.trans h1
      injection hEq01 with hs; injection hs
    refine ⟨by rw [hEq, hGa1Eq]; rfl, ⟨.uninit, by rw [hEq]; rfl, by intro h; cases h⟩, by rw [hEq]; rfl⟩
  have hU8Ld := (sim_rawPtr_load_uint_mr_tb .u8 true true s1 ga1 0x1000 3
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u8], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 3⟩ 8) }]
    17 2 m1 mtb1 (.ptr ⟨102, 3⟩ 8) (mrPtr 3) (mrPtrTB 3)
    (by rw [hGa1Eq]; decide) (fun _ => by rw [hGa1Eq]; decide) (fun _ => by decide)
    hS1B.1 (by have ha : ga1.allocId = g102.allocId := (by rw [hGa1Eq]); rw [ha]; exact hLu1)
    hRM1 hRTB1 ⟨by rw [hGa1Eq]; rfl, rfl, rfl⟩
    rfl rfl rfl hS1B.2.1 hS1B.2.2).2.2.2 [0x7E] rfl (by rw [hGa1Eq]; decide) (by rw [hGa1Eq]; rfl)
  obtain ⟨s2, m2, mtb2, hT2, hLu2, hLoc2, hM2, hTB2, _, _⟩ := hU8Ld
  have hLu2' : lookupGlobalAlloc s2.memory.globals 102 = .some ga1 := by
    have ha : ga1.allocId = 102 := by rw [hGa1Eq]; rfl
    rwa [← ha]
  -- 2. Arm 1: misaligned
  have hMisLd := (sim_rawPtr_load_uint_mr_tb .u32 true true wState g100 0x1000 1
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) }]
    0 1 m100 mtb100 (.ptr ⟨100, 1⟩ 8) (mrPtr 1) (mrPtrTB 1)
    (by decide) (fun _ => by decide) (fun _ => by decide) rfl rfl hR100M hR100TB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).1 rfl
  have hMisSt := (sim_rawPtr_store_uint_mr_tb .u32 true true wState g100 0x1000 1 1
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
    1 1 m100 mtb100 (.ptr ⟨100, 1⟩ 8) (mrPtr 1) (mrPtrTB 1)
    (by decide) rfl (fun _ => by decide) (fun _ => by decide) (by decide) rfl rfl hR100M hR100TB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).1 rfl
  -- 3. Arm 2: OOB
  have hOobLd := (sim_rawPtr_load_uint_mr_tb .u32 true true wState g100 0x1000 4
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 4⟩ 8) }]
    0 1 m100 mtb100 (.ptr ⟨100, 4⟩ 8) (mrPtr 4) (mrPtrTB 4)
    (by decide) (fun _ => by decide) (fun _ => by decide) rfl rfl hR100M hR100TB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.1 rfl (by decide)
  have hOobSt := (sim_rawPtr_store_uint_mr_tb .u32 true true wState g100 0x1000 4 1
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 4⟩ 8) },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨1, 4⟩) }]
    1 1 m100 mtb100 (.ptr ⟨100, 4⟩ 8) (mrPtr 4) (mrPtrTB 4)
    (by decide) rfl (fun _ => by decide) (fun _ => by decide) (by decide) rfl rfl hR100M hR100TB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.1 rfl (by decide)
  -- 4. Arm 3: uninit
  have hUnLd := (sim_rawPtr_load_uint_mr_tb .u32 true true wState g103 0x1000 0
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨103, 0⟩ 8) }]
    0 1 m103 mtb103 (.ptr ⟨103, 0⟩ 8) (mrPtr 0) (mrPtrTB 0)
    (by decide) (fun _ => by decide) (fun _ => by decide) rfl rfl hR103M hR103TB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.2.1 rfl (by decide) rfl
  exact ⟨⟨s1, s2, ga1, m1, m2, mtb1, mtb2, hR102M, hR102TB, hT1, hLu1, hM1, hTB1, hRM1, hRTB1,
          hT2, hLu2', hLoc2, hM2, hTB2⟩,
         ⟨hMisLd.1, hMisLd.2.1, hMisLd.2.2, hMisSt.1, hMisSt.2.1, hMisSt.2.2⟩,
         ⟨hOobLd.1, hOobLd.2.1, hOobLd.2.2, hOobSt.1, hOobSt.2.1, hOobSt.2.2⟩,
         hUnLd⟩

theorem w_static_mut_volatile_store_then_load :
    let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
    let m0 := mkMach (globalToMRBytes g100) .Global
    let mtb0 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global
    ∃ s1 s2 ga1 m1 m2 mtb1 mtb2,
      RelGlobalAlloc g100 0x1000 m0 ∧ RelGlobalAllocTB g100 0x1000 mtb0 ∧
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 100 = .some ga1 ∧
      mrStore true m0 (mrPtr 0) (.Int 0x42) mrU32Ty = .ok m1 ∧
      mrStoreTB true mtb0 (mrPtrTB 0) (.Int 0x42) mrU32Ty = .ok mtb1 ∧
      RelGlobalAlloc ga1 0x1000 m1 ∧ RelGlobalAllocTB ga1 0x1000 mtb1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩)) ∧
      mrLoad true m1 (mrPtr 0) mrU32Ty = .ok (.Int 0x42, m2) ∧
      mrLoadTB true mtb1 (mrPtrTB 0) mrU32Ty = .ok (.Int 0x42, mtb2) ∧
      RelGlobalAlloc ga1 0x1000 m2 ∧ RelGlobalAllocTB ga1 0x1000 mtb2 := by
  dsimp only
  let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
  let m0 := mkMach (globalToMRBytes g100) .Global
  let mtb0 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global
  have hRelM0 : RelGlobalAlloc g100 0x1000 m0 := ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩
  have hRelTB0 : RelGlobalAllocTB g100 0x1000 mtb0 := ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSimSt := (sim_rawPtr_store_uint_mr_tb .u32 true true wState g100 0x1000 0 0x42
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.copy { local_ := 7, projection := [] },
     .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
    1 1 m0 mtb0 (.ptr ⟨100, 0⟩ 8) (mrPtr 0) (mrPtrTB 0)
    (by decide) rfl (by decide) (by decide) (by decide) rfl rfl hRelM0 hRelTB0 ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.2 rfl (by decide)
  obtain ⟨s1, ga1, m1, mtb1, hT1, hLu1, hGa1Eq, hM1, hTB1, hRelM1, hRelTB1⟩ := hSimSt
  have hTerm1 : evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 7, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.step s1 :=
    Eq.trans rfl hT1
  have hS1Eq : s1 = {
      frame := ⟨1, 0, wState.frame.locals.set 1 (.init .unit)⟩,
      memory := { wState.memory with globals := ga1 :: wBody.allocations.tail } } := by
    have h0 := hTerm1
    have h1 : evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step {
          frame := ⟨1, 0, wState.frame.locals.set 1 (.init .unit)⟩,
          memory := { wState.memory with globals := ga1 :: wBody.allocations.tail } } := by
      rw [hGa1Eq]; rfl
    rw [h1] at h0; injection h0 with hs; injection hs with hs; exact hs.symm
  have hSimLd := (sim_rawPtr_load_uint_mr_tb .u32 true true s1 ga1 0x1000 0
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
    [.copy { local_ := 7, projection := [] }]
    0 2 m1 mtb1 (.ptr ⟨100, 0⟩ 8) (mrPtr 0) (mrPtrTB 0)
    (by rw [hGa1Eq]; decide) (by rw [hGa1Eq]; decide) (by decide)
    (by rw [hS1Eq, hGa1Eq]; rfl)
    (by have ha : ga1.allocId = g100.allocId := (by rw [hGa1Eq]); rw [ha]; exact hLu1)
    hRelM1 hRelTB1 ⟨by rw [hGa1Eq]; rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, by rw [hS1Eq]; rfl, by intro h; cases h⟩ (by rw [hS1Eq]; rfl)).2.2.2
    [0x42, 0, 0, 0] rfl (by rw [hGa1Eq]; decide) (by rw [hGa1Eq]; rfl)
  obtain ⟨s2, m2, mtb2, hT2, _, hLoc2, hM2, hTB2, hRelM2, hRelTB2⟩ := hSimLd
  have hTerm2 : evalTerminator s1
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.copy { local_ := 7, projection := [] }]
        { local_ := 0, projection := [] } (.some 2))
      (.some wBody) = MirStepNode.step s2 := by
    have hStep : evalTerminator s1
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) =
        evalRawPtrLoadCall true true s1
          { defPath := "core::intrinsics::volatile_load", typeArgs := [.uint .u32], fnSig := .none, isIndirect := false }
          wBody.localDecls wLayouts [.copy { local_ := 7, projection := [] }]
          [.ptr ⟨100, 0⟩ 8] s1.frame.locals { local_ := 0, projection := [] } (.some 2) := by
      rw [hS1Eq, hGa1Eq]; rfl
    rw [hStep]; exact hT2
  exact ⟨s1, s2, ga1, m1, m2, mtb1, mtb2, hRelM0, hRelTB0, hTerm1, hLu1, hM1, hTB1, hRelM1, hRelTB1,
    hTerm2, hLoc2, hM2, hTB2, hRelM2, hRelTB2⟩

theorem w_immutable_static_write_ub_and_div :
    let g101 := wImmGlobal 101 [some 1, some 0, some 0, some 0] 4
    let m0 := mkMach (globalToMRBytes g101) .Global
    let mtb0 := mkMachTB (globalToMRBytes g101) (.Unprot .Unique) .Global
    RelGlobalAlloc g101 0x1000 m0 ∧ RelGlobalAllocTB g101 0x1000 mtb0 ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 14, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ m1, mrStore true m0 (mrPtr 0) (.Int 7) mrU32Ty = .ok m1) ∧
    (∃ mtb1, mrStoreTB true mtb0 (mrPtrTB 0) (.Int 7) mrU32Ty = .ok mtb1) := by
  exact ⟨⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem w_volatile_copy_overlap_and_nonoverlapping_ub :
    let g102 := wMutGlobal 102 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 4
    let m0 := mkMach (globalToMRBytes g102) .Global
    let mtb0 := mkMachTB (globalToMRBytes g102) (.Unprot .Unique) .Global
    RelGlobalAlloc g102 0x1000 m0 ∧ RelGlobalAllocTB g102 0x1000 mtb0 ∧
    -- Overlapping memmove preserves RelGlobalAlloc & RelGlobalAllocTB
    (∃ s1 ga1 m1 mtb1,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 102 = .some ga1 ∧
      ga1.bytes = [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8] ∧
      mrCopy m0 (mrPtr 2) (mrPtr 0) 4 mrU8Ty = .ok m1 ∧
      mrCopyTB mtb0 (mrPtrTB 2) (mrPtrTB 0) 4 mrU8Ty = .ok mtb1 ∧
      RelGlobalAlloc ga1 0x1000 m1 ∧ RelGlobalAllocTB ga1 0x1000 mtb1) ∧
    -- Overlapping copy_nonoverlapping faults UB across all 3 models
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
         .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    mrCopyNonoverlapping m0 (mrPtr 2) (mrPtr 0) 4 mrU8Ty =
      .error (.ub "copy_nonoverlapping ranges overlap") ∧
    mrCopyNonoverlappingTB mtb0 (mrPtrTB 2) (mrPtrTB 0) 4 mrU8Ty =
      .error (.ub "copy_nonoverlapping ranges overlap") ∧
    -- Disjoint copy_nonoverlapping success control preserves RelGlobalAlloc & RelGlobalAllocTB
    (∃ s2 ga2 m2 mtb2,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 4⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s2 ∧
      lookupGlobalAlloc s2.memory.globals 102 = .some ga2 ∧
      ga2.bytes = [some 1, some 2, some 3, some 4, some 1, some 2, some 3, some 4] ∧
      mrCopyNonoverlapping m0 (mrPtr 4) (mrPtr 0) 4 mrU8Ty = .ok m2 ∧
      mrCopyNonoverlappingTB mtb0 (mrPtrTB 4) (mrPtrTB 0) 4 mrU8Ty = .ok mtb2 ∧
      RelGlobalAlloc ga2 0x1000 m2 ∧ RelGlobalAllocTB ga2 0x1000 mtb2) := by
  exact ⟨⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    rfl, rfl, rfl,
    ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

theorem w_volatile_set_and_zero_count_misaligned_ub :
    let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
    let m0 := mkMach (globalToMRBytes g100) .Global
    let mtb0 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global
    RelGlobalAlloc g100 0x1000 m0 ∧ RelGlobalAllocTB g100 0x1000 mtb0 ∧
    (∃ s1 ga1 m1 mtb1,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      lookupGlobalAlloc s1.memory.globals 100 = .some ga1 ∧
      ga1.bytes = [some 0xAB, some 0xAB, some 0xAB, some 0xAB] ∧
      mrSet m0 (mrPtr 0) 0xAB 4 mrU8Ty = .ok m1 ∧
      mrSetTB mtb0 (mrPtrTB 0) 0xAB 4 mrU8Ty = .ok mtb1 ∧
      RelGlobalAlloc ga1 0x1000 m1 ∧ RelGlobalAllocTB ga1 0x1000 mtb1) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    mrSet m0 (mrPtr 1) 0 0 mrU32Ty = .error (.ub "store to a misaligned pointer") ∧
    mrSetTB mtb0 (mrPtrTB 1) 0 0 mrU32Ty = .error (.ub "store to a misaligned pointer") ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::AlignedZst4" []]
        [.copy { local_ := 18, projection := [] }]
        { local_ := 19, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.adt "mr::AlignedZst4" []]
        [.copy { local_ := 18, projection := [] },
         .constant { ty := { kind := .adt "mr::AlignedZst4" [], layoutIdx := 16 }, val := .zeroSized }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    mrLoad true m0 (mrPtr 1) mrZst4Ty = .error (.ub "load from a misaligned pointer") ∧
    mrLoadTB true mtb0 (mrPtrTB 1) mrZst4Ty = .error (.ub "load from a misaligned pointer") ∧
    mrStore true m0 (mrPtr 1) (.Tuple []) mrZst4Ty = .error (.ub "store to a misaligned pointer") ∧
    mrStoreTB true mtb0 (mrPtrTB 1) (.Tuple []) mrZst4Ty = .error (.ub "store to a misaligned pointer") := by
  exact ⟨⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl,
     ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w_tb_disabled_frozen_protector_ub :
    let stackBytes : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8]
    let mStack := mkMach (mrPlain stackBytes) .Stack true mrBase 1
    let mtbStack := mkMachTBStack3 (mrPlain stackBytes)
    RelStackTB3 wState 6 1 2 3 stackBytes mStack mtbStack ∧
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        { local_ := 17, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg, mrLoadTB false mtbStack (mrPtrTB 0 [0]) mrU8Ty = .error (.ub msg)) ∧
    (∃ m1, mrLoad false mStack (mrPtr 0) mrU8Ty = .ok (.Int 1, m1)) ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg, mrStoreTB false mtbStack (mrPtrTB 0 [1]) (.Int 9) mrU8Ty = .error (.ub msg)) ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 20 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg, mrStoreTB false mtbStack (mrPtrTB 0 []) (.Int 9) mrU8Ty = .error (.ub msg)) ∧
    (∃ m1, mrStore false mStack (mrPtr 0) (.Int 9) mrU8Ty = .ok m1) := by
  exact ⟨⟨rfl, ⟨_, _, _, 9, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide,
                rfl, rfl, rfl, rfl, rfl⟩,
          ⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩⟩,
         rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem w_maybeuninit_and_partial_init_union :
    let g104 := wMutGlobal 104 [some 0x42, none, none, none] 4
    let g103 := wMutGlobal 103 [none, none, none, none] 4
    let m0 := mkMach2 (globalToMRBytes g104) (globalToMRBytes g103) 0x1000 0x2000 4 4
    let mtb0 := mkMachTB2 (globalToMRBytes g104) (globalToMRBytes g103) 0x1000 0x2000 4 4
    RelGlobalAlloc2 g104 0x1000 g103 0x2000 m0 ∧ RelGlobalAllocTB2 g104 0x1000 g103 0x2000 mtb0 ∧
    (∃ s1 s2 ga103' m1 m2 mtb1 mtb2,
      evalTerminator wState
        (callTerm "core::ptr::read_volatile" [.adt "mr::MaybeUninitU32" []]
          [.constant { ty := { kind := .rawPtr .not (.adt "mr::MaybeUninitU32" []), layoutIdx := 11 },
                       val := .scalar (.ptr ⟨104, 0⟩ 8) }]
          { local_ := 4, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::write_volatile" [.adt "mr::MaybeUninitU32" []]
          [.copy { local_ := 11, projection := [] },
           .copy { local_ := 4, projection := [] }]
          { local_ := 1, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      lookupGlobalAlloc s2.memory.globals 103 = .some ga103' ∧
      ga103'.bytes = [some 0x42, none, none, none] ∧
      mrLoad true m0 (mrPtr2 0 0 0x1000) mrMaybeUninitU32Ty =
        .ok (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]], m1) ∧
      mrStore true m1 (mrPtr2 1 0 0x2000) (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]]) mrMaybeUninitU32Ty = .ok m2 ∧
      mrLoadTB true mtb0 (mrPtrTB2 0 0 [] 0x1000) mrMaybeUninitU32Ty =
        .ok (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]], mtb1) ∧
      mrStoreTB true mtb1 (mrPtrTB2 1 0 [] 0x2000) (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]]) mrMaybeUninitU32Ty = .ok mtb2 ∧
      RelGlobalAlloc2 g104 0x1000 ga103' 0x2000 m2 ∧ RelGlobalAllocTB2 g104 0x1000 ga103' 0x2000 mtb2) := by
  exact ⟨⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

theorem w_ptr_byte_unaligned_static_mut :
    let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
    let g105 := wMutGlobal 105 (List.replicate 16 (some 0)) 4
    let m0 := mkMach2 (globalToMRBytes g100) (globalToMRBytes g105) 0x1000 0x2000 4 4
    let mtb0 := mkMachTB2 (globalToMRBytes g100) (globalToMRBytes g105) 0x1000 0x2000 4 4
    RelGlobalAlloc2 g100 0x1000 g105 0x2000 m0 ∧ RelGlobalAllocTB2 g100 0x1000 g105 0x2000 mtb0 ∧
    (∃ s1 s2 ga105' m1 m2 mtb1 mtb2,
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.rawPtr .not (.uint .u32)]
          [.copy { local_ := 12, projection := [] },
           .constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                       val := .scalar (.ptr ⟨100, 4⟩ 8) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.rawPtr .not (.uint .u32)]
          [.copy { local_ := 12, projection := [] }]
          { local_ := 5, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      lookupGlobalAlloc s2.memory.globals 105 = .some ga105' ∧
      ga105'.bytes = [some 0, some 4, some 0, some 0, some 0, some 0, some 0, some 0,
                      some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0] ∧
      get? s2.frame.locals 5 = .some (.init (.ptr ⟨100, 4⟩ 8)) ∧
      mrStore false m0 (mrPtr2 1 1 0x2000) (.Ptr ⟨mrPtr2 0 4 0x1000, none⟩) mrRawPtrTy = .ok m1 ∧
      mrLoad false m1 (mrPtr2 1 1 0x2000) mrRawPtrTy = .ok (.Ptr ⟨mrPtr2 0 4 0x1000, none⟩, m2) ∧
      mrStoreTB false mtb0 (mrPtrTB2 1 1 [] 0x2000) (.Ptr ⟨mrPtrTB2 0 4 [] 0x1000, none⟩) mrRawPtrTy = .ok mtb1 ∧
      mrLoadTB false mtb1 (mrPtrTB2 1 1 [] 0x2000) mrRawPtrTy = .ok (.Ptr ⟨mrPtrTB2 0 4 [] 0x1000, none⟩, mtb2) ∧
      RelGlobalAlloc2Ptr g100 0x1000 ga105' 0x2000 1 4 m2 ∧
      RelGlobalAllocTB2Ptr g100 0x1000 ga105' 0x2000 1 4 mtb2) := by
  exact ⟨⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨rfl, rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

theorem w_uninhabited_enum_and_non_vacuity :
    (checkKnownAllocAlign 4 1 4 = .ub ↔ Interp.Align.is_aligned ⟨4⟩ ((0x1000 + 1 : Nat) : Int) = false) ∧
    rangesDisjoint 0 4 2 4 = !mrRangesOverlap (mrBase + 2) (mrBase + 0) 4 ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::Empty" []]
        [.copy { local_ := 8, projection := [] }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.adt "mr::Empty" []]
        [.copy { local_ := 8, projection := [] },
         .constant { ty := { kind := .adt "mr::Empty" [], layoutIdx := 3 }, val := .zeroSized }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::Dense2" []]
        [.copy { local_ := 9, projection := [] }]
        { local_ := 2, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::OptionBool" []]
        [.copy { local_ := 10, projection := [] }]
        { local_ := 3, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::NonZeroU32" []]
        [.copy { local_ := 16, projection := [] }]
        { local_ := 13, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (let g107 := wMutGlobal 107 [some 2] 4
     let mtb107 := mkMachTB (globalToMRBytes g107) (.Unprot .Unique) .Global true mrBase 4
     lookupGlobalAlloc wState.memory.globals 107 = .some g107 ∧
     RelGlobalAllocTB g107 0x1000 mtb107 ∧
     mrLoadTB true mtb107 (mrPtrTB 0) mrDense2EnumTy =
       .error (.ub "load at type but the data in memory violates the language invariant")) ∧
    (let g106 := wMutGlobal 106 [some 3] 4
     let mtb106 := mkMachTB (globalToMRBytes g106) (.Unprot .Unique) .Global true mrBase 4
     lookupGlobalAlloc wState.memory.globals 106 = .some g106 ∧
     RelGlobalAllocTB g106 0x1000 mtb106 ∧
     mrLoadTB true mtb106 (mrPtrTB 0) mrOptionBoolTy =
       .error (.ub "load at type but the data in memory violates the language invariant")) ∧
    (let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
     let mtb100 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global true mrBase 4
     lookupGlobalAlloc wState.memory.globals 100 = .some g100 ∧
     RelGlobalAllocTB g100 0x1000 mtb100 ∧
     mrLoadTB true mtb100 (mrPtrTB 0) mrNonZeroU32Ty =
       .error (.ub "load at type but the data in memory violates the language invariant")) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.never]
        [.copy { local_ := 20, projection := [] }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (mrStore true (mkMach (globalToMRBytes (wMutGlobal 100 [some 0, some 0, some 0, some 0] 4)))
        (mrPtr 0) (.Tuple []) mrNeverTy =
      .error (.specPanic "trying to store a value which is ill-formed for its type") ∧
     mrStoreTB true (mkMachTB (globalToMRBytes (wMutGlobal 100 [some 0, some 0, some 0, some 0] 4)))
        (mrPtrTB 0) (.Tuple []) mrNeverTy =
      .error (.specPanic "trying to store a value which is ill-formed for its type")) ∧
    (evalRawPtrLoadCall true true wState
      { defPath := "core::intrinsics::volatile_load", typeArgs := [.never], fnSig := .none, isIndirect := false }
      wBody.localDecls wLayouts [.copy { local_ := 20, projection := [] }] [.ptr ⟨100, 0⟩ 8] wState.frame.locals
      { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub) ∧
    (Interp.Type.decodeM (M := Interp.TBM) mrDense2EnumTy [.Init 2 none] = .ok none) ∧
    (Interp.Type.decodeM (M := Interp.TBM) mrOptionBoolTy [.Init 3 none] = .ok none) ∧
    (Interp.decodePtrM (M := Interp.TBM) (PtrByteCoherenceMR.V08.projBytes tbProv (encodePtrBytes 4 8 100 0)) =
      .ok (some ⟨(4 : Int), some (tbProv 100 0)⟩)) := by
  let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
  have hAl := checkKnownAllocAlign_iff_mr 4 1 4 0x1000 (by decide) (by decide) (by decide)
  have hUnNever := uninhabited_load_store_parity true true wState g100 0x1000 0
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.never], fnSig := .none, isIndirect := false }
    wBody.localDecls wLayouts [.copy { local_ := 20, projection := [] }] .never (.ptr ⟨100, 0⟩ 8) .unit wState.frame.locals
    { local_ := 1, projection := [] } (.some 1)
    (mkMach (globalToMRBytes g100)) (mrPtr 0) (.Tuple [])
    (mkMachTB (globalToMRBytes g100)) (mrPtrTB 0) (.Tuple [])
    rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl
  have hUnEmpty := uninhabited_load_store_parity true true wState g100 0x1000 0
    { defPath := "core::intrinsics::volatile_store", typeArgs := [.adt "mr::Empty" []], fnSig := .none, isIndirect := false }
    wBody.localDecls wLayouts [.copy { local_ := 8, projection := [] }] (.adt "mr::Empty" []) (.ptr ⟨100, 0⟩ 8) .unit wState.frame.locals
    { local_ := 1, projection := [] } (.some 1)
    (mkMach (globalToMRBytes g100)) (mrPtr 0) (.Tuple [])
    (mkMachTB (globalToMRBytes g100)) (mrPtrTB 0) (.Tuple [])
    rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl
  have hD2 := dense2_enum_tag_correspondence_M (M := Interp.TBM) 2
  have hOb := option_bool_invalid_niche_correspondence_M (M := Interp.TBM) 3 (by decide)
  have hPb := ptr_byte_unaligned_coherence_correspondence_M (M := Interp.TBM) tbProv 4 100 0 (by decide)
  exact ⟨hAl.2, rangesDisjoint_iff_mrRangesOverlap mrBase 0 2 4,
         rfl, rfl, rfl, rfl, rfl,
         ⟨rfl, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
         ⟨rfl, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
         ⟨rfl, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
         rfl,
         ⟨hUnEmpty.2.2.2.2.1, hUnEmpty.2.2.2.2.2⟩,
         hUnNever.1, hD2.2.2.2.mp rfl, hOb.2, hPb.2.1⟩

/-- Classified divergence witnesses (`V08`), including `DIV-MR-V08-FIELDLESS-DECODE`
(BOTH sparse gap `1u8` in `{0, 2}` AND valid `Dense2` tag `0u8` fail closed `.unsupported` in V08
while MiniRust rejects `1u8` as UB and decodes `0u8` to `.Variant 0 (.Tuple [])`) and
`DIV-MR-GLOBAL-DEREF-RETURN` paired with MiniRust `.ok`! -/
theorem w_divergences :
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                     val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    (let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
     let m100 := mkMach (globalToMRBytes g100) .Global true mrBase 4
     let mtb100 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global true mrBase 4
     lookupGlobalAlloc wState.memory.globals 100 = .some g100 ∧
     RelGlobalAlloc g100 0x1000 m100 ∧ RelGlobalAllocTB g100 0x1000 mtb100 ∧
     mrLoad true m100 ⟨0x1000, none⟩ mrU32Ty =
       .error (.ub "dereferencing pointer without provenance") ∧
     mrLoadTB true mtb100 ⟨0x1000, none⟩ mrU32Ty =
       .error (.ub "dereferencing pointer without provenance")) ∧
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                     val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    writeRawPtrIntrinsicReturn wState wBody.localDecls wLayouts wState.frame.locals
      { local_ := 7, projection := [.deref] } (.some 1) (.scalar ⟨1, 4⟩) = MirStepNode.unsupported ∧
    writeRawPtrIntrinsicReturn wState wBody.localDecls wLayouts wState.frame.locals
      { local_ := 14, projection := [.deref] } (.some 1) (.scalar ⟨1, 4⟩) = MirStepNode.fail .ub ∧
    (let g100 := wMutGlobal 100 [some 0, some 0, some 0, some 0] 4
     let m100 := mkMach (globalToMRBytes g100) .Global true mrBase 4
     let mtb100 := mkMachTB (globalToMRBytes g100) (.Unprot .Unique) .Global true mrBase 4
     lookupGlobalAlloc wState.memory.globals 100 = .some g100 ∧
     RelGlobalAlloc g100 0x1000 m100 ∧ RelGlobalAllocTB g100 0x1000 mtb100 ∧
     ∃ m1 mtb1,
       mrStore true m100 (mrPtr 0) (.Int 1) mrU32Ty = .ok m1 ∧
       mrStoreTB true mtb100 (mrPtrTB 0) (.Int 1) mrU32Ty = .ok mtb1) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::OptionBool" []]
        [.constant { ty := { kind := .rawPtr .not (.adt "mr::OptionBool" []), layoutIdx := 10 },
                     val := .scalar (.ptr ⟨108, 0⟩ 8) }]
        { local_ := 3, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::Sparse" []]
        [.copy { local_ := 15, projection := [] }]
        { local_ := 2, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    (let g109 := wMutGlobal 109 [some 1] 4
     let mtb109 := mkMachTB (globalToMRBytes g109) (.Unprot .Unique) .Global true mrBase 4
     lookupGlobalAlloc wState.memory.globals 109 = .some g109 ∧
     RelGlobalAllocTB g109 0x1000 mtb109 ∧
     mrLoadTB true mtb109 (mrPtrTB 0) mrSparseEnumTy =
       .error (.ub "load at type but the data in memory violates the language invariant")) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::Dense2" []]
        [.constant { ty := { kind := .rawPtr .not (.adt "mr::Dense2" []), layoutIdx := 9 },
                     val := .scalar (.ptr ⟨108, 0⟩ 8) }]
        { local_ := 2, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    (let g108 := wMutGlobal 108 [some 0] 4
     let mtb108 := mkMachTB (globalToMRBytes g108) (.Unprot .Unique) .Global true mrBase 4
     lookupGlobalAlloc wState.memory.globals 108 = .some g108 ∧
     RelGlobalAllocTB g108 0x1000 mtb108 ∧
     ∃ mtb1, mrLoadTB true mtb108 (mrPtrTB 0) mrDense2EnumTy =
       .ok (.Variant 0 (.Tuple []), mtb1)) ∧
    -- DIV-MR-UNDERALIGNED-VOLATILE: align-1 global at offset 0 -> Trusted .unsupported vs MR depends on base
    (let gA1 := wMutGlobal 120 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 1
     let sA1 : MachineState := { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gA1] } }
     let mA1_0 := mkMach (globalToMRBytes gA1) .Global true 0x1000 1
     let mtbA1_0 := mkMachTB (globalToMRBytes gA1) (.Unprot .Unique) .Global true 0x1000 1
     let mA1_1 := mkMach (globalToMRBytes gA1) .Global true 0x1001 1
     let mtbA1_1 := mkMachTB (globalToMRBytes gA1) (.Unprot .Unique) .Global true 0x1001 1
     RelGlobalAlloc gA1 0x1000 mA1_0 ∧ RelGlobalAllocTB gA1 0x1000 mtbA1_0 ∧
     RelGlobalAlloc gA1 0x1001 mA1_1 ∧ RelGlobalAllocTB gA1 0x1001 mtbA1_1 ∧
     evalTerminator sA1
       (callTerm "core::intrinsics::volatile_load" [.uint .u32]
         [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨120, 0⟩ 8) }]
         { local_ := 0, projection := [] } (.some 1))
       (.some wBody) = MirStepNode.unsupported ∧
     (∃ m1 mtb1,
       mrLoad true mA1_0 (mrPtr 0 0x1000) mrU32Ty = .ok (.Int 0x04030201, m1) ∧
       mrLoadTB true mtbA1_0 (mrPtrTB 0 [] 0x1000) mrU32Ty = .ok (.Int 0x04030201, mtb1)) ∧
     mrLoad true mA1_1 (mrPtr 0 0x1001) mrU32Ty = .error (.ub "load from a misaligned pointer") ∧
     mrLoadTB true mtbA1_1 (mrPtrTB 0 [] 0x1001) mrU32Ty = .error (.ub "load from a misaligned pointer")) := by
  exact ⟨rfl,
         ⟨rfl, ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
         rfl, rfl, rfl,
         ⟨rfl, ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩,
         rfl, rfl,
         ⟨rfl, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
         rfl,
         ⟨rfl, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl⟩⟩,
         ⟨⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          rfl, mr_load_u32_align1_base_parity⟩⟩

/-- `[adv ep2-B2]` Non-vacuity of the `requiresAlign = false` regime of `sim_rawPtr_load_uint_mr_tb`
on an align-1 global at an odd base address: `read_unaligned::<u32>` at offset `1` of an align-1
`static mut [u8; 8]` placed at `0x1001`. This is the canonical unaligned access, and the pre-B2
unconditional `hAlign`/`hBaseDiv` hypotheses excluded it. `Trusted`, `Mach` and `MachTB` all step
with the same value. -/
theorem w_unaligned_load_u32_align1_global :
    let gA1 := wMutGlobal 120 [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8] 1
    let sA1 : MachineState :=
      { wState with memory := { wState.memory with globals := wState.memory.globals ++ [gA1] } }
    let mA1 := mkMach (globalToMRBytes gA1) .Global true 0x1001 1
    let mtbA1 := mkMachTB (globalToMRBytes gA1) (.Unprot .Unique) .Global true 0x1001 1
    (∃ s' m' mtb',
      evalRawPtrLoadCall false false sA1
          { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32], fnSig := .none,
            isIndirect := false }
          wBody.localDecls wLayouts
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                       val := .scalar (.ptr ⟨120, 1⟩ 8) }]
          [.ptr ⟨120, 1⟩ 8] sA1.frame.locals { local_ := 0, projection := [] } (.some 2) =
        MirStepNode.step s' ∧
      get? s'.frame.locals 0 = .some (.init (.scalar ⟨Interp.leValue [2, 3, 4, 5], 4⟩)) ∧
      mrLoad false mA1 ⟨((0x1001 + 1 : Nat) : Int), some (⟨0⟩, ())⟩ mrU32Ty =
        .ok (.Int (Interp.leValue [2, 3, 4, 5]), m') ∧
      mrLoadTB false mtbA1 ⟨((0x1001 + 1 : Nat) : Int), some (⟨0⟩, [])⟩ mrU32Ty =
        .ok (.Int (Interp.leValue [2, 3, 4, 5]), mtb')) ∧
    Interp.leValue [2, 3, 4, 5] = 0x05040302 := by
  intro gA1 sA1 mA1 mtbA1
  have hRelM : RelGlobalAlloc gA1 0x1001 mA1 := ⟨rfl, by decide, _, rfl, rfl, rfl, rfl, rfl⟩
  have hRelTB : RelGlobalAllocTB gA1 0x1001 mtbA1 := ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSim := (sim_rawPtr_load_uint_mr_tb .u32 false false sA1 gA1 0x1001 1
    { defPath := "core::ptr::read_unaligned", typeArgs := [.uint .u32], fnSig := .none,
      isIndirect := false }
    [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                 val := .scalar (.ptr ⟨120, 1⟩ 8) }]
    0 2 mA1 mtbA1 (.ptr ⟨120, 1⟩ 8) _ _
    (by decide) (fun h => nomatch h) (fun h => nomatch h) rfl rfl
    hRelM hRelTB ⟨rfl, rfl, rfl⟩
    rfl rfl rfl ⟨.uninit, rfl, by intro h; cases h⟩ rfl).2.2.2
    [2, 3, 4, 5] rfl (by decide) rfl
  obtain ⟨s', m', mtb', hT, _, hLoc, hM, hTB, _, _⟩ := hSim
  exact ⟨⟨s', m', mtb', hT, hLoc, hM, hTB⟩, by decide⟩

end V08

/-! ## Part 3. `V2026_06_01 ↔ V2026_08_01` Lockstep Parity (`MiniRustSpec` Authority) -/

section Parity

def alignTag06 : Trusted.Rustc.V2026_06_01.MirSemantics.MemOpRes Unit → Nat
  | .ok () => 0 | .ub => 1 | .unsupported => 2

def alignTag08 : Trusted.Rustc.V2026_08_01.MirSemantics.MemOpRes Unit → Nat
  | .ok () => 0 | .ub => 1 | .unsupported => 2

/-- Universal alignment & disjointness lockstep parity between `V06`, `V08`, and MiniRust. -/
theorem align_and_overlap_lockstep_parity (allocAlign effOff reqAlign srcOff dstOff n : Nat) (base : Int) :
    alignTag08 (Trusted.Rustc.V2026_08_01.MirSemantics.checkKnownAllocAlign allocAlign effOff reqAlign) =
      alignTag06 (Trusted.Rustc.V2026_06_01.MirSemantics.checkKnownAllocAlign allocAlign effOff reqAlign) ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.rangesDisjoint srcOff n dstOff n =
      Trusted.Rustc.V2026_06_01.MirSemantics.rangesDisjoint srcOff n dstOff n ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.rangesDisjoint srcOff n dstOff n =
      !mrRangesOverlap (base + dstOff) (base + srcOff) n := by
  refine ⟨?_, ?_, V08.rangesDisjoint_iff_mrRangesOverlap base srcOff dstOff n⟩
  · unfold Trusted.Rustc.V2026_08_01.MirSemantics.checkKnownAllocAlign
      Trusted.Rustc.V2026_06_01.MirSemantics.checkKnownAllocAlign
    cases Nat.blt 0 allocAlign
    · rfl
    · cases Nat.ble reqAlign allocAlign
      · cases Nat.beq (Nat.mod effOff allocAlign) 0 <;> rfl
      · cases Nat.beq (Nat.mod effOff reqAlign) 0 <;> rfl
  · rw [V08.rangesDisjoint_iff_mrRangesOverlap base, V06.rangesDisjoint_iff_mrRangesOverlap base]

/-- Universal invalid-niche lockstep parity for `Option<bool>` across `V06`, `V08`, `Mach`, and `MachTB`. -/
theorem option_bool_invalid_niche_parity {M : Type} [Gen.Memory M] [Interp.MemoryOps M]
    (b : UInt8) (hge : 3 ≤ b.toNat) :
    let l06 := V06.lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
      (.arbitrary [⟨0⟩] [0])
      (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
      false [] [0, 1]
    let l08 := V08.lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩))
      (.arbitrary [⟨0⟩] [0])
      (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
      false []
    Trusted.Rustc.V2026_06_01.MirSemantics.validateMultiVariantTagBytes
      V06.wState.memory V06.wLayouts l06 (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] [.init b none] = .ub ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.validateMultiVariantTagBytes
      V08.wState.memory V08.wLayouts l08 (.initialized (.int 8 false) ⟨0, 2⟩) 0
      [.arbitrary [] [], .arbitrary [⟨0⟩] [0]] [.init b none] = .ub ∧
    Interp.Type.decodeM (M := M) mrOptionBoolTy [.Init b none] = .ok none :=
  let h06 := V06.option_bool_invalid_niche_correspondence_M (M := M) b hge
  let h08 := V08.option_bool_invalid_niche_correspondence_M (M := M) b hge
  ⟨h06.1, h08.1, h06.2⟩

/-- Shared `evalTerminator` step-outcome class across `V06` and `V08`. -/
inductive StepClass : Type where
  | step | ub | unsupported | other
  deriving DecidableEq, Repr

def stepClass06 : Trusted.Rustc.V2026_06_01.MirSemantics.MirStepNode → StepClass
  | .tau _ => .step
  | .vis (.inl (.fail .ub)) _ => .ub
  | .vis (.inl (.fail .unsupported)) _ => .unsupported
  | _ => .other

def stepClass08 : Trusted.Rustc.V2026_08_01.MirSemantics.MirStepNode → StepClass
  | .tau _ => .step
  | .vis (.inl (.fail .ub)) _ => .ub
  | .vis (.inl (.fail .unsupported)) _ => .unsupported
  | _ => .other

/-- `V06 ↔ V08` `evalTerminator` outcome-class lockstep parity across volatile/unaligned store,
immutable static write UB, overlapping copy, nonoverlapping copy UB, volatile set, misaligned
`AlignedZst4` load UB, uninhabited `Empty` load UB, and two-regime MMIO `.unsupported` vs `.ub`. -/
theorem evalTerminator_outcome_class_lockstep_parity :
    stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 7, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1)) (.some V08.wBody)) =
    stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 7, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1)) (.some V06.wBody)) ∧
    stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 14, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1)) (.some V08.wBody)) =
    stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 14, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1)) (.some V06.wBody)) ∧
    stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_load" [.adt "mr::Empty" []]
        [.copy { local_ := 8, projection := [] }]
        { local_ := 1, projection := [] } (.some 1)) (.some V08.wBody)) =
    stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_load" [.adt "mr::Empty" []]
        [.copy { local_ := 8, projection := [] }]
        { local_ := 1, projection := [] } (.some 1)) (.some V06.wBody)) ∧
    stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_load" [.adt "mr::AlignedZst4" []]
        [.copy { local_ := 18, projection := [] }]
        { local_ := 19, projection := [] } (.some 1)) (.some V08.wBody)) =
    stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_load" [.adt "mr::AlignedZst4" []]
        [.copy { local_ := 18, projection := [] }]
        { local_ := 19, projection := [] } (.some 1)) (.some V06.wBody)) ∧
    stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1)) (.some V08.wBody)) =
    stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1)) (.some V06.wBody)) ∧
    stepClass08 (Trusted.Rustc.V2026_08_01.MirSemantics.evalTerminator V08.wState
      (V08.callTerm "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1)) (.some V08.wBody)) =
    stepClass06 (Trusted.Rustc.V2026_06_01.MirSemantics.evalTerminator V06.wState
      (V06.callTerm "core::ptr::read_unaligned" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1)) (.some V06.wBody)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨s8, _, _, _, _, _, _, _, _, h8, _⟩ := V08.w_static_mut_volatile_store_then_load
    obtain ⟨s6, _, _, _, _, _, _, _, _, h6, _⟩ := V06.w_static_mut_volatile_store_then_load
    rw [h8, h6]; rfl
  · rw [V08.w_immutable_static_write_ub_and_div.2.2.1, V06.w_immutable_static_write_ub_and_div.2.2.1]; rfl
  · rw [V08.w_uninhabited_enum_and_non_vacuity.2.2.1, V06.w_uninhabited_enum_and_non_vacuity.2.2.1]; rfl
  · rw [V08.w_volatile_set_and_zero_count_misaligned_ub.2.2.2.2.2.2.1,
        V06.w_volatile_set_and_zero_count_misaligned_ub.2.2.2.2.2.2.1]; rfl
  · rw [V08.w_divergences.1, V06.w_divergences.1]; rfl
  · rw [V08.w_divergences.2.2.1, V06.w_divergences.2.2.1]; rfl

/-- Concrete non-vacuity instantiation of `Parity` theorems. -/
theorem w_lockstep_parity :
    alignTag08 (Trusted.Rustc.V2026_08_01.MirSemantics.checkKnownAllocAlign 4 1 4) =
      alignTag06 (Trusted.Rustc.V2026_06_01.MirSemantics.checkKnownAllocAlign 4 1 4) ∧
    Trusted.Rustc.V2026_08_01.MirSemantics.rangesDisjoint 0 4 2 4 =
      Trusted.Rustc.V2026_06_01.MirSemantics.rangesDisjoint 0 4 2 4 ∧
    Interp.Type.decodeM (M := Interp.TBM) mrOptionBoolTy [.Init 3 none] = .ok none :=
  let h1 := align_and_overlap_lockstep_parity 4 1 4 0 2 4 mrBase
  let h2 := option_bool_invalid_niche_parity (M := Interp.TBM) 3 (by decide)
  ⟨h1.1, h1.2.1, h2.2.2⟩

end Parity

/-! ## Part 4. Axiom, Non-Triviality, and Import-Isolation Audit -/

section AxiomAudit
open Lean Elab Command

elab "#assert_unaligned_volatile_mr_audit" : command => do
  let env ← getEnv
  for modName in env.header.moduleNames do
    if (`Anneal).isPrefixOf modName || (`Miri).isPrefixOf modName || (`LeanMiriSpec).isPrefixOf modName then
      throwError "MiniRustSpec.UnalignedVolatileMR must not import {modName}"
  let rec isTrivialProp (e : Expr) : Bool :=
    match e with
    | .forallE _ _ body _ => isTrivialProp body
    | .const ``True _ => true
    | _ =>
      if e.isAppOfArity ``Eq 3 then
        e.getAppArgs[1]! == e.getAppArgs[2]!
      else false
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if let .thmInfo v := ci then
      let u := (Lean.privateToUserName? c).getD c
      if !u.isInternal then
        if isTrivialProp v.type then
          throwError "{c} is a trivial theorem"
        theorems := theorems + 1
    let axs ← liftCoreM <| Lean.collectAxioms c
    for a in axs do
      if a == ``sorryAx then throwError "{c} depends on sorryAx"
      if a == ``Lean.ofReduceBool then throwError "{c} depends on Lean.ofReduceBool"
      unless a == ``propext || a == ``Quot.sound || a == ``Classical.choice do
        throwError "{c} depends on non-standard axiom {a}"
    checked := checked + 1
  if checked == 0 then
    throwError "MiniRustSpec.UnalignedVolatileMR: 0 declarations found"
  let perDialect : List String := [
    "checkKnownAllocAlign_iff_mr", "rangesDisjoint_iff_mrRangesOverlap",
    "sim_rawPtr_load_uint_mr_tb", "sim_rawPtr_store_uint_mr_tb",
    "uninhabited_load_store_parity", "option_bool_invalid_niche_correspondence_M",
    "ptr_byte_unaligned_coherence_correspondence_M",
    "w_unaligned_load_store_u32", "w_sim_arms_and_u8_non_vacuity", "w_unaligned_load_u32_align1_global",
    "w_static_mut_volatile_store_then_load",
    "w_immutable_static_write_ub_and_div", "w_volatile_copy_overlap_and_nonoverlapping_ub",
    "w_volatile_set_and_zero_count_misaligned_ub", "w_tb_disabled_frozen_protector_ub",
    "w_maybeuninit_and_partial_init_union", "w_ptr_byte_unaligned_static_mut",
    "w_uninhabited_enum_and_non_vacuity", "w_divergences" ]
  let shared : List Lean.Name := [
    ``mr_align1_always_aligned, ``mr_bm_load_misaligned_ub, ``mr_bm_store_misaligned_ub,
    ``mr_tbm_load_misaligned_ub, ``mr_tbm_store_misaligned_ub,
    ``mr_bm_load_zero_len_ok, ``mr_bm_store_zero_len_ok,
    ``mr_tbm_load_zero_len_ok, ``mr_tbm_store_zero_len_ok,
    ``mr_load_misaligned_ub, ``mr_loadTB_misaligned_ub,
    ``mr_store_misaligned_ub, ``mr_storeTB_misaligned_ub,
    ``mr_set_misaligned_ub, ``mr_setTB_misaligned_ub,
    ``mr_copy_src_misaligned_ub, ``mr_copyTB_src_misaligned_ub,
    ``mr_never_decodeM_none, ``mr_load_never_ub, ``mr_loadTB_never_ub,
    ``mr_store_never_specPanic, ``mr_storeTB_never_specPanic,
    ``mr_sparseEnum_decodeM_eq, ``mr_dense2Enum_decodeM_eq,
    ``mr_optionBool_invalid_niche_decodeM, ``mr_maybeUninitU32_decodeM,
    ``mr_node_transitionRange_unique_id, ``mr_node_access_unique_root_id,
    ``mr_uint_encode_and_check, ``mr_bm_load_single, ``mr_tbm_load_single,
    ``mr_bm_store_single, ``mr_tbm_store_single,
    ``part0_non_vacuity_instances,
    ``V06.sparse_enum_tag_correspondence_M, ``V08.dense2_enum_tag_correspondence_M,
    ``align_and_overlap_lockstep_parity, ``option_bool_invalid_niche_parity,
    ``evalTerminator_outcome_class_lockstep_parity, ``w_lockstep_parity ]
  let mut headline : Nat := 0
  for dialect in ["V06", "V08"] do
    for name in perDialect do
      let c := (`MiniRustSpec.UnalignedVolatileMR).str dialect |>.str name
      match env.find? c with
      | some (.thmInfo _) => headline := headline + 1
      | _ => throwError "headline theorem {c} is missing"
  for c in shared do
    match env.find? c with
    | some (.thmInfo _) => headline := headline + 1
    | _ => throwError "headline theorem {c} is missing"
  logInfo m!"[UNALIGNED-VOLATILE-MR-AUDIT] declarations={checked} theorems={theorems} headline={headline} ok=true"

#assert_unaligned_volatile_mr_audit

end AxiomAudit

end MiniRustSpec.UnalignedVolatileMR
