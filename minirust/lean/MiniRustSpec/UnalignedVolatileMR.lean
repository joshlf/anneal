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
(`spec/lang/representation.md`, `spec/mem/basic.md`, or `spec/mem/tree_borrows/memory.md`)
on the corresponding definition below so `cargo test -p anneal-minirust-gen --test quotes`
verifies every quotation unambiguously.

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
- `DIV-MR-IMMUTABLE-GLOBAL-BM`: MiniRust `BasicMemory` has no per-allocation mutability flag (`AllocationKind::Global`
  is writable on `Mach`), whereas `MachTB` models read-only globals via a `Frozen` root borrow permission and faults
  `.error (.ub ...)` on writes, matching `Trusted`'s immutable `static` `.fail .ub`.
- `DIV-MR-GLOBAL-DEREF-RETURN`: `Trusted` `writeRawPtrIntrinsicReturn` fails closed `MirStepNode.unsupported`
  on `.deref` return destinations targeting a `static mut` global (and zero-sized immutable `static`), while
  faulting `.fail .ub` on non-zero-sized immutable `static` `.deref` return destinations.
- `DIV-MR-PAYLOAD-MULTI-VARIANT`: On `VariantsShape.multiple` enums with payloaded variants (e.g. `Option<bool>`),
  both `Trusted` and MiniRust reject invalid discriminant/niche bytes (e.g. `3u8`) with UB; on range-valid tags
  (`0u8`/`1u8`/`2u8`), `Trusted` fails closed `.unsupported` pending per-variant payload `TypeLayout` schema.
- `DIV-MR-V08-FIELDLESS-DECODE`: `V2026_08_01.Layout.TypeLayout` omits `variantDiscriminants`, so `V08` fails
  closed `.unsupported` on sparse fieldless tags (e.g. gap `1u8` in `{0, 2}`) and fieldless byte decoding,
  whereas `V06` and MiniRust reject gap `1u8` with UB and decode valid fieldless tags (`0u8`/`2u8`).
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

/-- MiniRust `Type::Enum` encoding of `Option<bool>` (niche tag `2 = None`, `0/1 = Some(false/true)`). -/
def mrOptionBoolTy : Gen.«Type» :=
  .Enum
    ⟨[(0, ⟨.Bool, ⟨[]⟩⟩),
      (1, ⟨mrUnit1Ty, ⟨[(⟨0⟩, (⟨.Unsigned, ⟨1⟩⟩, 2))]⟩⟩)]⟩
    ⟨.Unsigned, ⟨1⟩⟩
    (.Branch ⟨0⟩ ⟨.Unsigned, ⟨1⟩⟩ .Invalid
      ⟨[((0, 2), .Known 0), ((2, 3), .Known 1)]⟩)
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
    (live : Bool := true) (base : Int := mrBase) : Interp.Mach :=
  { prog := mrProg,
    mem :=
      { memory :=
          { allocations :=
              [{ data := data, addr := base, align := ⟨4⟩, kind := kind, live := live,
                 extra := () }],
            _phantom := ⟨⟩ },
        accesses := [] },
    intptrcast := { exposed := ⟨[]⟩ },
    threads := [], active_thread := 0, synchronized_threads := ⟨[]⟩, locks := [],
    global_ptrs := ⟨[]⟩, fn_ptrs := ⟨[]⟩, vtable_ptrs := ⟨[]⟩,
    stdout := ⟨[]⟩, stderr := ⟨[]⟩ }

def mkMachTB (data : List (Gen.AbstractByte Gen.TreeBorrowsProvenance))
    (perm : Gen.Permission := .Unprot .Unique) (kind : Gen.AllocationKind := .Global)
    (live : Bool := true) (base : Int := mrBase) : Interp.MachTB :=
  { prog := mrProg,
    mem :=
      { memory :=
          { params := { implicit_writes := false },
            mem :=
              { allocations :=
                  [{ data := data, addr := base, align := ⟨4⟩, kind := kind, live := live,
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

def mrPtr (off : Int) (base : Int := mrBase) : Interp.Ptr := ⟨base + off, some (⟨0⟩, ())⟩
/-- `MachTB` pointer using Tree Borrows provenance (`spec/mem/tree_borrows/memory.md`):
> "type TreeBorrowsProvenance = (AllocId, Path);" -/
def mrPtrTB (off : Int) (path : List Int := []) (base : Int := mrBase) :
    Gen.ThinPointer Gen.TreeBorrowsProvenance :=
  ⟨base + off, some (⟨0⟩, path)⟩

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
        wDecl (.rawPtr .mut (.adt "mr::NonZeroU32" [])) 17 ],    -- _16: *mut NonZero<u32> (G100=0)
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

/-! ### 1.1 Universal Correspondence Laws (`V06` ↔ `Mach` & `MachTB`) -/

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

/-- Universal uninhabited-type correspondence (`V06` ↔ `Mach` & `MachTB`):
- Loads at `!` fault `.fail .ub` in `Trusted` AND `.error (.ub ...)` in `mrLoad` and `mrLoadTB`.
- Stores at `!` fault `.fail .ub` in `Trusted` AND `.error (.specPanic ...)` in `mrStore` and
  `mrStoreTB` (`DIV-MR-UNINHABITED-STORE-PANIC`). -/
theorem uninhabited_load_store_parity
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (ptrVal storedVal : Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) (isNull : Bool)
    (m : Interp.Mach) (mPtr : Interp.Ptr) (mVal : Interp.Val)
    (mtb : Interp.MachTB) (mPtrTB : Gen.ThinPointer Gen.TreeBorrowsProvenance)
    (mValTB : Gen.Value Interp.TBM)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes layouts) ptrVal = .some isNull)
    (hPt : resolveIntrinsicPointeeTy? target decls layouts argOps = .some .never)
    (hUninh : isUninhabitedTy decls layouts 8
      (resolveIntrinsicPointeeFullTy decls layouts argOps .never) = true) :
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
  refine ⟨?_, mr_load_never_ub requiresAlign m mPtr, mr_loadTB_never_ub requiresAlign mtb mPtrTB,
          ?_, mr_store_never_specPanic requiresAlign m mPtr mVal,
          mr_storeTB_never_specPanic requiresAlign mtb mPtrTB mValTB⟩
  · unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hUninh]
  · unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hUninh]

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

/-- 3-way witness: unaligned `write_unaligned` / `read_unaligned` and `unaligned_volatile_store` /
`unaligned_volatile_load` of `0x11223344u32` at offset `1` of live `static mut [u8; 8]` agree across
`Trusted V06 evalTerminator`, `Mach`, and `MachTB`! -/
theorem w_unaligned_load_store_u32 :
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩))) ∧
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩))) ∧
    (∃ m1 m2,
      mrStore false (mkMach (mrPlain [1, 2, 3, 4, 5, 6, 7, 8])) (mrPtr 1) (.Int 0x11223344) mrU32Ty = .ok m1 ∧
      mrLoad false m1 (mrPtr 1) mrU32Ty = .ok (.Int 0x11223344, m2)) ∧
    (∃ mtb1 mtb2,
      mrStoreTB false (mkMachTB (mrPlain [1, 2, 3, 4, 5, 6, 7, 8])) (mrPtrTB 1) (.Int 0x11223344) mrU32Ty = .ok mtb1 ∧
      mrLoadTB false mtb1 (mrPtrTB 1) mrU32Ty = .ok (.Int 0x11223344, mtb2)) := by
  refine ⟨⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩, ?_, ?_⟩
  · let m0 := mkMach (mrPlain [1, 2, 3, 4, 5, 6, 7, 8])
    let cm1 : Gen.ConcurrentMemory Interp.BM :=
      { (mkMach (mrPlain [1, 0x44, 0x33, 0x22, 0x11, 6, 7, 8])).mem with
        accesses := [⟨.Store, .None, mrBase + 1, ⟨4⟩⟩] }
    let cm2 : Gen.ConcurrentMemory Interp.BM :=
      { cm1 with accesses := cm1.accesses ++ [⟨.Load, .None, mrBase + 1, ⟨4⟩⟩] }
    exact ⟨{ m0 with mem := cm1 }, { m0 with mem := cm2 },
      mrStore_u32_eq false m0 (mrPtr 1) 0x11223344 (mrPlain [0x44, 0x33, 0x22, 0x11]) cm1 rfl rfl rfl,
      mrLoad_u32_eq false { m0 with mem := cm1 } (mrPtr 1) (mrPlain [0x44, 0x33, 0x22, 0x11]) cm2 0x11223344 rfl rfl rfl⟩
  · let m0 := mkMachTB (mrPlain [1, 2, 3, 4, 5, 6, 7, 8])
    let cm1 : Gen.ConcurrentMemory Interp.TBM :=
      { (mkMachTB (mrPlain [1, 0x44, 0x33, 0x22, 0x11, 6, 7, 8])).mem with
        accesses := [⟨.Store, .None, mrBase + 1, ⟨4⟩⟩] }
    let cm2 : Gen.ConcurrentMemory Interp.TBM :=
      { cm1 with accesses := cm1.accesses ++ [⟨.Load, .None, mrBase + 1, ⟨4⟩⟩] }
    exact ⟨{ m0 with mem := cm1 }, { m0 with mem := cm2 },
      mrStoreTB_u32_eq false m0 (mrPtrTB 1) 0x11223344 (mrPlain [0x44, 0x33, 0x22, 0x11]) cm1 rfl rfl rfl,
      mrLoadTB_u32_eq false { m0 with mem := cm1 } (mrPtrTB 1) (mrPlain [0x44, 0x33, 0x22, 0x11]) cm2 0x11223344 rfl rfl rfl⟩

/-- 3-way witness (P0-2): `volatile_store 0x42` into live `static mut` followed by `volatile_load`
returns `0x42` (NOT initializer `0x00`) across `Trusted V06 evalTerminator`, `Mach`, and `MachTB`! -/
theorem w_static_mut_volatile_store_then_load :
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩))) ∧
    (∃ m1 m2,
      mrStore true (mkMach (mrPlain [0, 0, 0, 0]) .Global) (mrPtr 0) (.Int 0x42) mrU32Ty = .ok m1 ∧
      mrLoad true m1 (mrPtr 0) mrU32Ty = .ok (.Int 0x42, m2)) ∧
    (∃ mtb1 mtb2,
      mrStoreTB true (mkMachTB (mrPlain [0, 0, 0, 0]) (.Unprot .Unique) .Global) (mrPtrTB 0) (.Int 0x42) mrU32Ty = .ok mtb1 ∧
      mrLoadTB true mtb1 (mrPtrTB 0) mrU32Ty = .ok (.Int 0x42, mtb2)) := by
  refine ⟨⟨_, _, rfl, rfl, rfl⟩, ?_, ?_⟩
  · let m0 := mkMach (mrPlain [0, 0, 0, 0]) .Global
    let cm1 : Gen.ConcurrentMemory Interp.BM :=
      { (mkMach (mrPlain [0x42, 0, 0, 0]) .Global).mem with
        accesses := [⟨.Store, .None, mrBase + 0, ⟨4⟩⟩] }
    let cm2 : Gen.ConcurrentMemory Interp.BM :=
      { cm1 with accesses := cm1.accesses ++ [⟨.Load, .None, mrBase + 0, ⟨4⟩⟩] }
    exact ⟨{ m0 with mem := cm1 }, { m0 with mem := cm2 },
      mrStore_u32_eq true m0 (mrPtr 0) 0x42 (mrPlain [0x42, 0, 0, 0]) cm1 rfl rfl rfl,
      mrLoad_u32_eq true { m0 with mem := cm1 } (mrPtr 0) (mrPlain [0x42, 0, 0, 0]) cm2 0x42 rfl rfl rfl⟩
  · let m0 := mkMachTB (mrPlain [0, 0, 0, 0]) (.Unprot .Unique) .Global
    let cm1 : Gen.ConcurrentMemory Interp.TBM :=
      { (mkMachTB (mrPlain [0x42, 0, 0, 0]) (.Unprot .Unique) .Global).mem with
        accesses := [⟨.Store, .None, mrBase + 0, ⟨4⟩⟩] }
    let cm2 : Gen.ConcurrentMemory Interp.TBM :=
      { cm1 with accesses := cm1.accesses ++ [⟨.Load, .None, mrBase + 0, ⟨4⟩⟩] }
    exact ⟨{ m0 with mem := cm1 }, { m0 with mem := cm2 },
      mrStoreTB_u32_eq true m0 (mrPtrTB 0) 0x42 (mrPlain [0x42, 0, 0, 0]) cm1 rfl rfl rfl,
      mrLoadTB_u32_eq true { m0 with mem := cm1 } (mrPtrTB 0) (mrPlain [0x42, 0, 0, 0]) cm2 0x42 rfl rfl rfl⟩

/-- 3-way witness (P0-2 & `DIV-MR-IMMUTABLE-GLOBAL-BM`): writing to an immutable `static` faults
`.fail .ub` in `Trusted V06 evalTerminator` AND `.error (.ub ...)` on `MachTB` (`Frozen` root),
whereas `Mach` (`BasicMemory` `AllocationKind::Global`) lacks a mutability flag and succeeds. -/
theorem w_immutable_static_write_ub_and_bm_div :
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 14, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg,
      mrStoreTB true (mkMachTB (mrPlain [1, 0, 0, 0]) (.Unprot .Frozen) .Global)
        (mrPtrTB 0) (.Int 7) mrU32Ty = .error (.ub msg)) ∧
    (∃ m1,
      mrStore true (mkMach (mrPlain [1, 0, 0, 0]) .Global) (mrPtr 0) (.Int 7) mrU32Ty = .ok m1) := by
  exact ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- 3-way witness (P1-3): overlapping `volatile_copy_memory(dst=base+2, src=base+0, count=4)` over
`[1,2,3,4,5,6,7,8]` yields exact snapshot `memmove` `[1,2,1,2,3,4,7,8]` across `Trusted V06`,
`mrCopy`, and `mrCopyTB` (verifying BOTH overlap safety AND `(dst, src, count)` argument order!),
while `volatile_copy_nonoverlapping_memory` faults `.fail .ub` with `mrRangesOverlap = true`. -/
theorem w_volatile_copy_overlap_and_nonoverlapping_ub :
    (∃ s1,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8]) ∧
    (∃ m1,
      mrCopy (mkMach (mrPlain [1, 2, 3, 4, 5, 6, 7, 8])) (mrPtr 2) (mrPtr 0) 4 mrU8Ty = .ok m1 ∧
      m1.mem.memory.allocations.head?.map (·.data) = some (mrPlain [1, 2, 1, 2, 3, 4, 7, 8])) ∧
    (∃ mtb1,
      mrCopyTB (mkMachTB (mrPlain [1, 2, 3, 4, 5, 6, 7, 8])) (mrPtrTB 2) (mrPtrTB 0) 4 mrU8Ty = .ok mtb1 ∧
      mtb1.mem.memory.mem.allocations.head?.map (·.data) = some (mrPlain [1, 2, 1, 2, 3, 4, 7, 8])) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
         .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    mrRangesOverlap (mrBase + 2) (mrBase + 0) 4 = true := by
  exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl⟩

/-- 3-way witness (P1-1 & P1-3): `volatile_set_memory` byte fill on live `static mut` agrees across
`Trusted V06`, `mrSet`, and `mrSetTB`, AND `count = 0` misaligned `volatile_set_memory` /
`volatile_copy_memory` fault UB across all 3 models! -/
theorem w_volatile_set_and_zero_count_misaligned_ub :
    (∃ s1,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 100).map (·.bytes) =
        .some [some 0xAB, some 0xAB, some 0xAB, some 0xAB]) ∧
    (∃ m1,
      mrSet (mkMach (mrPlain [0, 0, 0, 0])) (mrPtr 0) 0xAB 4 mrU8Ty = .ok m1 ∧
      m1.mem.memory.allocations.head?.map (·.data) = some (mrPlain [0xAB, 0xAB, 0xAB, 0xAB])) ∧
    (∃ mtb1,
      mrSetTB (mkMachTB (mrPlain [0, 0, 0, 0])) (mrPtrTB 0) 0xAB 4 mrU8Ty = .ok mtb1 ∧
      mtb1.mem.memory.mem.allocations.head?.map (·.data) = some (mrPlain [0xAB, 0xAB, 0xAB, 0xAB])) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    mrSet (mkMach (mrPlain [0, 0, 0, 0])) (mrPtr 1) 0 0 mrU32Ty =
      .error (.ub "store to a misaligned pointer") ∧
    mrSetTB (mkMachTB (mrPlain [0, 0, 0, 0])) (mrPtrTB 1) 0 0 mrU32Ty =
      .error (.ub "store to a misaligned pointer") := by
  exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- 3-way witness (P1-2 Tree Borrows `MachTB` vs `Mach` flip):
- Read through `Disabled` tag -> UB in `Trusted V06` AND `MachTB` (succeeds on `Mach`),
- Write through `Frozen` tag -> UB in `Trusted V06` AND `MachTB` (succeeds on `Mach`),
- Write conflicting with strongly protected child -> UB in `Trusted V06` AND `MachTB` (succeeds on `Mach`). -/
theorem w_tb_disabled_frozen_protector_ub :
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg, mrLoadTB false (mkMachTB (mrPlain [1, 2, 3, 4]) (.Unprot .Disabled) .Stack) (mrPtrTB 0) mrU8Ty = .error (.ub msg)) ∧
    (∃ m1, mrLoad false (mkMach (mrPlain [1, 2, 3, 4]) .Stack) (mrPtr 0) mrU8Ty = .ok (.Int 1, m1)) ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg, mrStoreTB false (mkMachTB (mrPlain [1, 2, 3, 4]) (.Unprot .Frozen) .Stack) (mrPtrTB 0) (.Int 9) mrU8Ty = .error (.ub msg)) ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg, mrStoreTB false (mkMachTBProt (mrPlain [1, 2, 3, 4])) (mrPtrTB 0) (.Int 9) mrU8Ty = .error (.ub msg)) ∧
    (∃ m1, mrStore false (mkMach (mrPlain [1, 2, 3, 4]) .Stack) (mrPtr 0) (.Int 9) mrU8Ty = .ok m1) := by
  exact ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- 3-way witness (P1-4 `MaybeUninit<u32>` & partial-init `[0x42, U, U, U]` union preservation):
both fully uninitialized and partially initialized `MaybeUninit<u32>` loads + stores round-trip
losslessly across `Trusted V06 evalTerminator`, `Mach`, and `MachTB`! -/
theorem w_maybeuninit_and_partial_init_union :
    (∃ s1 s2,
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
      (lookupGlobalAlloc s2.memory.globals 103).map (·.bytes) =
        .some [some 0x42, none, none, none]) ∧
    (∃ m1 m2,
      mrLoad true (mkMach [.Init 0x42 none, .Uninit, .Uninit, .Uninit]) (mrPtr 0) mrMaybeUninitU32Ty =
        .ok (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]], m1) ∧
      mrStore true m1 (mrPtr 0) (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]]) mrMaybeUninitU32Ty = .ok m2) ∧
    (∃ mtb1 mtb2,
      mrLoadTB true (mkMachTB [.Init 0x42 none, .Uninit, .Uninit, .Uninit]) (mrPtrTB 0) mrMaybeUninitU32Ty =
        .ok (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]], mtb1) ∧
      mrStoreTB true mtb1 (mrPtrTB 0) (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]]) mrMaybeUninitU32Ty = .ok mtb2) := by
  exact ⟨⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩

/-- 3-way witness (P0-1 `PtrByteFrag` unaligned pointer round-trip in `static mut`):
storing and loading `*const u32` at unaligned offset `1` in `static mut [u8; 16]` preserves
provenance identically across `Trusted V06 evalTerminator`, `Mach`, and `MachTB`! -/
theorem w_ptr_byte_unaligned_static_mut :
    (∃ s1 s2,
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
      get? s2.frame.locals 5 = .some (.init (.ptr ⟨100, 4⟩ 8))) ∧
    (∃ m1 m2,
      mrStore false (mkMach (List.replicate 16 (.Init 0 none))) (mrPtr 1)
        (.Ptr ⟨mrPtr 4, none⟩) mrRawPtrTy = .ok m1 ∧
      mrLoad false m1 (mrPtr 1) mrRawPtrTy = .ok (.Ptr ⟨mrPtr 4, none⟩, m2)) ∧
    (∃ mtb1 mtb2,
      mrStoreTB false (mkMachTB (List.replicate 16 (.Init 0 none))) (mrPtrTB 1)
        (.Ptr ⟨mrPtrTB 4, none⟩) mrRawPtrTy = .ok mtb1 ∧
      mrLoadTB false mtb1 (mrPtrTB 1) mrRawPtrTy = .ok (.Ptr ⟨mrPtrTB 4, none⟩, mtb2)) := by
  exact ⟨⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩

/-- 3-way witness & direct non-vacuity instantiations of EVERY V06 universal theorem
(`checkKnownAllocAlign_iff_mr`, `rangesDisjoint_iff_mrRangesOverlap`, `uninhabited_load_store_parity`,
`sparse_enum_tag_correspondence_M`, `option_bool_invalid_niche_correspondence_M`,
`ptr_byte_unaligned_coherence_correspondence_M`, plus `NonZero<u32>` zero UB). -/
theorem w_uninhabited_enum_and_non_vacuity :
    (checkKnownAllocAlign 4 1 4 = .ub ↔ Interp.Align.is_aligned ⟨4⟩ ((0x1000 + 1 : Nat) : Int) = false) ∧
    rangesDisjoint 0 4 2 4 = !mrRangesOverlap (mrBase + 2) (mrBase + 0) 4 ∧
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
    mrLoadTB true (mkMachTB (mrPlain [1])) (mrPtrTB 0) mrSparseEnumTy =
      .error (.ub "load at type but the data in memory violates the language invariant") ∧
    mrLoadTB true (mkMachTB (mrPlain [3])) (mrPtrTB 0) mrOptionBoolTy =
      .error (.ub "load at type but the data in memory violates the language invariant") ∧
    mrLoadTB true (mkMachTB (mrPlain [0, 0, 0, 0])) (mrPtrTB 0) mrNonZeroU32Ty =
      .error (.ub "load at type but the data in memory violates the language invariant") ∧
    (evalRawPtrLoadCall true true wState
      { defPath := "core::intrinsics::volatile_load", typeArgs := [.never], fnSig := .none, isIndirect := false }
      wBody.localDecls wLayouts [] [.ptr ⟨100, 0⟩ 8] wState.frame.locals
      { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub) ∧
    (Interp.Type.decodeM (M := Interp.TBM) mrSparseEnumTy [.Init 1 none] = .ok none) ∧
    (Interp.Type.decodeM (M := Interp.TBM) mrOptionBoolTy [.Init 3 none] = .ok none) ∧
    (Interp.decodePtrM (M := Interp.TBM) (PtrByteCoherenceMR.V06.projBytes tbProv (encodePtrBytes 4 8 100 0)) =
      .ok (some ⟨(4 : Int), some (tbProv 100 0)⟩)) := by
  have hAl := checkKnownAllocAlign_iff_mr 4 1 4 0x1000 (by decide) (by decide) (by decide)
  have hUn := uninhabited_load_store_parity true true wState
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.never], fnSig := .none, isIndirect := false }
    wBody.localDecls wLayouts [] (.ptr ⟨100, 0⟩ 8) .unit wState.frame.locals
    { local_ := 1, projection := [] } (.some 1) false
    (mkMach []) (mrPtr 0) (.Tuple []) (mkMachTB []) (mrPtrTB 0) (.Tuple [])
    rfl rfl rfl
  have hSp := sparse_enum_tag_correspondence_M (M := Interp.TBM) 1
  have hOb := option_bool_invalid_niche_correspondence_M (M := Interp.TBM) 3 (by decide)
  have hPb := ptr_byte_unaligned_coherence_correspondence_M (M := Interp.TBM) tbProv 4 100 0 (by decide)
  exact ⟨hAl.2, rangesDisjoint_iff_mrRangesOverlap mrBase 0 2 4,
         rfl, rfl, rfl, rfl, rfl, rfl,
         hUn.1, hSp.2.2.2.mp rfl, hOb.2, hPb.2.1⟩

/-- Classified divergence witnesses (`V06`):
- `DIV-MR-VOLATILE-MMIO`: volatile non-null integer address `0x1000` is `.unsupported` in Trusted
  vs `.error (.ub "dereferencing pointer without provenance")` on `Mach` & `MachTB` (while
  non-volatile `read_unaligned` agrees `.ub`!).
- `DIV-MR-GLOBAL-DEREF-RETURN`: `.deref` return dest into `static mut` fails closed `.unsupported`
  and non-zero immutable `static` faults `.fail .ub`.
- `DIV-MR-PAYLOAD-MULTI-VARIANT`: payloaded `Option<bool>` at valid tag `0u8` fails closed
  `.unsupported` in Trusted vs `.ok (.Variant 0 (.Bool false), _)` in MiniRust. -/
theorem w_divergences :
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                     val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    mrLoad true (mkMach (mrPlain [0, 0, 0, 0])) ⟨0x1000, none⟩ mrU32Ty =
      .error (.ub "dereferencing pointer without provenance") ∧
    mrLoadTB true (mkMachTB (mrPlain [0, 0, 0, 0])) ⟨0x1000, none⟩ mrU32Ty =
      .error (.ub "dereferencing pointer without provenance") ∧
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
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.adt "mr::OptionBool" []]
        [.constant { ty := { kind := .rawPtr .not (.adt "mr::OptionBool" []), layoutIdx := 10 },
                     val := .scalar (.ptr ⟨108, 0⟩ 8) }]
        { local_ := 3, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    (∃ mtb1, mrLoadTB true (mkMachTB (mrPlain [0])) (mrPtrTB 0) mrOptionBoolTy =
      .ok (.Variant 0 (.Bool false), mtb1)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl⟩⟩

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
        wDecl (.rawPtr .mut (.adt "mr::NonZeroU32" [])) 17 ],    -- _16: *mut NonZero<u32> (G100 = 0)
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

/-! ### 2.1 Universal Correspondence Laws (`V08` ↔ `Mach` & `MachTB`) -/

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

theorem uninhabited_load_store_parity
    (isVolatile requiresAlign : Bool) (s : MachineState) (target : ResolvedCallTarget)
    (decls : List LocalDecl) (layouts : LayoutTable)
    (argOps : List Operand) (ptrVal storedVal : Value) (locals' : List LocalSlot)
    (dest : Place) (targetOpt : Option BasicBlockIdx) (isNull : Bool)
    (m : Interp.Mach) (mPtr : Interp.Ptr) (mVal : Interp.Val)
    (mtb : Interp.MachTB) (mPtrTB : Gen.ThinPointer Gen.TreeBorrowsProvenance)
    (mValTB : Gen.Value Interp.TBM)
    (hNull : isNullThinPtr s.memory (layoutPointerBytes layouts) ptrVal = .some isNull)
    (hPt : resolveIntrinsicPointeeTy? target decls layouts argOps = .some .never)
    (hUninh : isUninhabitedTy decls layouts 8
      (resolveIntrinsicPointeeFullTy decls layouts argOps .never) = true) :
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
  refine ⟨?_, mr_load_never_ub requiresAlign m mPtr, mr_loadTB_never_ub requiresAlign mtb mPtrTB,
          ?_, mr_store_never_specPanic requiresAlign m mPtr mVal,
          mr_storeTB_never_specPanic requiresAlign mtb mPtrTB mValTB⟩
  · unfold evalRawPtrLoadCall
    simp only [hNull, hPt, hUninh]
  · unfold evalRawPtrStoreCall
    simp only [hNull, hPt, hUninh]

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
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩))) ∧
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::intrinsics::unaligned_volatile_store" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x11223344, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::unaligned_volatile_load" [.uint .u32]
          [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 1⟩ 8) }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩))) ∧
    (∃ m1 m2,
      mrStore false (mkMach (mrPlain [1, 2, 3, 4, 5, 6, 7, 8])) (mrPtr 1) (.Int 0x11223344) mrU32Ty = .ok m1 ∧
      mrLoad false m1 (mrPtr 1) mrU32Ty = .ok (.Int 0x11223344, m2)) ∧
    (∃ mtb1 mtb2,
      mrStoreTB false (mkMachTB (mrPlain [1, 2, 3, 4, 5, 6, 7, 8])) (mrPtrTB 1) (.Int 0x11223344) mrU32Ty = .ok mtb1 ∧
      mrLoadTB false mtb1 (mrPtrTB 1) mrU32Ty = .ok (.Int 0x11223344, mtb2)) := by
  refine ⟨⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩, ?_, ?_⟩
  · let m0 := mkMach (mrPlain [1, 2, 3, 4, 5, 6, 7, 8])
    let cm1 : Gen.ConcurrentMemory Interp.BM :=
      { (mkMach (mrPlain [1, 0x44, 0x33, 0x22, 0x11, 6, 7, 8])).mem with
        accesses := [⟨.Store, .None, mrBase + 1, ⟨4⟩⟩] }
    let cm2 : Gen.ConcurrentMemory Interp.BM :=
      { cm1 with accesses := cm1.accesses ++ [⟨.Load, .None, mrBase + 1, ⟨4⟩⟩] }
    exact ⟨{ m0 with mem := cm1 }, { m0 with mem := cm2 },
      mrStore_u32_eq false m0 (mrPtr 1) 0x11223344 (mrPlain [0x44, 0x33, 0x22, 0x11]) cm1 rfl rfl rfl,
      mrLoad_u32_eq false { m0 with mem := cm1 } (mrPtr 1) (mrPlain [0x44, 0x33, 0x22, 0x11]) cm2 0x11223344 rfl rfl rfl⟩
  · let m0 := mkMachTB (mrPlain [1, 2, 3, 4, 5, 6, 7, 8])
    let cm1 : Gen.ConcurrentMemory Interp.TBM :=
      { (mkMachTB (mrPlain [1, 0x44, 0x33, 0x22, 0x11, 6, 7, 8])).mem with
        accesses := [⟨.Store, .None, mrBase + 1, ⟨4⟩⟩] }
    let cm2 : Gen.ConcurrentMemory Interp.TBM :=
      { cm1 with accesses := cm1.accesses ++ [⟨.Load, .None, mrBase + 1, ⟨4⟩⟩] }
    exact ⟨{ m0 with mem := cm1 }, { m0 with mem := cm2 },
      mrStoreTB_u32_eq false m0 (mrPtrTB 1) 0x11223344 (mrPlain [0x44, 0x33, 0x22, 0x11]) cm1 rfl rfl rfl,
      mrLoadTB_u32_eq false { m0 with mem := cm1 } (mrPtrTB 1) (mrPlain [0x44, 0x33, 0x22, 0x11]) cm2 0x11223344 rfl rfl rfl⟩

theorem w_static_mut_volatile_store_then_load :
    (∃ s1 s2,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 7, projection := [] },
           .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨0x42, 4⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 7, projection := [] }]
          { local_ := 0, projection := [] } (.some 2))
        (.some wBody) = MirStepNode.step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩))) ∧
    (∃ m1 m2,
      mrStore true (mkMach (mrPlain [0, 0, 0, 0]) .Global) (mrPtr 0) (.Int 0x42) mrU32Ty = .ok m1 ∧
      mrLoad true m1 (mrPtr 0) mrU32Ty = .ok (.Int 0x42, m2)) ∧
    (∃ mtb1 mtb2,
      mrStoreTB true (mkMachTB (mrPlain [0, 0, 0, 0]) (.Unprot .Unique) .Global) (mrPtrTB 0) (.Int 0x42) mrU32Ty = .ok mtb1 ∧
      mrLoadTB true mtb1 (mrPtrTB 0) mrU32Ty = .ok (.Int 0x42, mtb2)) := by
  refine ⟨⟨_, _, rfl, rfl, rfl⟩, ?_, ?_⟩
  · let m0 := mkMach (mrPlain [0, 0, 0, 0]) .Global
    let cm1 : Gen.ConcurrentMemory Interp.BM :=
      { (mkMach (mrPlain [0x42, 0, 0, 0]) .Global).mem with
        accesses := [⟨.Store, .None, mrBase + 0, ⟨4⟩⟩] }
    let cm2 : Gen.ConcurrentMemory Interp.BM :=
      { cm1 with accesses := cm1.accesses ++ [⟨.Load, .None, mrBase + 0, ⟨4⟩⟩] }
    exact ⟨{ m0 with mem := cm1 }, { m0 with mem := cm2 },
      mrStore_u32_eq true m0 (mrPtr 0) 0x42 (mrPlain [0x42, 0, 0, 0]) cm1 rfl rfl rfl,
      mrLoad_u32_eq true { m0 with mem := cm1 } (mrPtr 0) (mrPlain [0x42, 0, 0, 0]) cm2 0x42 rfl rfl rfl⟩
  · let m0 := mkMachTB (mrPlain [0, 0, 0, 0]) (.Unprot .Unique) .Global
    let cm1 : Gen.ConcurrentMemory Interp.TBM :=
      { (mkMachTB (mrPlain [0x42, 0, 0, 0]) (.Unprot .Unique) .Global).mem with
        accesses := [⟨.Store, .None, mrBase + 0, ⟨4⟩⟩] }
    let cm2 : Gen.ConcurrentMemory Interp.TBM :=
      { cm1 with accesses := cm1.accesses ++ [⟨.Load, .None, mrBase + 0, ⟨4⟩⟩] }
    exact ⟨{ m0 with mem := cm1 }, { m0 with mem := cm2 },
      mrStoreTB_u32_eq true m0 (mrPtrTB 0) 0x42 (mrPlain [0x42, 0, 0, 0]) cm1 rfl rfl rfl,
      mrLoadTB_u32_eq true { m0 with mem := cm1 } (mrPtrTB 0) (mrPlain [0x42, 0, 0, 0]) cm2 0x42 rfl rfl rfl⟩

theorem w_immutable_static_write_ub_and_bm_div :
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 14, projection := [] },
         .constant { ty := { kind := .uint .u32, layoutIdx := 2 }, val := .scalar (.int ⟨7, 4⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg,
      mrStoreTB true (mkMachTB (mrPlain [1, 0, 0, 0]) (.Unprot .Frozen) .Global)
        (mrPtrTB 0) (.Int 7) mrU32Ty = .error (.ub msg)) ∧
    (∃ m1,
      mrStore true (mkMach (mrPlain [1, 0, 0, 0]) .Global) (mrPtr 0) (.Int 7) mrU32Ty = .ok m1) := by
  exact ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem w_volatile_copy_overlap_and_nonoverlapping_ub :
    (∃ s1,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
           .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8]) ∧
    (∃ m1,
      mrCopy (mkMach (mrPlain [1, 2, 3, 4, 5, 6, 7, 8])) (mrPtr 2) (mrPtr 0) 4 mrU8Ty = .ok m1 ∧
      m1.mem.memory.allocations.head?.map (·.data) = some (mrPlain [1, 2, 1, 2, 3, 4, 7, 8])) ∧
    (∃ mtb1,
      mrCopyTB (mkMachTB (mrPlain [1, 2, 3, 4, 5, 6, 7, 8])) (mrPtrTB 2) (mrPtrTB 0) 4 mrU8Ty = .ok mtb1 ∧
      mtb1.mem.memory.mem.allocations.head?.map (·.data) = some (mrPlain [1, 2, 1, 2, 3, 4, 7, 8])) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 2⟩ 8) },
         .constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨102, 0⟩ 8) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    mrRangesOverlap (mrBase + 2) (mrBase + 0) 4 = true := by
  exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl⟩

theorem w_volatile_set_and_zero_count_misaligned_ub :
    (∃ s1,
      evalTerminator wState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 0⟩ 8) },
           .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0xAB, 1⟩) },
           .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨4, 8⟩) }]
          { local_ := 1, projection := [] } (.some 1))
        (.some wBody) = MirStepNode.step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 100).map (·.bytes) =
        .some [some 0xAB, some 0xAB, some 0xAB, some 0xAB]) ∧
    (∃ m1,
      mrSet (mkMach (mrPlain [0, 0, 0, 0])) (mrPtr 0) 0xAB 4 mrU8Ty = .ok m1 ∧
      m1.mem.memory.allocations.head?.map (·.data) = some (mrPlain [0xAB, 0xAB, 0xAB, 0xAB])) ∧
    (∃ mtb1,
      mrSetTB (mkMachTB (mrPlain [0, 0, 0, 0])) (mrPtrTB 0) 0xAB 4 mrU8Ty = .ok mtb1 ∧
      mtb1.mem.memory.mem.allocations.head?.map (·.data) = some (mrPlain [0xAB, 0xAB, 0xAB, 0xAB])) ∧
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 7 }, val := .scalar (.ptr ⟨100, 1⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 13 }, val := .scalar (.int ⟨0, 8⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    mrSet (mkMach (mrPlain [0, 0, 0, 0])) (mrPtr 1) 0 0 mrU32Ty =
      .error (.ub "store to a misaligned pointer") ∧
    mrSetTB (mkMachTB (mrPlain [0, 0, 0, 0])) (mrPtrTB 1) 0 0 mrU32Ty =
      .error (.ub "store to a misaligned pointer") := by
  exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem w_tb_disabled_frozen_protector_ub :
    evalTerminator wState
      (callTerm "core::ptr::read_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .not (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨1, 0⟩ 8) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg, mrLoadTB false (mkMachTB (mrPlain [1, 2, 3, 4]) (.Unprot .Disabled) .Stack) (mrPtrTB 0) mrU8Ty = .error (.ub msg)) ∧
    (∃ m1, mrLoad false (mkMach (mrPlain [1, 2, 3, 4]) .Stack) (mrPtr 0) mrU8Ty = .ok (.Int 1, m1)) ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨2, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg, mrStoreTB false (mkMachTB (mrPlain [1, 2, 3, 4]) (.Unprot .Frozen) .Stack) (mrPtrTB 0) (.Int 9) mrU8Ty = .error (.ub msg)) ∧
    evalTerminator wState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 7 }, val := .scalar (.ptr ⟨3, 0⟩ 8) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨9, 1⟩) }]
        { local_ := 1, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.fail .ub ∧
    (∃ msg, mrStoreTB false (mkMachTBProt (mrPlain [1, 2, 3, 4])) (mrPtrTB 0) (.Int 9) mrU8Ty = .error (.ub msg)) ∧
    (∃ m1, mrStore false (mkMach (mrPlain [1, 2, 3, 4]) .Stack) (mrPtr 0) (.Int 9) mrU8Ty = .ok m1) := by
  exact ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem w_maybeuninit_and_partial_init_union :
    (∃ s1 s2,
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
      (lookupGlobalAlloc s2.memory.globals 103).map (·.bytes) =
        .some [some 0x42, none, none, none]) ∧
    (∃ m1 m2,
      mrLoad true (mkMach [.Init 0x42 none, .Uninit, .Uninit, .Uninit]) (mrPtr 0) mrMaybeUninitU32Ty =
        .ok (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]], m1) ∧
      mrStore true m1 (mrPtr 0) (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]]) mrMaybeUninitU32Ty = .ok m2) ∧
    (∃ mtb1 mtb2,
      mrLoadTB true (mkMachTB [.Init 0x42 none, .Uninit, .Uninit, .Uninit]) (mrPtrTB 0) mrMaybeUninitU32Ty =
        .ok (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]], mtb1) ∧
      mrStoreTB true mtb1 (mrPtrTB 0) (.Union [[.Init 0x42 none, .Uninit, .Uninit, .Uninit]]) mrMaybeUninitU32Ty = .ok mtb2) := by
  exact ⟨⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩

theorem w_ptr_byte_unaligned_static_mut :
    (∃ s1 s2,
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
      get? s2.frame.locals 5 = .some (.init (.ptr ⟨100, 4⟩ 8))) ∧
    (∃ m1 m2,
      mrStore false (mkMach (List.replicate 16 (.Init 0 none))) (mrPtr 1)
        (.Ptr ⟨mrPtr 4, none⟩) mrRawPtrTy = .ok m1 ∧
      mrLoad false m1 (mrPtr 1) mrRawPtrTy = .ok (.Ptr ⟨mrPtr 4, none⟩, m2)) ∧
    (∃ mtb1 mtb2,
      mrStoreTB false (mkMachTB (List.replicate 16 (.Init 0 none))) (mrPtrTB 1)
        (.Ptr ⟨mrPtrTB 4, none⟩) mrRawPtrTy = .ok mtb1 ∧
      mrLoadTB false mtb1 (mrPtrTB 1) mrRawPtrTy = .ok (.Ptr ⟨mrPtrTB 4, none⟩, mtb2)) := by
  exact ⟨⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩

theorem w_uninhabited_enum_and_non_vacuity :
    (checkKnownAllocAlign 4 1 4 = .ub ↔ Interp.Align.is_aligned ⟨4⟩ ((0x1000 + 1 : Nat) : Int) = false) ∧
    rangesDisjoint 0 4 2 4 = !mrRangesOverlap (mrBase + 2) (mrBase + 0) 4 ∧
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
    mrLoadTB true (mkMachTB (mrPlain [2])) (mrPtrTB 0) mrDense2EnumTy =
      .error (.ub "load at type but the data in memory violates the language invariant") ∧
    mrLoadTB true (mkMachTB (mrPlain [3])) (mrPtrTB 0) mrOptionBoolTy =
      .error (.ub "load at type but the data in memory violates the language invariant") ∧
    mrLoadTB true (mkMachTB (mrPlain [0, 0, 0, 0])) (mrPtrTB 0) mrNonZeroU32Ty =
      .error (.ub "load at type but the data in memory violates the language invariant") ∧
    (evalRawPtrLoadCall true true wState
      { defPath := "core::intrinsics::volatile_load", typeArgs := [.never], fnSig := .none, isIndirect := false }
      wBody.localDecls wLayouts [] [.ptr ⟨100, 0⟩ 8] wState.frame.locals
      { local_ := 1, projection := [] } (.some 1) = MirStepNode.fail .ub) ∧
    (Interp.Type.decodeM (M := Interp.TBM) mrDense2EnumTy [.Init 2 none] = .ok none) ∧
    (Interp.Type.decodeM (M := Interp.TBM) mrOptionBoolTy [.Init 3 none] = .ok none) ∧
    (Interp.decodePtrM (M := Interp.TBM) (PtrByteCoherenceMR.V08.projBytes tbProv (encodePtrBytes 4 8 100 0)) =
      .ok (some ⟨(4 : Int), some (tbProv 100 0)⟩)) := by
  have hAl := checkKnownAllocAlign_iff_mr 4 1 4 0x1000 (by decide) (by decide) (by decide)
  have hUn := uninhabited_load_store_parity true true wState
    { defPath := "core::intrinsics::volatile_load", typeArgs := [.never], fnSig := .none, isIndirect := false }
    wBody.localDecls wLayouts [] (.ptr ⟨100, 0⟩ 8) .unit wState.frame.locals
    { local_ := 1, projection := [] } (.some 1) false
    (mkMach []) (mrPtr 0) (.Tuple []) (mkMachTB []) (mrPtrTB 0) (.Tuple [])
    rfl rfl rfl
  have hD2 := dense2_enum_tag_correspondence_M (M := Interp.TBM) 2
  have hOb := option_bool_invalid_niche_correspondence_M (M := Interp.TBM) 3 (by decide)
  have hPb := ptr_byte_unaligned_coherence_correspondence_M (M := Interp.TBM) tbProv 4 100 0 (by decide)
  exact ⟨hAl.2, rangesDisjoint_iff_mrRangesOverlap mrBase 0 2 4,
         rfl, rfl, rfl, rfl, rfl, rfl,
         hUn.1, hD2.2.2.2.mp rfl, hOb.2, hPb.2.1⟩

/-- Classified divergence witnesses (`V08`), including `DIV-MR-V08-FIELDLESS-DECODE`
(gap byte `1u8` in `Sparse {0, 2}` fails closed `.unsupported` in V08 while MiniRust rejects it as UB). -/
theorem w_divergences :
    evalTerminator wState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.constant { ty := { kind := .rawPtr .not (.uint .u32), layoutIdx := 7 },
                     val := .scalar (.int ⟨0x1000, 8⟩) }]
        { local_ := 0, projection := [] } (.some 1))
      (.some wBody) = MirStepNode.unsupported ∧
    mrLoad true (mkMach (mrPlain [0, 0, 0, 0])) ⟨0x1000, none⟩ mrU32Ty =
      .error (.ub "dereferencing pointer without provenance") ∧
    mrLoadTB true (mkMachTB (mrPlain [0, 0, 0, 0])) ⟨0x1000, none⟩ mrU32Ty =
      .error (.ub "dereferencing pointer without provenance") ∧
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
    mrLoadTB true (mkMachTB (mrPlain [1])) (mrPtrTB 0) mrSparseEnumTy =
      .error (.ub "load at type but the data in memory violates the language invariant") := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
    "uninhabited_load_store_parity", "option_bool_invalid_niche_correspondence_M",
    "ptr_byte_unaligned_coherence_correspondence_M",
    "w_unaligned_load_store_u32", "w_static_mut_volatile_store_then_load",
    "w_immutable_static_write_ub_and_bm_div", "w_volatile_copy_overlap_and_nonoverlapping_ub",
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
    ``part0_non_vacuity_instances,
    ``V06.sparse_enum_tag_correspondence_M, ``V08.dense2_enum_tag_correspondence_M,
    ``align_and_overlap_lockstep_parity, ``option_bool_invalid_niche_parity,
    ``w_lockstep_parity ]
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
