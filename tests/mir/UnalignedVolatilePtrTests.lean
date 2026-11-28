/-
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-/

import Lean
import Trusted.Rustc.V2026_06_01.MirSemantics.Terminators
import Trusted.Rustc.V2026_08_01.MirSemantics.Terminators
import Anneal.Mir.VolatileBridge

/-!
# Episode 2 Concrete Kernel-Checked Regression Tests:
# Unaligned & Volatile Raw-Pointer Operations (`V2026_06_01` and `V2026_08_01`)

Positive AND negative concrete `evalTerminator` regression witnesses across BOTH
`Trusted.Rustc.V2026_06_01.MirSemantics` and `Trusted.Rustc.V2026_08_01.MirSemantics`, verified
purely by kernel `rfl` / `decide +kernel` (zero `sorry`, zero `native_decide`, zero warnings,
standard axioms only, enforced by the trailing `#assert_unaligned_volatile_ptr_tests_audit`):

1. **P0-1 (`VariantsShape.multiple` & `PtrByteFrag`)**:
   - Invalid niche byte (`3u8` for `Option<bool>`), out-of-range discriminant (`2u8` for 2-variant
     fieldless `Dense2`), and sparse gap (`1u8` for `Sparse` `[0, 2]`: V06 `.fail .ub`, V08
     fail-closed `.unsupported` + out-of-range `3u8` `.fail .ub`) via BOTH `read_unaligned` &
     `volatile_load`.
   - Valid fieldless enum round-trip (`volatile_store` -> `volatile_load`: V06 exact scalar, V08
     documented fail-closed `.unsupported`), plus payloaded `Option<bool>` (`0u8`/`1u8`/`2u8`) ->
     fail-closed `.unsupported` in BOTH V06 & V08.
   - Bare-scalar wrappers: `Wrapper(Sparse)` invalid discriminant store -> `.fail .ub`,
     `Wrapper(Option<bool>)` -> `.unsupported`, `Box<u32>` non-null -> ok & null -> `.fail .ub`.
   - `PtrByteFrag` coherence: `write_unaligned::<*const u32>` / `read_unaligned::<*const u32>` at
     unaligned offset `1` of `static mut [u8; 16]` preserves provenance; spliced/corrupted bytes
     strip provenance on raw pointer load and fault `.fail .ub` on safe reference `&u32` load.
2. **P0-2 (`static mut .global` Live Memory)**:
   - `volatile_store` `0x42` into `static mut` -> `volatile_load` returns `0x42` (NOT `0x00`).
   - `write_unaligned` -> `read_unaligned` at unaligned offset `1` of `static mut [u8; 8]`.
   - Immutable `static` (`mutability = .not`) writes via `volatile_store`, `write_unaligned`,
     `volatile_copy_memory` (non-zero), and `volatile_set_memory` (non-zero) -> `.fail .ub`.
   - `.deref` return destination into immutable `static` (non-zero `u32` -> `.fail .ub`, ZST `()` ->
     `.unsupported`) and `static mut` -> `.unsupported`.
3. **P1-1 (Zero-Count & ZST Alignment / Null / `isize::MAX` / Uninhabited / Weak Align)**:
   - `count = 0` misaligned `volatile_copy_memory` (dst & src), `volatile_copy_nonoverlapping_memory`,
     and `volatile_set_memory` -> `.fail .ub`.
   - `count = 0` null `volatile_set_memory(0, 0, 0)` -> `.fail .ub`; non-volatile `read_unaligned(0)` /
     `write_unaligned(0, ...)` (including ZST `()`) -> `.fail .ub`; `volatile_copy_memory::<u32>(0, 0, 0)`
     -> ok; `volatile_copy_memory::<u32>(0, valid, 1)` (even with `exposedAllocIds ≠ []`) -> `.fail .ub`.
   - `count * size > isize::MAX` on BOTH 64-bit (`pointerBits = 64`) AND 32-bit (`pointerBits = 32`) ->
     `.fail .ub`.
   - ZST `AlignedZst` (align 16): aligned (`off = 16`) ok, misaligned (`off = 4`) -> `.fail .ub`.
   - Uninhabited `!`, `enum Empty {}`, and `(u32, Empty)` load & store -> `.fail .ub`.
   - Weak-aligned allocation (`static mut [u8; 8]` align 1 at `off=0, req=4` -> `.unsupported`;
     `static mut [u16; 4]` align 2 at `off=0, req=4` -> `.unsupported`, `off=1, req=4` -> `.fail .ub`).
4. **P1-2 (Tree Borrows & Active Protectors & Diverging Calls)**:
   - Read through `Disabled` tag -> `.fail .ub`, write through `Frozen`/`Disabled` tag -> `.fail .ub`,
     write conflicting with active protector -> `.fail .ub`.
   - Diverging call (`target = .none`): normal completion -> `.fail .ub`, preserving inner `.ub` and
     `.unsupported`.
5. **P1-3 (Overlap-Safe `volatile_copy_memory` vs Disjoint `volatile_copy_nonoverlapping_memory` & `(dst, src, count)` Arg Order)**:
   - Overlapping `volatile_copy_memory(dst=base+2, src=base+0, count=4)` on `[1..8]` -> `[1,2,1,2,3,4,7,8]`.
   - Overlapping `volatile_copy_nonoverlapping_memory` -> `.fail .ub`.
   - `volatile_set_memory` exact byte fill on BOTH stack local AND `static mut`.
6. **P1-4 (Two-Regime Volatile MMIO, `MaybeUninit`, & `const_eval_select`)**:
   - Non-null aligned integer `0x1000` (`size > 0`): `volatile_load`/`read_volatile` -> `.unsupported`,
     `read_unaligned`/`write_unaligned` -> `.fail .ub`.
   - Uninit `MaybeUninit<u32>` load + `write_volatile` roundtrip; partial-init `[0x42, U, U, U]`
     lossless preservation.
   - `const_eval_select` reaching `volatile_load`, `read_unaligned`, and `volatile_copy_memory`.
-/

set_option Elab.async false
set_option maxRecDepth 20000

namespace Anneal.UnalignedVolatilePtrTests

/-! ## §1. `V2026_06_01` Concrete `evalTerminator` Regression Suite -/

namespace V06

open Trusted.Sequence
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics

def lay (sz al : Nat) (br : BackendRepr) (fs : FieldsShape) (vs : VariantsShape)
    (uninh : Bool := false) (fls : List Nat := []) (discrs : List Nat := []) : TypeLayout :=
  { size := ⟨sz⟩, align := ⟨al⟩, backendRepr := br, fields := fs, variants := vs,
    isUninhabited := uninh, fieldLayouts := fls, variantDiscriminants := discrs }

/- Layout table indices:
   0: () (0, 1)
   1: u8 (1, 1)
   2: u32 (4, 4)
   3: bool (1, 1)
   4: ! (never: 0, 1, empty, uninh)
   5: Empty (0, 1, empty, uninh)
   6: (u32, Empty) (4, 4, arbitrary, single 0, uninh = true, fieldLayouts = [2, 5])
   7: Sparse { A = 0, B = 2 } (1, 1, multiple [0, 2], fieldless, discrs = [0, 2])
   8: Dense2 { A = 0, B = 1 } (1, 1, multiple [0, 1], fieldless, discrs = [0, 1])
   9: Option<bool> (1, 1, multiple [0, 2], payloaded, discrs = [0, 1])
  10: Wrapper(Sparse) (1, 1, scalar [0, 2], arbitrary [0] [0], single 0, fieldLayouts = [7])
  11: Wrapper(Option<bool>) (1, 1, scalar [0, 2], arbitrary [0] [0], single 0, fieldLayouts = [9])
  12: NonNull/Box<u32> (8, 8, scalar ptr [1, 2^64-1])
  13: *const/*mut thin ptr (8, 8, scalar ptr [0, 2^64-1])
  14: usize (8, 8, scalar int 64)
  15: [u8; 8] (8, 1)
  16: [u16; 4] (8, 2)
  17: [u8; 16] (16, 8)
  18: MaybeUninit<u32> (4, 4, union 2)
  19: AlignedZst (0, 16)
  20: &u32 (8, 8, scalar ptr [1, 2^64-1])
  21: (ptr,) tuple (8, 8)
  22: (ptr, ptr, usize) tuple (24, 8)
-/
def tLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true,
    entries :=
      [ lay 0 1 .memory (.arbitrary [] []) (.single 0),                                                       -- 0: ()
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 255⟩)) .primitive (.single 0),                      -- 1: u8
        lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive (.single 0),              -- 2: u32
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩)) .primitive (.single 0),                        -- 3: bool
        lay 0 1 .memory (.arbitrary [] []) .empty true,                                                       -- 4: !
        lay 0 1 .memory (.arbitrary [] []) .empty true,                                                       -- 5: Empty
        lay 4 4 .memory (.arbitrary [⟨0⟩, ⟨4⟩] [0, 1]) (.single 0) true [2, 5],                               -- 6: (u32, Empty)
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []])
          false [] [0, 2],                                                                                    -- 7: Sparse
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.arbitrary [] [], .arbitrary [] []])
          false [] [0, 1],                                                                                    -- 8: Dense2
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]])
          false [] [0, 1],                                                                                    -- 9: Option<bool>
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0]) (.single 0) false [7],  -- 10: Wrapper(Sparse)
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0]) (.single 0) false [9],  -- 11: Wrapper(Option<bool>)
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨1, 18446744073709551615⟩)) .primitive (.single 0) false [2], -- 12: Box<u32>
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [2], -- 13: *u32 (generic thin ptr)
        lay 8 8 (.scalar (.initialized (.int 64 false) ⟨0, 18446744073709551615⟩)) .primitive (.single 0),    -- 14: usize
        lay 8 1 .memory (.array ⟨1⟩ 8) (.single 0) false [1],                                                 -- 15: [u8; 8]
        lay 8 2 .memory (.array ⟨2⟩ 4) (.single 0) false [1],                                                 -- 16: [u16; 4]
        lay 16 8 .memory (.array ⟨1⟩ 16) (.single 0) false [1],                                               -- 17: [u8; 16]
        lay 4 4 (.scalar (.union (.int 32 false))) (.union 1) (.single 0),                                    -- 18: MaybeUninit<u32>
        lay 0 16 .memory (.arbitrary [] []) (.single 0),                                                      -- 19: AlignedZst
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨1, 18446744073709551615⟩)) .primitive (.single 0) false [2], -- 20: &u32
        lay 8 8 .memory (.arbitrary [⟨0⟩] [0]) (.single 0) false [13],                                        -- 21: (ptr,)
        lay 24 8 .memory (.arbitrary [⟨0⟩, ⟨8⟩, ⟨16⟩] [0, 1, 2]) (.single 0) false [13, 13, 14],              -- 22: (ptr, ptr, usize)
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [0],  -- 23: *()
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [1],  -- 24: *u8
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [4],  -- 25: *!
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [5],  -- 26: *Empty
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [6],  -- 27: *(u32, Empty)
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [7],  -- 28: *Sparse
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [8],  -- 29: *Dense2
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [9],  -- 30: *Option<bool>
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [10], -- 31: *WrapSparse
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [11], -- 32: *WrapOptBool
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [12], -- 33: *Box<u32>
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [13], -- 34: *(*const u32)
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [18], -- 35: *MaybeUninit<u32>
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [19], -- 36: *AlignedZst
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [20], -- 37: *(&u32)
        -- 38-41 `[adv ep2-B1]`: the layouts `trusted/rustc-capture` actually emits (it never
        -- writes `variantDiscriminants`, so the table is empty).
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []]),         -- 38: Sparse, no discrs
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [38], -- 39: *SparseNoDiscr
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.arbitrary [] [], .arbitrary [] []]),         -- 40: Dense2, no discrs
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [40]  -- 41: *Dense2NoDiscr
      ] }

def tLayouts32 : LayoutTable :=
  { pointerBits := 32, isLittleEndian := true,
    entries :=
      [ lay 0 1 .memory (.arbitrary [] []) (.single 0),
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 255⟩)) .primitive (.single 0),
        lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive (.single 0),
        lay 4 4 (.scalar (.initialized (.pointer 0) ⟨0, 4294967295⟩)) .primitive (.single 0) false [2],
        lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive (.single 0),
        lay 4 4 (.scalar (.initialized (.pointer 0) ⟨0, 4294967295⟩)) .primitive (.single 0) false [1] ] }

def tUnitAbi : FnAbi :=
  { args := [], ret := { layout := lay 0 1 .memory (.arbitrary [] []) (.single 0), mode := .ignore },
    conv := .rust, canUnwind := false }

def callTerm (defPath : String) (tArgs : List RigidTy) (args : List Operand)
    (dest : Place) (target : Option BasicBlockIdx) : Terminator :=
  { kind := .call
      (.constant { ty := { kind := .fnDef defPath tArgs, layoutIdx := 0 }, val := .zeroSized })
      args dest target .unreachable,
    span := "" }

def tyUnit : Ty := { kind := .tuple [], layoutIdx := 0 }
def tyU8 : Ty := { kind := .uint .u8, layoutIdx := 1 }
def tyU32 : Ty := { kind := .uint .u32, layoutIdx := 2 }
def tyNever : Ty := { kind := .never, layoutIdx := 4 }
def tyEmpty : Ty := { kind := .adt "t::Empty" [], layoutIdx := 5 }
def tyPairEmpty : Ty := { kind := .tuple [.uint .u32, .adt "t::Empty" []], layoutIdx := 6 }
def tySparse : Ty := { kind := .adt "t::Sparse" [], layoutIdx := 7 }
def tyDense2 : Ty := { kind := .adt "t::Dense2" [], layoutIdx := 8 }
def tyOptBool : Ty := { kind := .adt "t::OptionBool" [], layoutIdx := 9 }
def tyWrapSparse : Ty := { kind := .adt "t::WrapSparse" [], layoutIdx := 10 }
def tyWrapOptBool : Ty := { kind := .adt "t::WrapOptBool" [], layoutIdx := 11 }
def tyBoxU32 : Ty := { kind := .adt "alloc::boxed::Box" [.uint .u32], layoutIdx := 12 }
def ptrLayoutFor : RigidTy → Nat
  | .tuple [] => 23
  | .uint .u8 => 24
  | .uint .u32 => 13
  | .never => 25
  | .adt "t::Empty" [] => 26
  | .tuple [.uint .u32, .adt "t::Empty" []] => 27
  | .adt "t::Sparse" [] => 28
  | .adt "t::Dense2" [] => 29
  | .adt "t::OptionBool" [] => 30
  | .adt "t::WrapSparse" [] => 31
  | .adt "t::WrapOptBool" [] => 32
  | .adt "alloc::boxed::Box" _ => 33
  | .rawPtr _ _ => 34
  | .adt "core::mem::maybe_uninit::MaybeUninit" _ => 35
  | .adt "t::AlignedZst" [] => 36
  | .ref _ _ => 37
  | .adt "t::SparseNoDiscr" [] => 39
  | .adt "t::Dense2NoDiscr" [] => 41
  | _ => 13
def tyPtr (m : Mutability) (inner : RigidTy) : Ty := { kind := .rawPtr m inner, layoutIdx := ptrLayoutFor inner }
def tyUsize : Ty := { kind := .uint .usize, layoutIdx := 14 }
def tyMU32 : Ty := { kind := .adt "core::mem::maybe_uninit::MaybeUninit" [.uint .u32], layoutIdx := 18 }
def tyZst16 : Ty := { kind := .adt "t::AlignedZst" [], layoutIdx := 19 }
def tyRefU32 : Ty := { kind := .ref .not (.uint .u32), layoutIdx := 20 }
def tySparseND : Ty := { kind := .adt "t::SparseNoDiscr" [], layoutIdx := 38 }
def tyDense2ND : Ty := { kind := .adt "t::Dense2NoDiscr" [], layoutIdx := 40 }

def ptrConst (m : Mutability) (inner : RigidTy) (allocId off : Nat) : Operand :=
  .constant { ty := tyPtr m inner, val := .scalar (.ptr ⟨allocId, off⟩ 8) }

def intPtrConst (m : Mutability) (inner : RigidTy) (addr : Nat) : Operand :=
  .constant { ty := tyPtr m inner, val := .scalar (.int ⟨addr, 8⟩) }

def intConst (ty : Ty) (v sz : Nat) : Operand :=
  .constant { ty := ty, val := .scalar (.int ⟨v, sz⟩) }

def tDecls : List LocalDecl :=
  [ { ty := tyU32, mutability := .mut, debugName := none },
    { ty := tyUnit, mutability := .mut, debugName := none },
    { ty := tySparse, mutability := .mut, debugName := none },
    { ty := tyDense2, mutability := .mut, debugName := none },
    { ty := tyOptBool, mutability := .mut, debugName := none },
    { ty := tyBoxU32, mutability := .mut, debugName := none },
    { ty := tyPtr .not (.uint .u32), mutability := .mut, debugName := none },
    { ty := tyRefU32, mutability := .mut, debugName := none },
    { ty := tyMU32, mutability := .mut, debugName := none },
    { ty := tyZst16, mutability := .mut, debugName := none },
    { ty := tyNever, mutability := .mut, debugName := none },
    { ty := tyEmpty, mutability := .mut, debugName := none },
    { ty := tyPairEmpty, mutability := .mut, debugName := none },
    { ty := { kind := .array (.uint .u8) 8, layoutIdx := 15 }, mutability := .mut, debugName := none },
    { ty := tyPtr .mut (.uint .u32), mutability := .mut, debugName := none },
    { ty := tyPtr .mut (.uint .u32), mutability := .mut, debugName := none },
    { ty := tyPtr .mut (.tuple []), mutability := .mut, debugName := none },
    { ty := tyPtr .mut (.uint .u8), mutability := .mut, debugName := none },
    { ty := { kind := .tuple [.rawPtr .not (.uint .u32)], layoutIdx := 21 }, mutability := .mut, debugName := none },
    { ty := { kind := .tuple [.rawPtr .not (.uint .u32)], layoutIdx := 21 }, mutability := .mut, debugName := none },
    { ty := { kind := .tuple [.rawPtr .mut (.uint .u8), .rawPtr .not (.uint .u8), .uint .usize], layoutIdx := 22 },
      mutability := .mut, debugName := none },
    { ty := tySparseND, mutability := .mut, debugName := none },
    { ty := tyDense2ND, mutability := .mut, debugName := none } ]

/- Global allocations:
  100: static mut u32 = [0, 0, 0, 0] (align 4, mut)
  101: immutable static u32 = [1, 0, 0, 0] (align 4, not)
  102: static mut [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 8] (align 4, mut)
  103: static mut [u8; 16] = 0..0 (align 8, mut)
  104: static mut [u8; 1] = [3] (invalid Option<bool> niche / out-of-range Sparse)
  105: static mut [u8; 1] = [2] (out-of-range Dense2 / valid Sparse B / Option<bool> None)
  106: static mut [u8; 1] = [1] (gap Sparse / valid Dense2 B / Option<bool> Some(true))
  107: static mut [u8; 1] = [0] (valid Sparse A / Dense2 A / Option<bool> Some(false))
  108: static mut [u8; 4] = [none, none, none, none] (uninit MaybeUninit<u32>)
  109: static mut [u8; 4] = [some 0x42, none, none, none] (partial-init MaybeUninit<u32>)
  110: static mut [u8; 8] (align 1, weak-aligned)
  111: static mut [u16; 4] (align 2, weak-aligned)
  112: static mut [u8; 32] (align 16, for AlignedZst)
  113: static mut Box<u32> = 8 zero bytes (null Box<u32>)
  114: static mut Box<u32> = 8 bytes holding ptr ⟨100, 0⟩
-/
def tAllocs : List CapturedAllocation :=
  [ { allocId := 100, bytes := [some 0, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .mut },
    { allocId := 101, bytes := [some 1, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .not },
    { allocId := 102, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8], relocations := [], align := ⟨4⟩, mutability := .mut },
    { allocId := 103, bytes := List.replicate 16 (some 0), relocations := [], align := ⟨8⟩, mutability := .mut },
    { allocId := 104, bytes := [some 3], relocations := [], align := ⟨1⟩, mutability := .mut },
    { allocId := 105, bytes := [some 2], relocations := [], align := ⟨1⟩, mutability := .mut },
    { allocId := 106, bytes := [some 1], relocations := [], align := ⟨1⟩, mutability := .mut },
    { allocId := 107, bytes := [some 0], relocations := [], align := ⟨1⟩, mutability := .mut },
    { allocId := 108, bytes := [none, none, none, none], relocations := [], align := ⟨4⟩, mutability := .mut },
    { allocId := 109, bytes := [some 0x42, none, none, none], relocations := [], align := ⟨4⟩, mutability := .mut },
    { allocId := 110, bytes := List.replicate 8 (some 0), relocations := [], align := ⟨1⟩, mutability := .mut },
    { allocId := 111, bytes := List.replicate 8 (some 0), relocations := [], align := ⟨2⟩, mutability := .mut },
    { allocId := 112, bytes := List.replicate 32 (some 0), relocations := [], align := ⟨16⟩, mutability := .mut },
    { allocId := 113, bytes := List.replicate 8 (some 0), relocations := [], align := ⟨8⟩, mutability := .mut },
    { allocId := 114, bytes := List.replicate 8 (some 0), relocations := [(0, ⟨100, 0⟩)], align := ⟨8⟩, mutability := .mut },
    { allocId := 115,
      bytes := [some 4, some 0, some 0, some 0, some 0, some 0, some 0, some 0,
                some 8, some 0, some 0, some 0, some 0, some 0, some 0, some 0],
      relocations := [(0, ⟨100, 0⟩), (8, ⟨101, 0⟩)], align := ⟨8⟩, mutability := .mut } ]

def tBody : CapturedMir :=
  { defPath := "t::suite", argCount := 0, localDecls := tDecls, basicBlocks := [],
    layouts := tLayouts, allocations := tAllocs, typeParamCount := 0,
    phase := .runtimePostCleanup, role := .subject, fnAbi := tUnitAbi }

def tState : MachineState :=
  { frame :=
      { blockIdx := 0, stmtIdx := 0,
        locals :=
          [ .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
            .uninit, .uninit, .uninit, .uninit, .uninit,
            .init (.aggregate 0 [.scalar ⟨1, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
                                 .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩]),
            .init (.ptr ⟨100, 0⟩ 8),
            .init (.ptr ⟨101, 0⟩ 8),
            .init (.ptr ⟨101, 0⟩ 8),
            .init (.ptr ⟨10, 0⟩ 8),
            .init (.aggregate 0 [.ptr ⟨101, 0⟩ 8]),
            .init (.aggregate 0 [.ptr ⟨102, 1⟩ 8]),
            .init (.aggregate 0 [.ptr ⟨102, 2⟩ 8, .ptr ⟨102, 0⟩ 8, .scalar ⟨4, 8⟩]),
            .uninit, .uninit ] },
    memory :=
      { emptyMemory with
        globals := tAllocs,
        borrows :=
          [ { tag := 1, targetLocal := 13, targetProjection := [], perm := .disabled,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false },
            { tag := 2, targetLocal := 13, targetProjection := [], perm := .frozen,
              rangeOffset := 0, rangeLen := 8, protector := .some 9,
              targetFrameDepth := 0, allocDead := false },
            { tag := 3, targetLocal := 13, targetProjection := [], perm := .unique,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false },
            { tag := 10, targetLocal := 13, targetProjection := [], perm := .unique,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false } ],
        activeProtectors := [9] } }

def tStateNoProt : MachineState :=
  { tState with memory := { tState.memory with
      borrows :=
        [ { tag := 10, targetLocal := 13, targetProjection := [], perm := .unique,
            rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false } ],
      activeProtectors := [] } }

def tStateExposed : MachineState :=
  { tState with memory := { tState.memory with exposedAllocIds := [100] } }

def tBody32 : CapturedMir :=
  { defPath := "t::suite32", argCount := 0,
    localDecls :=
      [ { ty := { kind := .tuple [], layoutIdx := 0 }, mutability := .mut, debugName := none },
        { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 3 }, mutability := .mut, debugName := none },
        { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 5 }, mutability := .mut, debugName := none } ],
    basicBlocks := [], layouts := tLayouts32,
    allocations :=
      [ { allocId := 100, bytes := [some 0, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .mut } ],
    typeParamCount := 0, phase := .runtimePostCleanup, role := .subject, fnAbi := tUnitAbi }

def tState32 : MachineState :=
  { frame := { blockIdx := 0, stmtIdx := 0,
               locals := [.uninit, .init (.ptr ⟨100, 0⟩ 4), .init (.ptr ⟨100, 0⟩ 4)] },
    memory := { emptyMemory with globals := tBody32.allocations } }

/-! ### 1.1 P0-1 (`VariantsShape.multiple`, Bare-Scalar Wrappers, `Box<u32>`, & `PtrByteFrag`) -/

theorem p0_1_invalid_niche_and_discriminant_ub :
    -- Option<bool> invalid niche 3u8 via read_unaligned & volatile_load -> .fail .ub
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyOptBool.kind] [ptrConst .not tyOptBool.kind 104 0]
        { local_ := 4, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyOptBool.kind] [ptrConst .not tyOptBool.kind 104 0]
        { local_ := 4, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Dense2 [0, 1] out-of-range 2u8 via read_unaligned & volatile_load -> .fail .ub
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyDense2.kind] [ptrConst .not tyDense2.kind 105 0]
        { local_ := 3, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyDense2.kind] [ptrConst .not tyDense2.kind 105 0]
        { local_ := 3, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Sparse [0, 2] gap 1u8 via read_unaligned & volatile_load -> .fail .ub (V06)
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tySparse.kind] [ptrConst .not tySparse.kind 106 0]
        { local_ := 2, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tySparse.kind] [ptrConst .not tySparse.kind 106 0]
        { local_ := 2, projection := [] } (.some 1)) (.some tBody) = .fail .ub :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem p0_1_valid_fieldless_roundtrip_and_payloaded_unsupported :
    -- Valid fieldless Sparse (variant B = 2) volatile_store -> volatile_load roundtrip in V06
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_store" [tySparse.kind]
          [ptrConst .mut tySparse.kind 107 0, intConst tySparse 2 1]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::volatile_load" [tySparse.kind]
          [ptrConst .not tySparse.kind 107 0]
          { local_ := 2, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      get? s2.frame.locals 2 = .some (.init (.aggregate 1 []))) ∧
    -- Payloaded Option<bool> valid tag bytes (0u8, 1u8, 2u8) -> fail-closed .unsupported
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyOptBool.kind] [ptrConst .not tyOptBool.kind 107 0]
        { local_ := 4, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyOptBool.kind] [ptrConst .not tyOptBool.kind 106 0]
        { local_ := 4, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyOptBool.kind] [ptrConst .not tyOptBool.kind 105 0]
        { local_ := 4, projection := [] } (.some 1)) (.some tBody) = .unsupported :=
  ⟨⟨_, _, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem p0_1_bare_scalar_wrappers_and_box_u32 :
    -- Wrapper(Sparse) invalid gap 1u8 store -> .fail .ub; out-of-range 3u8 store -> .fail .ub
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [tyWrapSparse.kind]
        [ptrConst .mut tyWrapSparse.kind 107 0, intConst tyWrapSparse 1 1]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::write_unaligned" [tyWrapSparse.kind]
        [ptrConst .mut tyWrapSparse.kind 107 0, intConst tyWrapSparse 3 1]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Wrapper(Option<bool>) valid-range store -> .unsupported
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [tyWrapOptBool.kind]
        [ptrConst .mut tyWrapOptBool.kind 107 0, intConst tyWrapOptBool 0 1]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    -- Box<u32> non-null load -> ok; null load -> .fail .ub; null store -> .fail .ub
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_load" [tyBoxU32.kind]
          [ptrConst .not tyBoxU32.kind 114 0]
          { local_ := 5, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      get? s1.frame.locals 5 = .some (.init (.ptr ⟨100, 0⟩ 8))) ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyBoxU32.kind]
        [ptrConst .not tyBoxU32.kind 113 0]
        { local_ := 5, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [tyBoxU32.kind]
        [ptrConst .mut tyBoxU32.kind 114 0, intConst tyBoxU32 0 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub :=
  ⟨rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl⟩

theorem p0_1_ptr_byte_frag_unaligned_and_splice :
    -- Intact unaligned offset 1 write_unaligned::<*const u32> -> read_unaligned preserves provenance,
    -- AND partial 1-byte overwrite over a global relocation fails closed .unsupported!
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::ptr::write_unaligned" [tyPtr .not (.uint .u32) |>.kind]
          [ptrConst .mut (tyPtr .not (.uint .u32)).kind 103 1,
           ptrConst .not (.uint .u32) 100 4]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [tyPtr .not (.uint .u32) |>.kind]
          [ptrConst .not (tyPtr .not (.uint .u32)).kind 103 1]
          { local_ := 6, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      get? s2.frame.locals 6 = .some (.init (.ptr ⟨100, 4⟩ 8)) ∧
      evalTerminator s1
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [ptrConst .mut (.uint .u8) 103 1, intConst tyU8 4 1]
          { local_ := 1, projection := [] } (.some 3)) (.some tBody) = .unsupported) ∧
    -- Spliced read across two adjacent pointers (alloc 115, offset 4): decodePtrBytesNoForge strips
    -- provenance on *const u32 and rejects &u32, while evalTerminator fails closed .unsupported on
    -- mixed-provenance raw/ref reads; null bytes (alloc 113) fault .fail .ub on &u32!
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyPtr .not (.uint .u32) |>.kind]
        [ptrConst .not (tyPtr .not (.uint .u32)).kind 115 4]
        { local_ := 6, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyRefU32.kind]
        [ptrConst .not tyRefU32.kind 115 4]
        { local_ := 7, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyRefU32.kind]
        [ptrConst .not tyRefU32.kind 113 0]
        { local_ := 7, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    (let spliced := (encodePtrBytes 4 8 100 0).drop 4 ++ (encodePtrBytes 8 8 101 0).take 4
     decodePtrBytesNoForge false (.uint .u32) 8 spliced = .some (.scalar ⟨0x0000000800000000, 8⟩) ∧
     decodePtrBytesNoForge true (.uint .u32) 8 spliced = .none) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?s1, ?s2, ?h1, ?h2, ?h3, ?h4⟩
  case h1 => rfl
  case h2 => rfl
  case h3 => rfl
  case h4 => rfl

/-! ### 1.2 P0-2 (`static mut .global` Live Memory & Immutable `static` Write UB) -/

theorem p0_2_static_mut_live_and_immutable_static_ub :
    -- volatile_store 0x42 -> volatile_load returns 0x42 (NOT 0x00)
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 14, projection := [] }, intConst tyU32 0x42 4]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 14, projection := [] }]
          { local_ := 0, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩))) ∧
    -- write_unaligned -> read_unaligned at offset 1 on static mut [u8; 8]
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [ptrConst .mut (.uint .u32) 102 1, intConst tyU32 0x11223344 4]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [ptrConst .not (.uint .u32) 102 1]
          { local_ := 0, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩))) ∧
    -- Immutable static writes via ALL 4 mutating operations -> .fail .ub
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 15, projection := [] }, intConst tyU32 7 4]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::write_unaligned" [.uint .u32]
        [.copy { local_ := 15, projection := [] }, intConst tyU32 7 4]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 101 0, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 101 0, intConst tyU8 0xAA 1, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- .deref return destination: non-zero immutable static -> .fail .ub; ZST immutable static -> .unsupported; static mut -> .unsupported
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.copy { local_ := 14, projection := [] }]
        { local_ := 15, projection := [.deref] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 14, projection := [] }, intConst tyU32 1 4]
        { local_ := 16, projection := [.deref] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.copy { local_ := 14, projection := [] }]
        { local_ := 14, projection := [.deref] } (.some 1)) (.some tBody) = .unsupported :=
  ⟨⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 1.3 P1-1 (Zero-Count, ZST Alignment, Null, `isize::MAX`, Uninhabited, Weak Align) -/

theorem p1_1_zero_count_null_and_isize_max :
    -- count = 0 misaligned volatile_copy_memory (dst & src), volatile_copy_nonoverlapping_memory, volatile_set_memory -> .fail .ub
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [ptrConst .mut (.uint .u32) 102 1, ptrConst .not (.uint .u32) 102 0, intConst tyUsize 0 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [ptrConst .mut (.uint .u32) 102 0, ptrConst .not (.uint .u32) 102 1, intConst tyUsize 0 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u32]
        [ptrConst .mut (.uint .u32) 102 1, ptrConst .not (.uint .u32) 102 0, intConst tyUsize 0 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [ptrConst .mut (.uint .u32) 102 1, intConst tyU8 0 1, intConst tyUsize 0 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- count = 0 null volatile_set_memory(0, 0, 0) -> .fail .ub
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [intPtrConst .mut (.uint .u32) 0, intConst tyU8 0 1, intConst tyUsize 0 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Non-volatile read_unaligned(0) / write_unaligned(0, ...) including ZST () -> .fail .ub
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [intPtrConst .not (.uint .u32) 0] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyUnit.kind]
        [intPtrConst .not tyUnit.kind 0] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::write_unaligned" [tyUnit.kind]
        [intPtrConst .mut tyUnit.kind 0, .constant { ty := tyUnit, val := .zeroSized }]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- volatile_copy_memory::<u32>(0, 0, 0) -> ok; volatile_copy_memory::<u32>(0, valid, 1) (even exposed) -> .fail .ub
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
          [intPtrConst .mut (.uint .u32) 0, intPtrConst .not (.uint .u32) 0, intConst tyUsize 0 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1) ∧
    evalTerminator tStateExposed
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [intPtrConst .mut (.uint .u32) 0, ptrConst .not (.uint .u32) 100 0, intConst tyUsize 1 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- count * size > isize::MAX on BOTH 64-bit AND 32-bit -> .fail .ub
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [ptrConst .mut (.uint .u32) 100 0, ptrConst .not (.uint .u32) 100 0, intConst tyUsize (2 ^ 62) 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState32
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [.copy { local_ := 1, projection := [] }, .copy { local_ := 1, projection := [] },
         .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 30, 4⟩) }]
        { local_ := 0, projection := [] } (.some 1)) (.some tBody32) = .fail .ub ∧
    evalTerminator tState32
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [.copy { local_ := 2, projection := [] },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 31, 4⟩) }]
        { local_ := 0, projection := [] } (.some 1)) (.some tBody32) = .fail .ub :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem p1_1_zst_align_uninhabited_and_weak_alloc :
    -- AlignedZst (align 16): aligned @16 ok, misaligned @4 -> .fail .ub
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_load" [tyZst16.kind]
          [ptrConst .not tyZst16.kind 112 16] { local_ := 9, projection := [] } (.some 1)) (.some tBody) = .step s1) ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyZst16.kind]
        [ptrConst .not tyZst16.kind 112 4] { local_ := 9, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Uninhabited !, Empty, (u32, Empty) load & store -> .fail .ub
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.never]
        [ptrConst .not .never 100 0] { local_ := 10, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [.never]
        [ptrConst .mut .never 100 0, .constant { ty := tyNever, val := .zeroSized }]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyEmpty.kind]
        [ptrConst .not tyEmpty.kind 100 0] { local_ := 11, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyPairEmpty.kind]
        [ptrConst .not tyPairEmpty.kind 100 0] { local_ := 12, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Weak-aligned allocation: [u8; 8] (align 1, off=0, req=4) -> .unsupported; [u16; 4] (align 2, off=0 -> .unsupported, off=1 -> .fail .ub)
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [ptrConst .not (.uint .u32) 110 0] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [ptrConst .not (.uint .u32) 111 0] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [ptrConst .not (.uint .u32) 111 1] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .fail .ub :=
  ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 1.4 P1-2 (Tree Borrows, Active Protectors, & Diverging Calls) -/

theorem p1_2_tree_borrows_and_diverging_calls :
    -- Disabled read -> .fail .ub; Frozen write -> .fail .ub; Disabled write -> .fail .ub; active protector conflict -> .fail .ub
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [.uint .u8]
        [ptrConst .not (.uint .u8) 1 0] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [ptrConst .mut (.uint .u8) 2 0, intConst tyU8 9 1] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [.uint .u8]
        [ptrConst .mut (.uint .u8) 1 0, intConst tyU8 9 1] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [ptrConst .mut (.uint .u8) 3 0, intConst tyU8 9 1] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Diverging call (target = .none): normal completion -> .fail .ub; inner .ub -> .fail .ub; inner .unsupported -> .unsupported
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 14, projection := [] }, intConst tyU32 1 4]
        { local_ := 1, projection := [] } .none) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 15, projection := [] }, intConst tyU32 1 4]
        { local_ := 1, projection := [] } .none) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [intPtrConst .not (.uint .u32) 0x1000]
        { local_ := 0, projection := [] } .none) (.some tBody) = .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 1.5 P1-3 (Overlap-Safe `volatile_copy_memory`, Disjoint `volatile_copy_nonoverlapping_memory`, & `volatile_set_memory`) -/

theorem p1_3_overlap_copy_and_set_stack_and_global :
    -- Overlapping volatile_copy_memory(dst=102+2, src=102+0, count=4) -> [1,2,1,2,3,4,7,8]
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 102 2, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 4 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8]) ∧
    -- Overlapping volatile_copy_nonoverlapping_memory -> .fail .ub
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 102 2, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- volatile_set_memory on static mut AND on stack local 13
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 100 0, intConst tyU8 0xCC 1, intConst tyUsize 4 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 100).map (·.bytes) =
        .some [some 0xCC, some 0xCC, some 0xCC, some 0xCC]) ∧
    (∃ s1 s2,
      evalTerminator tStateNoProt
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [.copy { local_ := 17, projection := [] }, intConst tyU8 0xDD 1, intConst tyUsize 4 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [ptrConst .not (.uint .u32) 10 0]
          { local_ := 0, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0xDDDDDDDD, 4⟩))) :=
  ⟨⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩⟩

/-! ### 1.6 P1-4 (Two-Regime Volatile MMIO, `MaybeUninit`, & `const_eval_select`) -/

theorem p1_4_mmio_maybeuninit_and_const_eval_select :
    -- Two-regime MMIO 0x1000: volatile_load / read_volatile -> .unsupported; read_unaligned / write_unaligned -> .fail .ub
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [intPtrConst .not (.uint .u32) 0x1000] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::ptr::read_volatile" [.uint .u32]
        [intPtrConst .not (.uint .u32) 0x1000] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [intPtrConst .not (.uint .u32) 0x1000] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::write_unaligned" [.uint .u32]
        [intPtrConst .mut (.uint .u32) 0x1000, intConst tyU32 1 4] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Uninit MaybeUninit<u32> load + write_volatile roundtrip AND partial-init [0x42, U, U, U] preservation
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::ptr::read_volatile" [tyMU32.kind]
          [ptrConst .not tyMU32.kind 108 0] { local_ := 8, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::write_volatile" [tyMU32.kind]
          [ptrConst .mut tyMU32.kind 100 0, .copy { local_ := 8, projection := [] }]
          { local_ := 1, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      (lookupGlobalAlloc s2.memory.globals 100).map (·.bytes) = .some [none, none, none, none]) ∧
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::ptr::read_volatile" [tyMU32.kind]
          [ptrConst .not tyMU32.kind 109 0] { local_ := 8, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::write_volatile" [tyMU32.kind]
          [ptrConst .mut tyMU32.kind 108 0, .copy { local_ := 8, projection := [] }]
          { local_ := 1, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      (lookupGlobalAlloc s2.memory.globals 108).map (·.bytes) = .some [some 0x42, none, none, none]) ∧
    -- const_eval_select reaching volatile_load, read_unaligned, AND volatile_copy_memory!
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::const_eval_select"
          [.tuple [.rawPtr .not (.uint .u32)],
           .fnDef "t::const_fn" [],
           .fnDef "core::intrinsics::volatile_load" [.uint .u32],
           .uint .u32]
          [.copy { local_ := 18, projection := [] },
           .constant { ty := { kind := .fnDef "t::const_fn" [], layoutIdx := 0 }, val := .zeroSized },
           .constant { ty := { kind := .fnDef "core::intrinsics::volatile_load" [.uint .u32], layoutIdx := 0 }, val := .zeroSized }]
          { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      get? s1.frame.locals 0 = .some (.init (.scalar ⟨1, 4⟩))) ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::const_eval_select"
          [.tuple [.rawPtr .not (.uint .u32)],
           .fnDef "t::const_fn" [],
           .fnDef "core::ptr::read_unaligned" [.uint .u32],
           .uint .u32]
          [.copy { local_ := 19, projection := [] },
           .constant { ty := { kind := .fnDef "t::const_fn" [], layoutIdx := 0 }, val := .zeroSized },
           .constant { ty := { kind := .fnDef "core::ptr::read_unaligned" [.uint .u32], layoutIdx := 0 }, val := .zeroSized }]
          { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      get? s1.frame.locals 0 = .some (.init (.scalar ⟨0x05040302, 4⟩))) ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::const_eval_select"
          [.tuple [.rawPtr .mut (.uint .u8), .rawPtr .not (.uint .u8), .uint .usize],
           .fnDef "t::const_fn" [],
           .fnDef "core::intrinsics::volatile_copy_memory" [.uint .u8],
           .tuple []]
          [.copy { local_ := 20, projection := [] },
           .constant { ty := { kind := .fnDef "t::const_fn" [], layoutIdx := 0 }, val := .zeroSized },
           .constant { ty := { kind := .fnDef "core::intrinsics::volatile_copy_memory" [.uint .u8], layoutIdx := 0 }, val := .zeroSized }]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8]) :=
  ⟨rfl, rfl, rfl, rfl, ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩,
   ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-! ### 1.7 `[adv ep2-B1]` Discriminating Controls

Each negative witness above is paired here with a positive control (or a second negative
witness) that isolates the guard it is meant to exercise, so a regression elsewhere (dangling
pointer, out-of-bounds, wrong layout) cannot satisfy the test for the wrong reason:

* the active-protector `.fail .ub` flips to `.step` once `activeProtectors := []` with the
  same borrow stack, while `Frozen` reads stay `.step`;
* exact-range Tree Borrows: an in-range read through tag `10` steps, a read/write one byte past
  `rangeLen` is `.fail .ub`;
* `isize::MAX`: the overflow `.fail .ub` fires even on provenance-free volatile MMIO addresses,
  where an in-range count fails closed `.unsupported` (so it is not an out-of-bounds artifact),
  on BOTH 64-bit and 32-bit;
* `PtrByteFrag` through `volatile_copy_memory` / `volatile_set_memory`: a byte copy carries
  provenance to an unaligned offset, a full overwrite strips it, and a partial overwrite of a
  relocation fails closed `.unsupported`;
* `volatile_copy_nonoverlapping_memory` disjointness is exact (adjacent ranges step, a one-byte
  overlap and `dst = src` with `count = 1` are `.fail .ub`, `count = 0` with `dst = src` steps);
* zero-byte copies/sets into an immutable `static` step (no false `.ub`), and out-of-bounds
  sets/copies are `.fail .ub`;
* `VariantsShape.multiple` positive controls: valid `Dense2`/`Sparse` loads decode to the
  exact variant index, and a direct `Sparse` gap store is `.fail .ub` in V06.
-/

def tStateNP2 : MachineState :=
  { tState with memory := { tState.memory with activeProtectors := [] } }

theorem b1_tree_borrows_protector_and_range_controls :
    -- Same write through tag 3 that is `.fail .ub` under protector 9 steps without it.
    (∃ s1,
      evalTerminator tStateNP2
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [ptrConst .mut (.uint .u8) 3 0, intConst tyU8 9 1] { local_ := 1, projection := [] } (.some 1))
        (.some tBody) = .step s1 ∧
      get? s1.frame.locals 13 = .some (.init (.aggregate 0 [.scalar ⟨9, 1⟩, .scalar ⟨2, 1⟩,
        .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩, .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩]))) ∧
    -- Frozen (protected) and Unique tags still permit reads.
    (∃ s1, evalTerminator tState
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [ptrConst .not (.uint .u8) 2 0] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1) ∧
    (∃ s1, evalTerminator tState
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [ptrConst .not (.uint .u8) 3 0] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1) ∧
    -- Foreign write through tag 3 disables Frozen tag 2: a later read through tag 2 is `.fail .ub`.
    (∃ s1,
      evalTerminator tStateNP2
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [ptrConst .mut (.uint .u8) 3 0, intConst tyU8 9 1] { local_ := 1, projection := [] } (.some 1))
        (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [ptrConst .not (.uint .u8) 2 0] { local_ := 1, projection := [] } (.some 2)) (.some tBody) = .fail .ub) ∧
    -- Exact range: [4, 8) in range steps; [6, 10) and [5, 9) overrun rangeLen = 8.
    (∃ s1,
      evalTerminator tStateNoProt
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [ptrConst .not (.uint .u32) 10 4] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      get? s1.frame.locals 0 = .some (.init (.scalar ⟨0x08070605, 4⟩))) ∧
    evalTerminator tStateNoProt
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [ptrConst .not (.uint .u32) 10 6] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tStateNoProt
      (callTerm "core::ptr::write_unaligned" [.uint .u32]
        [ptrConst .mut (.uint .u32) 10 5, intConst tyU32 1 4] { local_ := 1, projection := [] } (.some 1))
      (.some tBody) = .fail .ub :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl⟩

theorem b1_isize_max_not_an_oob_artifact :
    -- MMIO regime: in-range count fails closed, overflowing count is `.fail .ub` (64-bit).
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [intPtrConst .mut (.uint .u32) 0x1000, intPtrConst .not (.uint .u32) 0x2000, intConst tyUsize 1 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [intPtrConst .mut (.uint .u32) 0x1000, intPtrConst .not (.uint .u32) 0x2000, intConst tyUsize (2 ^ 62) 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [intPtrConst .mut (.uint .u8) 0x1000, intConst tyU8 0 1, intConst tyUsize 1 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [intPtrConst .mut (.uint .u8) 0x1000, intConst tyU8 0 1, intConst tyUsize (2 ^ 63) 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Boundary: count * size = isize::MAX is NOT the overflow guard (MMIO -> `.unsupported`).
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [intPtrConst .mut (.uint .u8) 0x1000, intConst tyU8 0 1, intConst tyUsize (2 ^ 63 - 1) 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    -- 32-bit: same split at 2^31 - 1.
    evalTerminator tState32
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 5 }, val := .scalar (.int ⟨0x1000, 4⟩) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 31 - 1, 4⟩) }]
        { local_ := 0, projection := [] } (.some 1)) (.some tBody32) = .unsupported ∧
    evalTerminator tState32
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 5 }, val := .scalar (.int ⟨0x1000, 4⟩) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 31, 4⟩) }]
        { local_ := 0, projection := [] } (.some 1)) (.some tBody32) = .fail .ub :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b1_ptr_byte_frag_through_copy_and_set :
    -- Byte copy of a pointer to an unaligned offset carries its relocation.
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 103 1, ptrConst .not (.uint .u8) 114 0, intConst tyUsize 8 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 103).map (·.relocations) = .some [(1, ⟨100, 0⟩)] ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [tyPtr .not (.uint .u32) |>.kind]
          [ptrConst .not (tyPtr .not (.uint .u32)).kind 103 1]
          { local_ := 6, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      get? s2.frame.locals 6 = .some (.init (.ptr ⟨100, 0⟩ 8))) ∧
    -- Full overwrite strips provenance: the reloaded pointer is the integer 0.
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 114 0, intConst tyU8 0 1, intConst tyUsize 8 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 114).map (·.relocations) = .some [] ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [tyPtr .not (.uint .u32) |>.kind]
          [ptrConst .not (tyPtr .not (.uint .u32)).kind 114 0]
          { local_ := 6, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      get? s2.frame.locals 6 = .some (.init (.scalar ⟨0, 8⟩))) ∧
    -- Partial overwrite of a relocation (set or copy) fails closed.
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 114 3, intConst tyU8 7 1, intConst tyUsize 1 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 114 2, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 2 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    -- Pointer bytes read back as an integer fail closed (no forged address).
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [ptrConst .not (.uint .u32) 114 0] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .unsupported :=
  ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem b1_disjointness_bounds_and_zero_byte_immutable :
    -- Adjacent ranges are disjoint (both directions); one-byte overlap and dst = src are `.ub`.
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 102 4, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 4 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 3, some 4, some 1, some 2, some 3, some 4]) ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 102 0, ptrConst .not (.uint .u8) 102 4, intConst tyUsize 4 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 5, some 6, some 7, some 8, some 5, some 6, some 7, some 8]) ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 102 3, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 102 0, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 1 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 102 0, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 0 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1) ∧
    -- Backward overlapping volatile_copy_memory is also an exact memmove.
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 102 0, ptrConst .not (.uint .u8) 102 2, intConst tyUsize 4 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 3, some 4, some 5, some 6, some 5, some 6, some 7, some 8]) ∧
    -- Out of bounds by one byte: set, copy dst, copy src.
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 102 6, intConst tyU8 1 1, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 102 6, ptrConst .not (.uint .u8) 100 0, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 102 0, ptrConst .not (.uint .u8) 100 2, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Zero-byte set/copy into an immutable static is not a write: `.step`, not false `.ub`.
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 101 0, intConst tyU8 0xAA 1, intConst tyUsize 0 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1) ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 101 0, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 0 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem b1_multiple_variant_positive_controls :
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_load" [tyDense2.kind] [ptrConst .not tyDense2.kind 106 0]
          { local_ := 3, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      get? s1.frame.locals 3 = .some (.init (.aggregate 1 []))) ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::ptr::read_unaligned" [tySparse.kind] [ptrConst .not tySparse.kind 105 0]
          { local_ := 2, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      get? s1.frame.locals 2 = .some (.init (.aggregate 1 []))) ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::ptr::read_unaligned" [tySparse.kind] [ptrConst .not tySparse.kind 107 0]
          { local_ := 2, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      get? s1.frame.locals 2 = .some (.init (.aggregate 0 []))) ∧
    -- Direct (unwrapped) Sparse gap store `1u8` is `.fail .ub` in V06.
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [tySparse.kind]
        [ptrConst .mut tySparse.kind 107 0, intConst tySparse 1 1]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl⟩

/-- `[adv ep2-B1]` TCB regression (`emptyDiscriminantTableDense`): with the empty
`variantDiscriminants` table that `trusted/rustc-capture` emits, the V06 codec used to read the
tag as the variant index, so `enum Sparse { A = 0, B = 2 }` (`vr = [0, 2]`) decoded the invalid
gap tag `1` as variant `B` (missed UB) and rejected the valid tag `2` (false UB). A sparse range
without a table now fails closed `.unsupported`; out-of-range tags stay `.fail .ub`; a dense
`[0, n - 1]` range (where every in-range tag is a declared discriminant) still decodes. -/
theorem b1_v06_empty_discriminant_table_fail_closed :
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tySparseND.kind] [ptrConst .not tySparseND.kind 106 0]
        { local_ := 21, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tySparseND.kind] [ptrConst .not tySparseND.kind 106 0]
        { local_ := 21, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tySparseND.kind] [ptrConst .not tySparseND.kind 105 0]
        { local_ := 21, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tySparseND.kind] [ptrConst .not tySparseND.kind 104 0]
        { local_ := 21, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [tySparseND.kind]
        [ptrConst .mut tySparseND.kind 107 0, intConst tySparseND 1 1]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_load" [tyDense2ND.kind] [ptrConst .not tyDense2ND.kind 106 0]
          { local_ := 22, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      get? s1.frame.locals 22 = .some (.init (.aggregate 1 []))) ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyDense2ND.kind] [ptrConst .not tyDense2ND.kind 105 0]
        { local_ := 22, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    emptyDiscriminantTableDense (.initialized (.int 8 false) ⟨0, 2⟩) 2 = false ∧
    emptyDiscriminantTableDense (.initialized (.int 8 false) ⟨255, 1⟩) 3 = false ∧
    emptyDiscriminantTableDense (.initialized (.int 8 false) ⟨1, 2⟩) 2 = false ∧
    emptyDiscriminantTableDense (.initialized (.int 8 false) ⟨0, 1⟩) 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

end V06

/-! ## §2. `V2026_08_01` Concrete `evalTerminator` Regression Suite (Lockstep Twin) -/

namespace V08

open Trusted.Sequence
open Trusted.Rustc.V2026_08_01.Layout
open Trusted.Rustc.V2026_08_01.MirAst
open Trusted.Rustc.V2026_08_01.MirSemantics

def lay (sz al : Nat) (br : BackendRepr) (fs : FieldsShape) (vs : VariantsShape)
    (uninh : Bool := false) (fls : List Nat := []) : TypeLayout :=
  { size := ⟨sz⟩, align := ⟨al⟩, backendRepr := br, fields := fs, variants := vs,
    isUninhabited := uninh, fieldLayouts := fls }

def tLayouts : LayoutTable :=
  { pointerBits := 64, isLittleEndian := true,
    entries :=
      [ lay 0 1 .memory (.arbitrary [] []) (.single 0),
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 255⟩)) .primitive (.single 0),
        lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive (.single 0),
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩)) .primitive (.single 0),
        lay 0 1 .memory (.arbitrary [] []) .empty true,
        lay 0 1 .memory (.arbitrary [] []) .empty true,
        lay 4 4 .memory (.arbitrary [⟨0⟩, ⟨4⟩] [0, 1]) (.single 0) true [2, 5],
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [] []]),
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 1⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 1⟩) 0 [.arbitrary [] [], .arbitrary [] []]),
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0])
          (.multiple (.initialized (.int 8 false) ⟨0, 2⟩) 0 [.arbitrary [] [], .arbitrary [⟨0⟩] [0]]),
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0]) (.single 0) false [7],
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 2⟩)) (.arbitrary [⟨0⟩] [0]) (.single 0) false [9],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨1, 18446744073709551615⟩)) .primitive (.single 0) false [2],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [2],
        lay 8 8 (.scalar (.initialized (.int 64 false) ⟨0, 18446744073709551615⟩)) .primitive (.single 0),
        lay 8 1 .memory (.array ⟨1⟩ 8) (.single 0) false [1],
        lay 8 2 .memory (.array ⟨2⟩ 4) (.single 0) false [1],
        lay 16 8 .memory (.array ⟨1⟩ 16) (.single 0) false [1],
        lay 4 4 (.scalar (.union (.int 32 false))) (.union 1) (.single 0),
        lay 0 16 .memory (.arbitrary [] []) (.single 0),
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨1, 18446744073709551615⟩)) .primitive (.single 0) false [2],
        lay 8 8 .memory (.arbitrary [⟨0⟩] [0]) (.single 0) false [13],
        lay 24 8 .memory (.arbitrary [⟨0⟩, ⟨8⟩, ⟨16⟩] [0, 1, 2]) (.single 0) false [13, 13, 14],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [0],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [1],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [4],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [5],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [6],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [7],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [8],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [9],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [10],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [11],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [12],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [13],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [18],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [19],
        lay 8 8 (.scalar (.initialized (.pointer 0) ⟨0, 18446744073709551615⟩)) .primitive (.single 0) false [20]
      ] }

def tLayouts32 : LayoutTable :=
  { pointerBits := 32, isLittleEndian := true,
    entries :=
      [ lay 0 1 .memory (.arbitrary [] []) (.single 0),
        lay 1 1 (.scalar (.initialized (.int 8 false) ⟨0, 255⟩)) .primitive (.single 0),
        lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive (.single 0),
        lay 4 4 (.scalar (.initialized (.pointer 0) ⟨0, 4294967295⟩)) .primitive (.single 0) false [2],
        lay 4 4 (.scalar (.initialized (.int 32 false) ⟨0, 4294967295⟩)) .primitive (.single 0),
        lay 4 4 (.scalar (.initialized (.pointer 0) ⟨0, 4294967295⟩)) .primitive (.single 0) false [1] ] }

def tUnitAbi : FnAbi :=
  { args := [], ret := { layout := lay 0 1 .memory (.arbitrary [] []) (.single 0), mode := .ignore },
    conv := .rust, canUnwind := false }

def callTerm (defPath : String) (tArgs : List RigidTy) (args : List Operand)
    (dest : Place) (target : Option BasicBlockIdx) : Terminator :=
  { kind := .call
      (.constant { ty := { kind := .fnDef defPath tArgs, layoutIdx := 0 }, val := .zeroSized })
      args dest target .unreachable,
    span := "" }

def tyUnit : Ty := { kind := .tuple [], layoutIdx := 0 }
def tyU8 : Ty := { kind := .uint .u8, layoutIdx := 1 }
def tyU32 : Ty := { kind := .uint .u32, layoutIdx := 2 }
def tyNever : Ty := { kind := .never, layoutIdx := 4 }
def tyEmpty : Ty := { kind := .adt "t::Empty" [], layoutIdx := 5 }
def tyPairEmpty : Ty := { kind := .tuple [.uint .u32, .adt "t::Empty" []], layoutIdx := 6 }
def tySparse : Ty := { kind := .adt "t::Sparse" [], layoutIdx := 7 }
def tyDense2 : Ty := { kind := .adt "t::Dense2" [], layoutIdx := 8 }
def tyOptBool : Ty := { kind := .adt "t::OptionBool" [], layoutIdx := 9 }
def tyWrapSparse : Ty := { kind := .adt "t::WrapSparse" [], layoutIdx := 10 }
def tyWrapOptBool : Ty := { kind := .adt "t::WrapOptBool" [], layoutIdx := 11 }
def tyBoxU32 : Ty := { kind := .adt "alloc::boxed::Box" [.uint .u32], layoutIdx := 12 }
def ptrLayoutFor : RigidTy → Nat
  | .tuple [] => 23
  | .uint .u8 => 24
  | .uint .u32 => 13
  | .never => 25
  | .adt "t::Empty" [] => 26
  | .tuple [.uint .u32, .adt "t::Empty" []] => 27
  | .adt "t::Sparse" [] => 28
  | .adt "t::Dense2" [] => 29
  | .adt "t::OptionBool" [] => 30
  | .adt "t::WrapSparse" [] => 31
  | .adt "t::WrapOptBool" [] => 32
  | .adt "alloc::boxed::Box" _ => 33
  | .rawPtr _ _ => 34
  | .adt "core::mem::maybe_uninit::MaybeUninit" _ => 35
  | .adt "t::AlignedZst" [] => 36
  | .ref _ _ => 37
  | _ => 13
def tyPtr (m : Mutability) (inner : RigidTy) : Ty := { kind := .rawPtr m inner, layoutIdx := ptrLayoutFor inner }
def tyUsize : Ty := { kind := .uint .usize, layoutIdx := 14 }
def tyMU32 : Ty := { kind := .adt "core::mem::maybe_uninit::MaybeUninit" [.uint .u32], layoutIdx := 18 }
def tyZst16 : Ty := { kind := .adt "t::AlignedZst" [], layoutIdx := 19 }
def tyRefU32 : Ty := { kind := .ref .not (.uint .u32), layoutIdx := 20 }

def ptrConst (m : Mutability) (inner : RigidTy) (allocId off : Nat) : Operand :=
  .constant { ty := tyPtr m inner, val := .scalar (.ptr ⟨allocId, off⟩ 8) }

def intPtrConst (m : Mutability) (inner : RigidTy) (addr : Nat) : Operand :=
  .constant { ty := tyPtr m inner, val := .scalar (.int ⟨addr, 8⟩) }

def intConst (ty : Ty) (v sz : Nat) : Operand :=
  .constant { ty := ty, val := .scalar (.int ⟨v, sz⟩) }

def tDecls : List LocalDecl :=
  [ { ty := tyU32, mutability := .mut, debugName := none },
    { ty := tyUnit, mutability := .mut, debugName := none },
    { ty := tySparse, mutability := .mut, debugName := none },
    { ty := tyDense2, mutability := .mut, debugName := none },
    { ty := tyOptBool, mutability := .mut, debugName := none },
    { ty := tyBoxU32, mutability := .mut, debugName := none },
    { ty := tyPtr .not (.uint .u32), mutability := .mut, debugName := none },
    { ty := tyRefU32, mutability := .mut, debugName := none },
    { ty := tyMU32, mutability := .mut, debugName := none },
    { ty := tyZst16, mutability := .mut, debugName := none },
    { ty := tyNever, mutability := .mut, debugName := none },
    { ty := tyEmpty, mutability := .mut, debugName := none },
    { ty := tyPairEmpty, mutability := .mut, debugName := none },
    { ty := { kind := .array (.uint .u8) 8, layoutIdx := 15 }, mutability := .mut, debugName := none },
    { ty := tyPtr .mut (.uint .u32), mutability := .mut, debugName := none },
    { ty := tyPtr .mut (.uint .u32), mutability := .mut, debugName := none },
    { ty := tyPtr .mut (.tuple []), mutability := .mut, debugName := none },
    { ty := tyPtr .mut (.uint .u8), mutability := .mut, debugName := none },
    { ty := { kind := .tuple [.rawPtr .not (.uint .u32)], layoutIdx := 21 }, mutability := .mut, debugName := none },
    { ty := { kind := .tuple [.rawPtr .not (.uint .u32)], layoutIdx := 21 }, mutability := .mut, debugName := none },
    { ty := { kind := .tuple [.rawPtr .mut (.uint .u8), .rawPtr .not (.uint .u8), .uint .usize], layoutIdx := 22 },
      mutability := .mut, debugName := none } ]

def tAllocs : List CapturedAllocation :=
  [ { allocId := 100, bytes := [some 0, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .mut },
    { allocId := 101, bytes := [some 1, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .not },
    { allocId := 102, bytes := [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8], relocations := [], align := ⟨4⟩, mutability := .mut },
    { allocId := 103, bytes := List.replicate 16 (some 0), relocations := [], align := ⟨8⟩, mutability := .mut },
    { allocId := 104, bytes := [some 3], relocations := [], align := ⟨1⟩, mutability := .mut },
    { allocId := 105, bytes := [some 2], relocations := [], align := ⟨1⟩, mutability := .mut },
    { allocId := 106, bytes := [some 1], relocations := [], align := ⟨1⟩, mutability := .mut },
    { allocId := 107, bytes := [some 0], relocations := [], align := ⟨1⟩, mutability := .mut },
    { allocId := 108, bytes := [none, none, none, none], relocations := [], align := ⟨4⟩, mutability := .mut },
    { allocId := 109, bytes := [some 0x42, none, none, none], relocations := [], align := ⟨4⟩, mutability := .mut },
    { allocId := 110, bytes := List.replicate 8 (some 0), relocations := [], align := ⟨1⟩, mutability := .mut },
    { allocId := 111, bytes := List.replicate 8 (some 0), relocations := [], align := ⟨2⟩, mutability := .mut },
    { allocId := 112, bytes := List.replicate 32 (some 0), relocations := [], align := ⟨16⟩, mutability := .mut },
    { allocId := 113, bytes := List.replicate 8 (some 0), relocations := [], align := ⟨8⟩, mutability := .mut },
    { allocId := 114, bytes := List.replicate 8 (some 0), relocations := [(0, ⟨100, 0⟩)], align := ⟨8⟩, mutability := .mut },
    { allocId := 115,
      bytes := [some 4, some 0, some 0, some 0, some 0, some 0, some 0, some 0,
                some 8, some 0, some 0, some 0, some 0, some 0, some 0, some 0],
      relocations := [(0, ⟨100, 0⟩), (8, ⟨101, 0⟩)], align := ⟨8⟩, mutability := .mut } ]

def tBody : CapturedMir :=
  { defPath := "t::suite", argCount := 0, localDecls := tDecls, basicBlocks := [],
    layouts := tLayouts, allocations := tAllocs, typeParamCount := 0,
    phase := .runtimePostCleanup, role := .subject, fnAbi := tUnitAbi }

def tState : MachineState :=
  { frame :=
      { blockIdx := 0, stmtIdx := 0,
        locals :=
          [ .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit,
            .uninit, .uninit, .uninit, .uninit, .uninit,
            .init (.aggregate 0 [.scalar ⟨1, 1⟩, .scalar ⟨2, 1⟩, .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩,
                                 .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩]),
            .init (.ptr ⟨100, 0⟩ 8),
            .init (.ptr ⟨101, 0⟩ 8),
            .init (.ptr ⟨101, 0⟩ 8),
            .init (.ptr ⟨10, 0⟩ 8),
            .init (.aggregate 0 [.ptr ⟨101, 0⟩ 8]),
            .init (.aggregate 0 [.ptr ⟨102, 1⟩ 8]),
            .init (.aggregate 0 [.ptr ⟨102, 2⟩ 8, .ptr ⟨102, 0⟩ 8, .scalar ⟨4, 8⟩]) ] },
    memory :=
      { emptyMemory with
        globals := tAllocs,
        borrows :=
          [ { tag := 1, targetLocal := 13, targetProjection := [], perm := .disabled,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false },
            { tag := 2, targetLocal := 13, targetProjection := [], perm := .frozen,
              rangeOffset := 0, rangeLen := 8, protector := .some 9,
              targetFrameDepth := 0, allocDead := false },
            { tag := 3, targetLocal := 13, targetProjection := [], perm := .unique,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false },
            { tag := 10, targetLocal := 13, targetProjection := [], perm := .unique,
              rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false } ],
        activeProtectors := [9] } }

def tStateNoProt : MachineState :=
  { tState with memory := { tState.memory with
      borrows :=
        [ { tag := 10, targetLocal := 13, targetProjection := [], perm := .unique,
            rangeOffset := 0, rangeLen := 8, targetFrameDepth := 0, allocDead := false } ],
      activeProtectors := [] } }

def tStateExposed : MachineState :=
  { tState with memory := { tState.memory with exposedAllocIds := [100] } }

def tBody32 : CapturedMir :=
  { defPath := "t::suite32", argCount := 0,
    localDecls :=
      [ { ty := { kind := .tuple [], layoutIdx := 0 }, mutability := .mut, debugName := none },
        { ty := { kind := .rawPtr .mut (.uint .u32), layoutIdx := 3 }, mutability := .mut, debugName := none },
        { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 5 }, mutability := .mut, debugName := none } ],
    basicBlocks := [], layouts := tLayouts32,
    allocations :=
      [ { allocId := 100, bytes := [some 0, some 0, some 0, some 0], relocations := [], align := ⟨4⟩, mutability := .mut } ],
    typeParamCount := 0, phase := .runtimePostCleanup, role := .subject, fnAbi := tUnitAbi }

def tState32 : MachineState :=
  { frame := { blockIdx := 0, stmtIdx := 0,
               locals := [.uninit, .init (.ptr ⟨100, 0⟩ 4), .init (.ptr ⟨100, 0⟩ 4)] },
    memory := { emptyMemory with globals := tBody32.allocations } }

/-! ### 2.1 P0-1 (`VariantsShape.multiple`, Bare-Scalar Wrappers, `Box<u32>`, & `PtrByteFrag`) -/

theorem p0_1_invalid_niche_and_discriminant_ub :
    -- Option<bool> invalid niche 3u8 -> .fail .ub
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyOptBool.kind] [ptrConst .not tyOptBool.kind 104 0]
        { local_ := 4, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyOptBool.kind] [ptrConst .not tyOptBool.kind 104 0]
        { local_ := 4, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Dense2 [0, 1] out-of-range 2u8 -> .fail .ub
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyDense2.kind] [ptrConst .not tyDense2.kind 105 0]
        { local_ := 3, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyDense2.kind] [ptrConst .not tyDense2.kind 105 0]
        { local_ := 3, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Sparse [0, 2] out-of-range 3u8 -> .fail .ub; gap 1u8 -> fail-closed .unsupported in V08 (no variantDiscriminants)
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tySparse.kind] [ptrConst .not tySparse.kind 104 0]
        { local_ := 2, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tySparse.kind] [ptrConst .not tySparse.kind 106 0]
        { local_ := 2, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tySparse.kind] [ptrConst .not tySparse.kind 106 0]
        { local_ := 2, projection := [] } (.some 1)) (.some tBody) = .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem p0_1_v08_fieldless_failclosed_and_payloaded_unsupported :
    -- V08 lacks variantDiscriminants so valid fieldless volatile_load fails closed .unsupported
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyDense2.kind]
        [ptrConst .not tyDense2.kind 107 0]
        { local_ := 3, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    -- Payloaded Option<bool> valid tag bytes (0u8, 1u8, 2u8) -> fail-closed .unsupported
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyOptBool.kind] [ptrConst .not tyOptBool.kind 107 0]
        { local_ := 4, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyOptBool.kind] [ptrConst .not tyOptBool.kind 106 0]
        { local_ := 4, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyOptBool.kind] [ptrConst .not tyOptBool.kind 105 0]
        { local_ := 4, projection := [] } (.some 1)) (.some tBody) = .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem p0_1_bare_scalar_wrappers_and_box_u32 :
    -- Wrapper(Sparse) out-of-range 3u8 store -> .fail .ub; gap 1u8 -> fail-closed .unsupported in V08
    evalTerminator tState
      (callTerm "core::ptr::write_unaligned" [tyWrapSparse.kind]
        [ptrConst .mut tyWrapSparse.kind 107 0, intConst tyWrapSparse 3 1]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [tyWrapSparse.kind]
        [ptrConst .mut tyWrapSparse.kind 107 0, intConst tyWrapSparse 1 1]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    -- Wrapper(Option<bool>) valid-range store -> .unsupported
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [tyWrapOptBool.kind]
        [ptrConst .mut tyWrapOptBool.kind 107 0, intConst tyWrapOptBool 0 1]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    -- Box<u32> non-null load -> ok; null load -> .fail .ub; null store -> .fail .ub
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_load" [tyBoxU32.kind]
          [ptrConst .not tyBoxU32.kind 114 0]
          { local_ := 5, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      get? s1.frame.locals 5 = .some (.init (.ptr ⟨100, 0⟩ 8))) ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyBoxU32.kind]
        [ptrConst .not tyBoxU32.kind 113 0]
        { local_ := 5, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [tyBoxU32.kind]
        [ptrConst .mut tyBoxU32.kind 114 0, intConst tyBoxU32 0 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub :=
  ⟨rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl⟩

theorem p0_1_ptr_byte_frag_unaligned_and_splice :
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::ptr::write_unaligned" [tyPtr .not (.uint .u32) |>.kind]
          [ptrConst .mut (tyPtr .not (.uint .u32)).kind 103 1,
           ptrConst .not (.uint .u32) 100 4]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [tyPtr .not (.uint .u32) |>.kind]
          [ptrConst .not (tyPtr .not (.uint .u32)).kind 103 1]
          { local_ := 6, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      get? s2.frame.locals 6 = .some (.init (.ptr ⟨100, 4⟩ 8)) ∧
      evalTerminator s1
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [ptrConst .mut (.uint .u8) 103 1, intConst tyU8 4 1]
          { local_ := 1, projection := [] } (.some 3)) (.some tBody) = .unsupported) ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyPtr .not (.uint .u32) |>.kind]
        [ptrConst .not (tyPtr .not (.uint .u32)).kind 115 4]
        { local_ := 6, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyRefU32.kind]
        [ptrConst .not tyRefU32.kind 115 4]
        { local_ := 7, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyRefU32.kind]
        [ptrConst .not tyRefU32.kind 113 0]
        { local_ := 7, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    (let spliced := (encodePtrBytes 4 8 100 0).drop 4 ++ (encodePtrBytes 8 8 101 0).take 4
     decodePtrBytesNoForge false (.uint .u32) 8 spliced = .some (.scalar ⟨0x0000000800000000, 8⟩) ∧
     decodePtrBytesNoForge true (.uint .u32) 8 spliced = .none) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?s1, ?s2, ?h1, ?h2, ?h3, ?h4⟩
  case h1 => rfl
  case h2 => rfl
  case h3 => rfl
  case h4 => rfl

/-! ### 2.2 P0-2 (`static mut .global` Live Memory & Immutable `static` Write UB) -/

theorem p0_2_static_mut_live_and_immutable_static_ub :
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_store" [.uint .u32]
          [.copy { local_ := 14, projection := [] }, intConst tyU32 0x42 4]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::intrinsics::volatile_load" [.uint .u32]
          [.copy { local_ := 14, projection := [] }]
          { local_ := 0, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x42, 4⟩))) ∧
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::ptr::write_unaligned" [.uint .u32]
          [ptrConst .mut (.uint .u32) 102 1, intConst tyU32 0x11223344 4]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [ptrConst .not (.uint .u32) 102 1]
          { local_ := 0, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0x11223344, 4⟩))) ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 15, projection := [] }, intConst tyU32 7 4]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::write_unaligned" [.uint .u32]
        [.copy { local_ := 15, projection := [] }, intConst tyU32 7 4]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 101 0, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 101 0, intConst tyU8 0xAA 1, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.copy { local_ := 14, projection := [] }]
        { local_ := 15, projection := [.deref] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 14, projection := [] }, intConst tyU32 1 4]
        { local_ := 16, projection := [.deref] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [.copy { local_ := 14, projection := [] }]
        { local_ := 14, projection := [.deref] } (.some 1)) (.some tBody) = .unsupported :=
  ⟨⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2.3 P1-1 (Zero-Count, ZST Alignment, Null, `isize::MAX`, Uninhabited, Weak Align) -/

theorem p1_1_zero_count_null_and_isize_max :
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [ptrConst .mut (.uint .u32) 102 1, ptrConst .not (.uint .u32) 102 0, intConst tyUsize 0 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [ptrConst .mut (.uint .u32) 102 0, ptrConst .not (.uint .u32) 102 1, intConst tyUsize 0 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u32]
        [ptrConst .mut (.uint .u32) 102 1, ptrConst .not (.uint .u32) 102 0, intConst tyUsize 0 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [ptrConst .mut (.uint .u32) 102 1, intConst tyU8 0 1, intConst tyUsize 0 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u32]
        [intPtrConst .mut (.uint .u32) 0, intConst tyU8 0 1, intConst tyUsize 0 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [intPtrConst .not (.uint .u32) 0] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyUnit.kind]
        [intPtrConst .not tyUnit.kind 0] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::write_unaligned" [tyUnit.kind]
        [intPtrConst .mut tyUnit.kind 0, .constant { ty := tyUnit, val := .zeroSized }]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
          [intPtrConst .mut (.uint .u32) 0, intPtrConst .not (.uint .u32) 0, intConst tyUsize 0 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1) ∧
    evalTerminator tStateExposed
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [intPtrConst .mut (.uint .u32) 0, ptrConst .not (.uint .u32) 100 0, intConst tyUsize 1 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [ptrConst .mut (.uint .u32) 100 0, ptrConst .not (.uint .u32) 100 0, intConst tyUsize (2 ^ 62) 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState32
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [.copy { local_ := 1, projection := [] }, .copy { local_ := 1, projection := [] },
         .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 30, 4⟩) }]
        { local_ := 0, projection := [] } (.some 1)) (.some tBody32) = .fail .ub ∧
    evalTerminator tState32
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [.copy { local_ := 2, projection := [] },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 31, 4⟩) }]
        { local_ := 0, projection := [] } (.some 1)) (.some tBody32) = .fail .ub :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem p1_1_zst_align_uninhabited_and_weak_alloc :
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_load" [tyZst16.kind]
          [ptrConst .not tyZst16.kind 112 16] { local_ := 9, projection := [] } (.some 1)) (.some tBody) = .step s1) ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyZst16.kind]
        [ptrConst .not tyZst16.kind 112 4] { local_ := 9, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.never]
        [ptrConst .not .never 100 0] { local_ := 10, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [.never]
        [ptrConst .mut .never 100 0, .constant { ty := tyNever, val := .zeroSized }]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyEmpty.kind]
        [ptrConst .not tyEmpty.kind 100 0] { local_ := 11, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tyPairEmpty.kind]
        [ptrConst .not tyPairEmpty.kind 100 0] { local_ := 12, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [ptrConst .not (.uint .u32) 110 0] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [ptrConst .not (.uint .u32) 111 0] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [ptrConst .not (.uint .u32) 111 1] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .fail .ub :=
  ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2.4 P1-2 (Tree Borrows, Active Protectors, & Diverging Calls) -/

theorem p1_2_tree_borrows_and_diverging_calls :
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [.uint .u8]
        [ptrConst .not (.uint .u8) 1 0] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [ptrConst .mut (.uint .u8) 2 0, intConst tyU8 9 1] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [.uint .u8]
        [ptrConst .mut (.uint .u8) 1 0, intConst tyU8 9 1] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::write_unaligned" [.uint .u8]
        [ptrConst .mut (.uint .u8) 3 0, intConst tyU8 9 1] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 14, projection := [] }, intConst tyU32 1 4]
        { local_ := 1, projection := [] } .none) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [.uint .u32]
        [.copy { local_ := 15, projection := [] }, intConst tyU32 1 4]
        { local_ := 1, projection := [] } .none) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [intPtrConst .not (.uint .u32) 0x1000]
        { local_ := 0, projection := [] } .none) (.some tBody) = .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2.5 P1-3 (Overlap-Safe `volatile_copy_memory`, Disjoint `volatile_copy_nonoverlapping_memory`, & `volatile_set_memory`) -/

theorem p1_3_overlap_copy_and_set_stack_and_global :
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 102 2, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 4 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8]) ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 102 2, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 100 0, intConst tyU8 0xCC 1, intConst tyUsize 4 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 100).map (·.bytes) =
        .some [some 0xCC, some 0xCC, some 0xCC, some 0xCC]) ∧
    (∃ s1 s2,
      evalTerminator tStateNoProt
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [.copy { local_ := 17, projection := [] }, intConst tyU8 0xDD 1, intConst tyUsize 4 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [ptrConst .not (.uint .u32) 10 0]
          { local_ := 0, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      get? s2.frame.locals 0 = .some (.init (.scalar ⟨0xDDDDDDDD, 4⟩))) :=
  ⟨⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩⟩

/-! ### 2.6 P1-4 (Two-Regime Volatile MMIO, `MaybeUninit`, & `const_eval_select`) -/

theorem p1_4_mmio_maybeuninit_and_const_eval_select :
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [.uint .u32]
        [intPtrConst .not (.uint .u32) 0x1000] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::ptr::read_volatile" [.uint .u32]
        [intPtrConst .not (.uint .u32) 0x1000] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [intPtrConst .not (.uint .u32) 0x1000] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::ptr::write_unaligned" [.uint .u32]
        [intPtrConst .mut (.uint .u32) 0x1000, intConst tyU32 1 4] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::ptr::read_volatile" [tyMU32.kind]
          [ptrConst .not tyMU32.kind 108 0] { local_ := 8, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::write_volatile" [tyMU32.kind]
          [ptrConst .mut tyMU32.kind 100 0, .copy { local_ := 8, projection := [] }]
          { local_ := 1, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      (lookupGlobalAlloc s2.memory.globals 100).map (·.bytes) = .some [none, none, none, none]) ∧
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::ptr::read_volatile" [tyMU32.kind]
          [ptrConst .not tyMU32.kind 109 0] { local_ := 8, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::write_volatile" [tyMU32.kind]
          [ptrConst .mut tyMU32.kind 108 0, .copy { local_ := 8, projection := [] }]
          { local_ := 1, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      (lookupGlobalAlloc s2.memory.globals 108).map (·.bytes) = .some [some 0x42, none, none, none]) ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::const_eval_select"
          [.tuple [.rawPtr .not (.uint .u32)],
           .fnDef "t::const_fn" [],
           .fnDef "core::intrinsics::volatile_load" [.uint .u32],
           .uint .u32]
          [.copy { local_ := 18, projection := [] },
           .constant { ty := { kind := .fnDef "t::const_fn" [], layoutIdx := 0 }, val := .zeroSized },
           .constant { ty := { kind := .fnDef "core::intrinsics::volatile_load" [.uint .u32], layoutIdx := 0 }, val := .zeroSized }]
          { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      get? s1.frame.locals 0 = .some (.init (.scalar ⟨1, 4⟩))) ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::const_eval_select"
          [.tuple [.rawPtr .not (.uint .u32)],
           .fnDef "t::const_fn" [],
           .fnDef "core::ptr::read_unaligned" [.uint .u32],
           .uint .u32]
          [.copy { local_ := 19, projection := [] },
           .constant { ty := { kind := .fnDef "t::const_fn" [], layoutIdx := 0 }, val := .zeroSized },
           .constant { ty := { kind := .fnDef "core::ptr::read_unaligned" [.uint .u32], layoutIdx := 0 }, val := .zeroSized }]
          { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      get? s1.frame.locals 0 = .some (.init (.scalar ⟨0x05040302, 4⟩))) ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::const_eval_select"
          [.tuple [.rawPtr .mut (.uint .u8), .rawPtr .not (.uint .u8), .uint .usize],
           .fnDef "t::const_fn" [],
           .fnDef "core::intrinsics::volatile_copy_memory" [.uint .u8],
           .tuple []]
          [.copy { local_ := 20, projection := [] },
           .constant { ty := { kind := .fnDef "t::const_fn" [], layoutIdx := 0 }, val := .zeroSized },
           .constant { ty := { kind := .fnDef "core::intrinsics::volatile_copy_memory" [.uint .u8], layoutIdx := 0 }, val := .zeroSized }]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 1, some 2, some 3, some 4, some 7, some 8]) :=
  ⟨rfl, rfl, rfl, rfl, ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩,
   ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-! ### 2.7 `[adv ep2-B1]` Discriminating Controls

Each negative witness above is paired here with a positive control (or a second negative
witness) that isolates the guard it is meant to exercise, so a regression elsewhere (dangling
pointer, out-of-bounds, wrong layout) cannot satisfy the test for the wrong reason:

* the active-protector `.fail .ub` flips to `.step` once `activeProtectors := []` with the
  same borrow stack, while `Frozen` reads stay `.step`;
* exact-range Tree Borrows: an in-range read through tag `10` steps, a read/write one byte past
  `rangeLen` is `.fail .ub`;
* `isize::MAX`: the overflow `.fail .ub` fires even on provenance-free volatile MMIO addresses,
  where an in-range count fails closed `.unsupported` (so it is not an out-of-bounds artifact),
  on BOTH 64-bit and 32-bit;
* `PtrByteFrag` through `volatile_copy_memory` / `volatile_set_memory`: a byte copy carries
  provenance to an unaligned offset, a full overwrite strips it, and a partial overwrite of a
  relocation fails closed `.unsupported`;
* `volatile_copy_nonoverlapping_memory` disjointness is exact (adjacent ranges step, a one-byte
  overlap and `dst = src` with `count = 1` are `.fail .ub`, `count = 0` with `dst = src` steps);
* zero-byte copies/sets into an immutable `static` step (no false `.ub`), and out-of-bounds
  sets/copies are `.fail .ub`;
* `VariantsShape.multiple` positive controls: valid `Dense2`/`Sparse` loads decode to the
  exact variant index, and a direct `Sparse` gap store is `.fail .ub` in V06 (V08 lacks
  `variantDiscriminants`, so the same loads and the gap store fail closed `.unsupported`).
-/

def tStateNP2 : MachineState :=
  { tState with memory := { tState.memory with activeProtectors := [] } }

theorem b1_tree_borrows_protector_and_range_controls :
    -- Same write through tag 3 that is `.fail .ub` under protector 9 steps without it.
    (∃ s1,
      evalTerminator tStateNP2
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [ptrConst .mut (.uint .u8) 3 0, intConst tyU8 9 1] { local_ := 1, projection := [] } (.some 1))
        (.some tBody) = .step s1 ∧
      get? s1.frame.locals 13 = .some (.init (.aggregate 0 [.scalar ⟨9, 1⟩, .scalar ⟨2, 1⟩,
        .scalar ⟨3, 1⟩, .scalar ⟨4, 1⟩, .scalar ⟨5, 1⟩, .scalar ⟨6, 1⟩, .scalar ⟨7, 1⟩, .scalar ⟨8, 1⟩]))) ∧
    -- Frozen (protected) and Unique tags still permit reads.
    (∃ s1, evalTerminator tState
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [ptrConst .not (.uint .u8) 2 0] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1) ∧
    (∃ s1, evalTerminator tState
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [ptrConst .not (.uint .u8) 3 0] { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1) ∧
    -- Foreign write through tag 3 disables Frozen tag 2: a later read through tag 2 is `.fail .ub`.
    (∃ s1,
      evalTerminator tStateNP2
        (callTerm "core::ptr::write_unaligned" [.uint .u8]
          [ptrConst .mut (.uint .u8) 3 0, intConst tyU8 9 1] { local_ := 1, projection := [] } (.some 1))
        (.some tBody) = .step s1 ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [.uint .u8]
          [ptrConst .not (.uint .u8) 2 0] { local_ := 1, projection := [] } (.some 2)) (.some tBody) = .fail .ub) ∧
    -- Exact range: [4, 8) in range steps; [6, 10) and [5, 9) overrun rangeLen = 8.
    (∃ s1,
      evalTerminator tStateNoProt
        (callTerm "core::ptr::read_unaligned" [.uint .u32]
          [ptrConst .not (.uint .u32) 10 4] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      get? s1.frame.locals 0 = .some (.init (.scalar ⟨0x08070605, 4⟩))) ∧
    evalTerminator tStateNoProt
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [ptrConst .not (.uint .u32) 10 6] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tStateNoProt
      (callTerm "core::ptr::write_unaligned" [.uint .u32]
        [ptrConst .mut (.uint .u32) 10 5, intConst tyU32 1 4] { local_ := 1, projection := [] } (.some 1))
      (.some tBody) = .fail .ub :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl⟩

theorem b1_isize_max_not_an_oob_artifact :
    -- MMIO regime: in-range count fails closed, overflowing count is `.fail .ub` (64-bit).
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [intPtrConst .mut (.uint .u32) 0x1000, intPtrConst .not (.uint .u32) 0x2000, intConst tyUsize 1 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u32]
        [intPtrConst .mut (.uint .u32) 0x1000, intPtrConst .not (.uint .u32) 0x2000, intConst tyUsize (2 ^ 62) 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [intPtrConst .mut (.uint .u8) 0x1000, intConst tyU8 0 1, intConst tyUsize 1 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [intPtrConst .mut (.uint .u8) 0x1000, intConst tyU8 0 1, intConst tyUsize (2 ^ 63) 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Boundary: count * size = isize::MAX is NOT the overflow guard (MMIO -> `.unsupported`).
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [intPtrConst .mut (.uint .u8) 0x1000, intConst tyU8 0 1, intConst tyUsize (2 ^ 63 - 1) 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    -- 32-bit: same split at 2^31 - 1.
    evalTerminator tState32
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 5 }, val := .scalar (.int ⟨0x1000, 4⟩) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 31 - 1, 4⟩) }]
        { local_ := 0, projection := [] } (.some 1)) (.some tBody32) = .unsupported ∧
    evalTerminator tState32
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [.constant { ty := { kind := .rawPtr .mut (.uint .u8), layoutIdx := 5 }, val := .scalar (.int ⟨0x1000, 4⟩) },
         .constant { ty := { kind := .uint .u8, layoutIdx := 1 }, val := .scalar (.int ⟨0, 1⟩) },
         .constant { ty := { kind := .uint .usize, layoutIdx := 4 }, val := .scalar (.int ⟨2 ^ 31, 4⟩) }]
        { local_ := 0, projection := [] } (.some 1)) (.some tBody32) = .fail .ub :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b1_ptr_byte_frag_through_copy_and_set :
    -- Byte copy of a pointer to an unaligned offset carries its relocation.
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 103 1, ptrConst .not (.uint .u8) 114 0, intConst tyUsize 8 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 103).map (·.relocations) = .some [(1, ⟨100, 0⟩)] ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [tyPtr .not (.uint .u32) |>.kind]
          [ptrConst .not (tyPtr .not (.uint .u32)).kind 103 1]
          { local_ := 6, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      get? s2.frame.locals 6 = .some (.init (.ptr ⟨100, 0⟩ 8))) ∧
    -- Full overwrite strips provenance: the reloaded pointer is the integer 0.
    (∃ s1 s2,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 114 0, intConst tyU8 0 1, intConst tyUsize 8 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 114).map (·.relocations) = .some [] ∧
      evalTerminator s1
        (callTerm "core::ptr::read_unaligned" [tyPtr .not (.uint .u32) |>.kind]
          [ptrConst .not (tyPtr .not (.uint .u32)).kind 114 0]
          { local_ := 6, projection := [] } (.some 2)) (.some tBody) = .step s2 ∧
      get? s2.frame.locals 6 = .some (.init (.scalar ⟨0, 8⟩))) ∧
    -- Partial overwrite of a relocation (set or copy) fails closed.
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 114 3, intConst tyU8 7 1, intConst tyUsize 1 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 114 2, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 2 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    -- Pointer bytes read back as an integer fail closed (no forged address).
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [.uint .u32]
        [ptrConst .not (.uint .u32) 114 0] { local_ := 0, projection := [] } (.some 1)) (.some tBody) = .unsupported :=
  ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem b1_disjointness_bounds_and_zero_byte_immutable :
    -- Adjacent ranges are disjoint (both directions); one-byte overlap and dst = src are `.ub`.
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 102 4, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 4 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 1, some 2, some 3, some 4, some 1, some 2, some 3, some 4]) ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 102 0, ptrConst .not (.uint .u8) 102 4, intConst tyUsize 4 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 5, some 6, some 7, some 8, some 5, some 6, some 7, some 8]) ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 102 3, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 102 0, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 1 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_nonoverlapping_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 102 0, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 0 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1) ∧
    -- Backward overlapping volatile_copy_memory is also an exact memmove.
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 102 0, ptrConst .not (.uint .u8) 102 2, intConst tyUsize 4 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1 ∧
      (lookupGlobalAlloc s1.memory.globals 102).map (·.bytes) =
        .some [some 3, some 4, some 5, some 6, some 5, some 6, some 7, some 8]) ∧
    -- Out of bounds by one byte: set, copy dst, copy src.
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 102 6, intConst tyU8 1 1, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 102 6, ptrConst .not (.uint .u8) 100 0, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
        [ptrConst .mut (.uint .u8) 102 0, ptrConst .not (.uint .u8) 100 2, intConst tyUsize 4 8]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub ∧
    -- Zero-byte set/copy into an immutable static is not a write: `.step`, not false `.ub`.
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_set_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 101 0, intConst tyU8 0xAA 1, intConst tyUsize 0 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1) ∧
    (∃ s1,
      evalTerminator tState
        (callTerm "core::intrinsics::volatile_copy_memory" [.uint .u8]
          [ptrConst .mut (.uint .u8) 101 0, ptrConst .not (.uint .u8) 102 0, intConst tyUsize 0 8]
          { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .step s1) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem b1_multiple_variant_v08_fail_closed_controls :
    -- V08 has no `variantDiscriminants`: valid fieldless loads and the Sparse gap store fail
    -- closed `.unsupported` (never `.step` with a guessed variant, never a false `.ub`).
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_load" [tyDense2.kind] [ptrConst .not tyDense2.kind 106 0]
        { local_ := 3, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tySparse.kind] [ptrConst .not tySparse.kind 105 0]
        { local_ := 2, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::ptr::read_unaligned" [tySparse.kind] [ptrConst .not tySparse.kind 107 0]
        { local_ := 2, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [tySparse.kind]
        [ptrConst .mut tySparse.kind 107 0, intConst tySparse 1 1]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .unsupported ∧
    -- Out-of-range Sparse `3u8` store is still `.fail .ub`.
    evalTerminator tState
      (callTerm "core::intrinsics::volatile_store" [tySparse.kind]
        [ptrConst .mut tySparse.kind 107 0, intConst tySparse 3 1]
        { local_ := 1, projection := [] } (.some 1)) (.some tBody) = .fail .ub :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end V08

/-! ## §3. `Anneal.Mir.VolatileBridge` Integration Smoke Check & Axiom Audit -/

section Audit

/-- Verifies `Anneal.Mir.VolatileBridge` parity theorems are directly usable alongside the
concrete `V06` and `V08` regression witnesses. -/
theorem bridge_parity_smoke :
    Anneal.Mir.VolatileBridge.Parity.tag08 "core::intrinsics::volatile_load" = .some .volatileLoad ∧
    Anneal.Mir.VolatileBridge.Parity.tag08 "core::ptr::read_unaligned" = .some .ptrReadUnaligned ∧
    Anneal.Mir.VolatileBridge.Parity.tag08 "core::intrinsics::volatile_copy_memory" =
      Anneal.Mir.VolatileBridge.Parity.tag06 "core::intrinsics::volatile_copy_memory" ∧
    Anneal.Mir.VolatileBridge.Parity.alignVerdict08
        (Trusted.Rustc.V2026_08_01.MirSemantics.checkKnownAllocAlign 2 1 4) =
      Anneal.Mir.VolatileBridge.Parity.alignVerdict06
        (Trusted.Rustc.V2026_06_01.MirSemantics.checkKnownAllocAlign 2 1 4) ∧
    Anneal.Mir.VolatileBridge.Parity.optStepTag08
        (Trusted.Rustc.V2026_08_01.MirSemantics.rawPtrNullAccessStep? false true true) =
      Anneal.Mir.VolatileBridge.Parity.optStepTag06
        (Trusted.Rustc.V2026_06_01.MirSemantics.rawPtrNullAccessStep? false true true) :=
  Anneal.Mir.VolatileBridge.Parity.parity_non_vacuity_instance

open Lean Elab Command

elab "#assert_unaligned_volatile_ptr_tests_audit" : command => do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if let .thmInfo _ := ci then
      let u := (Lean.privateToUserName? c).getD c
      if !u.isInternal then
        theorems := theorems + 1
    let axs ← liftCoreM <| Lean.collectAxioms c
    for a in axs do
      if a == ``sorryAx then throwError "{c} depends on sorryAx"
      if a == ``Lean.ofReduceBool then throwError "{c} depends on Lean.ofReduceBool"
      unless a == ``propext || a == ``Quot.sound || a == ``Classical.choice do
        throwError "{c} depends on non-standard axiom {a}"
    checked := checked + 1
  if theorems < 18 then
    throwError "Expected at least 18 regression test theorems, found {theorems}"
  logInfo m!"[UNALIGNED-VOLATILE-PTR-TESTS-AUDIT] declarations={checked} theorems={theorems} ok=true"

#assert_unaligned_volatile_ptr_tests_audit

end Audit

end Anneal.UnalignedVolatilePtrTests
