import Trusted
import Anneal.Scalars

namespace Anneal.BitValidity

open Trusted.Sequence
open Trusted.Rustc.V2026_06_01.Layout
open Trusted.Rustc.V2026_06_01.MirAst
open Trusted.Rustc.V2026_06_01.MirSemantics

/-!
Byte-level bit-validity predicates, `zerocopy` trait models (`TryFromBytes`,
`FromZeros`, `FromBytes`, `IntoBytes`, `Unaligned`), and decidable layout
certificate checkers over `MirSemantics.AbstractByte` and `LayoutTable` (`#88`,
`#100`, `#102`, `#103`).

This module connects the operational byte codec in
`Trusted.Rustc.V2026_06_01.MirSemantics.Bytes` (`encodeValueToBytes` and
`decodeValueFromBytes`) to the type-level invariants relied on by safe byte
transmutation:
- `ValidityMode` and `ByteSeqValid` classify when an `AbstractByte` sequence
  satisfies uninitialized, initialized, or bit-valid layout constraints.
- `IsTryFromBytes`, `IsFromZeros`, `IsFromBytes`, `IsIntoBytes`, and
  `IsUnaligned` formalize the semantic obligations of `zerocopy`'s core marker
  traits, unified under `ZerocopyTrait` / `ValidForTrait`.
- `transmute_sound_of_into_from_bytes` proves that encoding any valid value of
  an `IsIntoBytes` source type and decoding at a same-sized `IsFromBytes`
  destination type always succeeds without undefined behavior.
- `checkUnaligned`, `checkFromZeros`, `checkFromBytes`, and `checkIntoBytes`
  provide decidable (`rfl`-checkable) layout certificate checkers for scalars,
  unit, homogeneous integer arrays, and contiguous multi-field structs.
  `checkIntoBytes` additionally accepts `bool`, `char`, `[bool; n]`,
  `[char; n]`, and contiguous structs with such fields, while `checkFromBytes`
  keeps rejecting them (`checkFromBytes_implies_checkIntoBytes`,
  `checkIntoBytes_strictly_extends_checkFromBytes`).
- Section 6 relates `rustc`'s scalar layout descriptors
  (`ScalarLayout.initialized pk validRange`, `wrappingRangeContains`, and
  `decodeScalarLayoutBytes`) to `IsFromBytes`, `IsFromZeros`, and exact
  `IsTryFromBytes` decodability for `.primitive` ADTs such as fieldless enum
  tags and `NonZero*` niches, as well as explicit-discriminant multi-variant
  `#[repr(Int)]` enums via `TypeLayout.variantDiscriminants`. It also proves
  explicit witnesses for the cases where `Trusted`'s layout-free codec departs
  from Rust's validity invariants: generic `NonZero<T>` decoded at its type
  argument, niches recorded only on a wrapper's backend representation, and
  layout certificates that ignore backend scalar niches.
- Section 7 restates the trait models for the Stage-1 decoder that `Trusted`
  executes (`decodeTypedValueFromBytes`, `decodeScalarLayoutBytesNoForge`): it
  characterizes provenance-free scalar decoding (including `char` surrogate
  rejection), proves niche enforcement on scalar-wrapper ADTs for every list of
  type arguments, bridges multi-variant enums, and proves Stage-1 soundness of
  `checkBaseFromBytesKind` and `checkFromBytesNicheAware` under the layout-side
  companion `checkStage1Decodable`.
-/

/-! ## 1. Byte-Sequence Validity Modes and Initialized-Byte Helpers -/

/-- Byte-sequence validity modes for raw memory reads, casts, and conversions. -/
inductive ValidityMode : Type where
  /-- Arbitrary byte sequence of the type's byte size (`.uninit` permitted). -/
  | Uninit
  /-- Byte sequence that is bit-valid whenever all of its bytes are `.init`. -/
  | AsInitialized
  /-- Byte sequence of the type's byte size with no `.uninit` bytes. -/
  | Initialized
  /-- Byte sequence that decodes via `decodeValueFromBytes` to a valid `Value`. -/
  | BitValid
  /-- Byte sequence that decodes to a valid `Value` satisfying all invariants. -/
  | Valid
  deriving DecidableEq, Repr

namespace ValidityMode

abbrev uninit : ValidityMode := .Uninit
abbrev asInitialized : ValidityMode := .AsInitialized
abbrev initialized : ValidityMode := .Initialized
abbrev bitValid : ValidityMode := .BitValid
abbrev valid : ValidityMode := .Valid

end ValidityMode

/-- Whether every byte in `bs` is initialized (`AbstractByte.init`). -/
@[reducible]
def allBytesInitialized : List AbstractByte → Bool
  | [] => true
  | .uninit :: _ => false
  | .init _ _ :: rest => allBytesInitialized rest

@[simp]
theorem allBytesInitialized_nil : allBytesInitialized [] = true := rfl

@[simp]
theorem allBytesInitialized_uninit (rest : List AbstractByte) :
    allBytesInitialized (.uninit :: rest) = false := rfl

@[simp]
theorem allBytesInitialized_init
    (b : UInt8) (prov : Option PtrByteFrag) (rest : List AbstractByte) :
    allBytesInitialized (.init b prov :: rest) = allBytesInitialized rest := rfl

/-- Construct `n` zero-initialized bytes (`0x00` with no provenance). -/
@[reducible]
def zeroInitBytes : Nat → List AbstractByte
  | 0 => []
  | k + 1 => .init (UInt8.ofNat 0) none :: zeroInitBytes k

@[simp]
theorem length_zeroInitBytes : ∀ n : Nat, length (zeroInitBytes n) = n
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (length_zeroInitBytes k)

@[simp]
theorem allBytesInitialized_zeroInitBytes :
    ∀ n : Nat, allBytesInitialized (zeroInitBytes n) = true
  | 0 => rfl
  | k + 1 => allBytesInitialized_zeroInitBytes k

@[simp]
theorem takeAbstractBytes_eq_take :
    ∀ (n : Nat) (bs : List AbstractByte), takeAbstractBytes n bs = bs.take n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, b :: bs => congrArg (b :: ·) (takeAbstractBytes_eq_take k bs)

@[simp]
theorem dropAbstractBytes_eq_drop :
    ∀ (n : Nat) (bs : List AbstractByte), dropAbstractBytes n bs = bs.drop n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: bs => dropAbstractBytes_eq_drop k bs

@[simp]
theorem appendAbstractBytes_eq_append :
    ∀ xs ys : List AbstractByte, appendAbstractBytes xs ys = xs ++ ys
  | [], _ => rfl
  | x :: xs, ys => congrArg (x :: ·) (appendAbstractBytes_eq_append xs ys)

@[simp]
theorem replicateUninitBytes_eq_replicate :
    ∀ n : Nat, replicateUninitBytes n = List.replicate n .uninit
  | 0 => rfl
  | k + 1 => congrArg (.uninit :: ·) (replicateUninitBytes_eq_replicate k)

theorem allBytesInitialized_append
    {xs ys : List AbstractByte}
    (hxs : allBytesInitialized xs = true)
    (hys : allBytesInitialized ys = true) :
    allBytesInitialized (xs ++ ys) = true := by
  induction xs with
  | nil => exact hys
  | cons x rest ih =>
    cases x with
    | uninit => nomatch hxs
    | init _ _ => exact ih hxs

theorem allBytesInitialized_take
    (n : Nat) {bs : List AbstractByte}
    (h : allBytesInitialized bs = true) :
    allBytesInitialized (bs.take n) = true := by
  induction n generalizing bs with
  | zero => rfl
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons x rest =>
      cases x with
      | uninit => nomatch h
      | init _ _ => exact ih h

theorem allBytesInitialized_drop
    (n : Nat) {bs : List AbstractByte}
    (h : allBytesInitialized bs = true) :
    allBytesInitialized (bs.drop n) = true := by
  induction n generalizing bs with
  | zero => exact h
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons x rest =>
      cases x with
      | uninit => nomatch h
      | init _ _ => exact ih h

/--
Required ABI alignment in bytes of `ty` in `layouts`, falling back to primitive
architectural alignments when `layouts` does not index `ty.layoutIdx`.
-/
@[reducible]
def tyAlignmentBytes (layouts : LayoutTable) (ty : Ty) : Option Nat :=
  match LayoutTable.lookup layouts ty.layoutIdx with
  | some l => some l.align.bytes
  | none =>
    match ty.kind with
    | .tuple [] | .bool | .uint .u8 | .int .i8
    | .array (.uint .u8) _ | .array (.int .i8) _ | .array .bool _ => some 1
    | .uint .u16 | .int .i16 => some 2
    | .uint .u32 | .int .i32 | .char => some 4
    | .uint .u64 | .int .i64 | .uint .usize | .int .isize => some 8
    | .uint .u128 | .int .i128 => some 16
    | _ => none

/-- Whether byte sequence `bs` satisfies `mode` for `ty` under `layouts`. -/
def ByteSeqValid
    (layouts : LayoutTable) (ty : Ty) (mode : ValidityMode)
    (bs : List AbstractByte) : Prop :=
  match mode with
  | .Uninit =>
    ∃ sz, rigidTyByteSize layouts ty = some sz ∧ length bs = sz
  | .AsInitialized =>
    ∃ sz,
      rigidTyByteSize layouts ty = some sz ∧
      length bs = sz ∧
      (allBytesInitialized bs = true →
        ∃ v, decodeValueFromBytes defaultCodecFuel layouts ty bs = some v)
  | .Initialized =>
    ∃ sz,
      rigidTyByteSize layouts ty = some sz ∧
      length bs = sz ∧
      allBytesInitialized bs = true
  | .BitValid | .Valid =>
    ∃ sz v,
      rigidTyByteSize layouts ty = some sz ∧
      length bs = sz ∧
      decodeValueFromBytes defaultCodecFuel layouts ty bs = some v

theorem byteSeqValid_bitValid_implies_uninit
    (layouts : LayoutTable) (ty : Ty) (bs : List AbstractByte)
    (h : ByteSeqValid layouts ty .BitValid bs) :
    ByteSeqValid layouts ty .Uninit bs := by
  rcases h with ⟨sz, _, hsz, hlen, _⟩
  exact ⟨sz, hsz, hlen⟩

theorem byteSeqValid_bitValid_implies_asInitialized
    (layouts : LayoutTable) (ty : Ty) (bs : List AbstractByte)
    (h : ByteSeqValid layouts ty .BitValid bs) :
    ByteSeqValid layouts ty .AsInitialized bs := by
  rcases h with ⟨sz, v, hsz, hlen, hdec⟩
  exact ⟨sz, hsz, hlen, fun _ => ⟨v, hdec⟩⟩

/-! ## 2. Semantic Models of `zerocopy` Marker Traits and Transmutation -/

/-- Semantic model of `zerocopy::TryFromBytes`. -/
def IsTryFromBytes
    (layouts : LayoutTable) (ty : Ty)
    (validPred : Value → Prop := fun _ => True) : Prop :=
  ∃ sz,
    rigidTyByteSize layouts ty = some sz ∧
    ∀ bs v,
      decodeValueFromBytes defaultCodecFuel layouts ty bs = some v →
      validPred v

/-- Semantic model of `zerocopy::FromZeros`. -/
def IsFromZeros (layouts : LayoutTable) (ty : Ty) : Prop :=
  ∃ sz v,
    rigidTyByteSize layouts ty = some sz ∧
    decodeValueFromBytes defaultCodecFuel layouts ty (zeroInitBytes sz) = some v

/-- Semantic model of `zerocopy::FromBytes`. -/
def IsFromBytes (layouts : LayoutTable) (ty : Ty) : Prop :=
  ∃ sz,
    rigidTyByteSize layouts ty = some sz ∧
    ∀ bs,
      length bs = sz →
      allBytesInitialized bs = true →
      ∃ v, decodeValueFromBytes defaultCodecFuel layouts ty bs = some v

/-- Semantic model of `zerocopy::IntoBytes`. -/
def IsIntoBytes (layouts : LayoutTable) (ty : Ty) : Prop :=
  ∃ sz,
    rigidTyByteSize layouts ty = some sz ∧
    ∀ v bs,
      encodeValueToBytes defaultCodecFuel layouts ty v = some bs →
      length bs = sz ∧ allBytesInitialized bs = true

/-- Semantic model of `zerocopy::Unaligned` (1-byte ABI alignment). -/
def IsUnaligned (layouts : LayoutTable) (ty : Ty) : Prop :=
  tyAlignmentBytes layouts ty = some 1

/-- Enumeration of core `zerocopy` marker traits. -/
inductive ZerocopyTrait : Type where
  | tryFromBytes
  | fromZeros
  | fromBytes
  | intoBytes
  | unaligned
  deriving DecidableEq, Repr

/-- Unified trait-validity predicate dispatching on `ZerocopyTrait`. -/
@[reducible]
def ValidForTrait (tr : ZerocopyTrait) (layouts : LayoutTable) (ty : Ty) : Prop :=
  match tr with
  | .tryFromBytes => IsTryFromBytes layouts ty
  | .fromZeros => IsFromZeros layouts ty
  | .fromBytes => IsFromBytes layouts ty
  | .intoBytes => IsIntoBytes layouts ty
  | .unaligned => IsUnaligned layouts ty

theorem isFromBytes_implies_isFromZeros
    (layouts : LayoutTable) (ty : Ty) (h : IsFromBytes layouts ty) :
    IsFromZeros layouts ty := by
  rcases h with ⟨sz, hsz, hdec⟩
  rcases hdec (zeroInitBytes sz) (length_zeroInitBytes sz)
    (allBytesInitialized_zeroInitBytes sz) with ⟨v, hv⟩
  exact ⟨sz, v, hsz, hv⟩

theorem isFromBytes_implies_isTryFromBytes
    (layouts : LayoutTable) (ty : Ty) (h : IsFromBytes layouts ty) :
    IsTryFromBytes layouts ty := by
  rcases h with ⟨sz, hsz, _⟩
  exact ⟨sz, hsz, fun _ _ _ => trivial⟩

/--
Soundness of safe byte transmutation (`zerocopy::transmute!`): encoding any
valid value of an `IsIntoBytes` source type produces a byte sequence that
decodes without UB at any same-sized `IsFromBytes` destination type.
-/
theorem transmute_sound_of_into_from_bytes
    (layouts : LayoutTable) (srcTy dstTy : Ty)
    (hInto : IsIntoBytes layouts srcTy)
    (hFrom : IsFromBytes layouts dstTy)
    (hSizeEq : rigidTyByteSize layouts srcTy = rigidTyByteSize layouts dstTy)
    (v : Value) (bs : List AbstractByte)
    (hEnc : encodeValueToBytes defaultCodecFuel layouts srcTy v = some bs) :
    ∃ v', decodeValueFromBytes defaultCodecFuel layouts dstTy bs = some v' := by
  rcases hInto with ⟨szSrc, hSzSrc, hEncProps⟩
  rcases hFrom with ⟨szDst, hSzDst, hDecProps⟩
  have hEq : szSrc = szDst := by
    rw [hSzSrc, hSzDst] at hSizeEq
    exact Option.some.inj hSizeEq
  have ⟨hLen, hInit⟩ := hEncProps v bs hEnc
  exact hDecProps bs (hEq ▸ hLen) hInit

/-! ## 3. Little-Endian Scalar Codec and Primitive Trait Theorems -/

private theorem length_encodePlainLittleEndianBytes :
    ∀ n bits : Nat, length (encodePlainLittleEndianBytes bits n) = n
  | 0, _ => rfl
  | k + 1, bits =>
    congrArg Nat.succ (length_encodePlainLittleEndianBytes k (bits / 256))

private theorem length_encodePtrBytesAux (a t orig ptrBytes : Nat) :
    ∀ n bits idx : Nat, length (encodePtrBytesAux a t orig ptrBytes bits idx n) = n
  | 0, _, _ => rfl
  | k + 1, bits, idx =>
    congrArg Nat.succ (length_encodePtrBytesAux a t orig ptrBytes k (bits / 256) (idx + 1))

@[simp]
theorem length_encodeLittleEndianBytes (prov : Option (Nat × Nat))
    (n bits : Nat) : length (encodeLittleEndianBytes bits n prov) = n := by
  cases prov with
  | none => exact length_encodePlainLittleEndianBytes n bits
  | some p =>
    rcases p with ⟨a, t⟩
    exact length_encodePtrBytesAux a t (normPtrByteOffset n bits) n n bits 0

private theorem allBytesInitialized_encodePlainLittleEndianBytes :
    ∀ n bits : Nat, allBytesInitialized (encodePlainLittleEndianBytes bits n) = true
  | 0, _ => rfl
  | k + 1, bits => allBytesInitialized_encodePlainLittleEndianBytes k (bits / 256)

private theorem allBytesInitialized_encodePtrBytesAux (a t orig ptrBytes : Nat) :
    ∀ n bits idx : Nat, allBytesInitialized (encodePtrBytesAux a t orig ptrBytes bits idx n) = true
  | 0, _, _ => rfl
  | k + 1, bits, idx =>
    allBytesInitialized_encodePtrBytesAux a t orig ptrBytes k (bits / 256) (idx + 1)

@[simp]
theorem allBytesInitialized_encodeLittleEndianBytes (prov : Option (Nat × Nat))
    (n bits : Nat) :
    allBytesInitialized (encodeLittleEndianBytes bits n prov) = true := by
  cases prov with
  | none => exact allBytesInitialized_encodePlainLittleEndianBytes n bits
  | some p =>
    rcases p with ⟨a, t⟩
    exact allBytesInitialized_encodePtrBytesAux a t (normPtrByteOffset n bits) n n bits 0

theorem encodeScalarBytes_length_and_init
    (sv : ScalarVal) (prov : Option (Nat × Nat)) (bs : List AbstractByte)
    (h : encodeScalarBytes sv prov = some bs) :
    length bs = sv.sizeBytes ∧ allBytesInitialized bs = true := by
  unfold encodeScalarBytes at h
  cases hZero : Nat.beq sv.sizeBytes 0 <;> rw [hZero] at h
  · injection h with hBs
    subst hBs
    exact ⟨length_encodeLittleEndianBytes prov sv.sizeBytes sv.bits,
           allBytesInitialized_encodeLittleEndianBytes prov sv.sizeBytes sv.bits⟩
  · nomatch h

theorem decodeLittleEndianBits_of_allBytesInitialized :
    ∀ bs : List AbstractByte,
      allBytesInitialized bs = true →
      ∃ bits, decodeLittleEndianBits bs = some bits
  | [], _ => ⟨0, rfl⟩
  | .uninit :: _, h => nomatch h
  | .init b _ :: rest, h => by
    rcases decodeLittleEndianBits_of_allBytesInitialized rest h with ⟨highBits, hRest⟩
    refine ⟨Nat.add b.toBitVec.toNat (Nat.mul 256 highBits), ?_⟩
    simp only [decodeLittleEndianBits, hRest]

theorem decodeLittleEndianBytes_of_allBytesInitialized
    (bs : List AbstractByte) (h : allBytesInitialized bs = true) :
    ∃ bits prov, decodeLittleEndianBytes bs = some (bits, prov) := by
  rcases decodeLittleEndianBits_of_allBytesInitialized bs h with ⟨bits, hBits⟩
  refine ⟨bits, match abstractBytesCoherentPtrProv? bs with
    | .some frag => .some (frag.allocId, frag.tag)
    | .none => .none, ?_⟩
  unfold decodeLittleEndianBytes
  rw [hBits]
  rfl

theorem decodeScalarBytes_of_allBytesInitialized
    (bs : List AbstractByte) (signed : Bool)
    (hNonEmpty : Nat.beq (length bs) 0 = false)
    (hInit : allBytesInitialized bs = true) :
    ∃ sv prov, decodeScalarBytes bs signed = some (sv, prov) := by
  rcases decodeLittleEndianBytes_of_allBytesInitialized bs hInit with
    ⟨bits, prov, hDec⟩
  refine ⟨⟨bits, length bs⟩, prov, ?_⟩
  unfold decodeScalarBytes
  simp [hNonEmpty, hDec]

private theorem uintWidth_targetBytes (w : UintTy) :
    ∃ sz, intCastTargetBytes (.uint w) = some sz ∧ Nat.beq sz 0 = false := by
  cases w <;> exact ⟨_, rfl, rfl⟩

private theorem intWidth_targetBytes (w : IntTy) :
    ∃ sz, intCastTargetBytes (.int w) = some sz ∧ Nat.beq sz 0 = false := by
  cases w <;> exact ⟨_, rfl, rfl⟩

private theorem uint_decode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (w : UintTy) (idx : LayoutIdx)
    (sz : Nat) (hSz : intCastTargetBytes (.uint w) = some sz)
    (hNz : Nat.beq sz 0 = false) (bs : List AbstractByte)
    (hLen : length bs = sz) (hInit : allBytesInitialized bs = true) :
    ∃ v,
      decodeValueFromBytes (fuel + 1) layouts { kind := .uint w, layoutIdx := idx }
        bs = some v := by
  rcases decodeScalarBytes_of_allBytesInitialized bs false (hLen ▸ hNz) hInit
    with ⟨sv, prov, hDec⟩
  refine ⟨.scalar sv, ?_⟩
  have hBeq : Nat.beq (length bs) sz = true := by simp [hLen]
  unfold decodeValueFromBytes
  simp [hSz, hBeq, hDec]

private theorem int_decode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (w : IntTy) (idx : LayoutIdx)
    (sz : Nat) (hSz : intCastTargetBytes (.int w) = some sz)
    (hNz : Nat.beq sz 0 = false) (bs : List AbstractByte)
    (hLen : length bs = sz) (hInit : allBytesInitialized bs = true) :
    ∃ v,
      decodeValueFromBytes (fuel + 1) layouts { kind := .int w, layoutIdx := idx }
        bs = some v := by
  rcases decodeScalarBytes_of_allBytesInitialized bs true (hLen ▸ hNz) hInit
    with ⟨sv, prov, hDec⟩
  refine ⟨.scalar sv, ?_⟩
  have hBeq : Nat.beq (length bs) sz = true := by simp [hLen]
  unfold decodeValueFromBytes
  simp [hSz, hBeq, hDec]

private theorem uint_encode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (w : UintTy) (idx : LayoutIdx)
    (sz : Nat) (hSz : intCastTargetBytes (.uint w) = some sz)
    (v : Value) (bs : List AbstractByte)
    (hEnc :
      encodeValueToBytes (fuel + 1) layouts { kind := .uint w, layoutIdx := idx }
        v = some bs) :
    length bs = sz ∧ allBytesInitialized bs = true := by
  unfold encodeValueToBytes at hEnc
  cases v with
  | scalar sv =>
    simp only [hSz] at hEnc
    cases hEq : Nat.beq sv.sizeBytes sz <;> rw [hEq] at hEnc
    · nomatch hEnc
    · have hSvSz : sv.sizeBytes = sz := Nat.eq_of_beq_eq_true hEq
      have ⟨hLen, hInit⟩ := encodeScalarBytes_length_and_init sv none bs hEnc
      exact ⟨hSvSz ▸ hLen, hInit⟩
  | _ => simp only [hSz] at hEnc; nomatch hEnc

private theorem int_encode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (w : IntTy) (idx : LayoutIdx)
    (sz : Nat) (hSz : intCastTargetBytes (.int w) = some sz)
    (v : Value) (bs : List AbstractByte)
    (hEnc :
      encodeValueToBytes (fuel + 1) layouts { kind := .int w, layoutIdx := idx }
        v = some bs) :
    length bs = sz ∧ allBytesInitialized bs = true := by
  unfold encodeValueToBytes at hEnc
  cases v <;> simp [hSz] at hEnc
  case scalar sv =>
    cases hEq : Nat.beq sv.sizeBytes sz <;> rw [hEq] at hEnc
    · nomatch hEnc
    · have hSvSz : sv.sizeBytes = sz := Nat.eq_of_beq_eq_true hEq
      have ⟨hLen, hInit⟩ := encodeScalarBytes_length_and_init sv none bs hEnc
      exact ⟨hSvSz ▸ hLen, hInit⟩

/-- Every unsigned integer type `uN` satisfies `IsFromBytes`. -/
theorem uint_isFromBytes
    (layouts : LayoutTable) (w : UintTy) (idx : LayoutIdx) :
    IsFromBytes layouts { kind := .uint w, layoutIdx := idx } := by
  rcases uintWidth_targetBytes w with ⟨sz, hSz, hNz⟩
  refine ⟨sz, by simp [rigidTyByteSize, rigidTyKindByteSize, hSz], ?_⟩
  intro bs hLen hInit
  exact uint_decode_anyFuel 15 layouts w idx sz hSz hNz bs hLen hInit

/-- Every unsigned integer type `uN` satisfies `IsIntoBytes`. -/
theorem uint_isIntoBytes
    (layouts : LayoutTable) (w : UintTy) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .uint w, layoutIdx := idx } := by
  rcases uintWidth_targetBytes w with ⟨sz, hSz, _⟩
  refine ⟨sz, by simp [rigidTyByteSize, rigidTyKindByteSize, hSz], ?_⟩
  intro v bs hEnc
  exact uint_encode_anyFuel 15 layouts w idx sz hSz v bs hEnc

/-- Every signed integer type `iN` satisfies `IsFromBytes`. -/
theorem int_isFromBytes
    (layouts : LayoutTable) (w : IntTy) (idx : LayoutIdx) :
    IsFromBytes layouts { kind := .int w, layoutIdx := idx } := by
  rcases intWidth_targetBytes w with ⟨sz, hSz, hNz⟩
  refine ⟨sz, by simp [rigidTyByteSize, rigidTyKindByteSize, hSz], ?_⟩
  intro bs hLen hInit
  exact int_decode_anyFuel 15 layouts w idx sz hSz hNz bs hLen hInit

/-- Every signed integer type `iN` satisfies `IsIntoBytes`. -/
theorem int_isIntoBytes
    (layouts : LayoutTable) (w : IntTy) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .int w, layoutIdx := idx } := by
  rcases intWidth_targetBytes w with ⟨sz, hSz, _⟩
  refine ⟨sz, by simp [rigidTyByteSize, rigidTyKindByteSize, hSz], ?_⟩
  intro v bs hEnc
  exact int_encode_anyFuel 15 layouts w idx sz hSz v bs hEnc

theorem u8_isFromBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsFromBytes layouts { kind := .uint .u8, layoutIdx := idx } :=
  uint_isFromBytes layouts .u8 idx

theorem u8_isIntoBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .uint .u8, layoutIdx := idx } :=
  uint_isIntoBytes layouts .u8 idx

theorem u16_isFromBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsFromBytes layouts { kind := .uint .u16, layoutIdx := idx } :=
  uint_isFromBytes layouts .u16 idx

theorem u16_isIntoBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .uint .u16, layoutIdx := idx } :=
  uint_isIntoBytes layouts .u16 idx

theorem u32_isFromBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsFromBytes layouts { kind := .uint .u32, layoutIdx := idx } :=
  uint_isFromBytes layouts .u32 idx

theorem u32_isIntoBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .uint .u32, layoutIdx := idx } :=
  uint_isIntoBytes layouts .u32 idx

theorem u64_isFromBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsFromBytes layouts { kind := .uint .u64, layoutIdx := idx } :=
  uint_isFromBytes layouts .u64 idx

theorem u64_isIntoBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .uint .u64, layoutIdx := idx } :=
  uint_isIntoBytes layouts .u64 idx

/-- `()` (`.tuple []`) satisfies `IsFromBytes`. -/
theorem unit_isFromBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsFromBytes layouts { kind := .tuple [], layoutIdx := idx } := by
  refine ⟨0, rfl, ?_⟩
  intro bs hLen _
  cases bs with
  | nil => exact ⟨.unit, rfl⟩
  | cons _ _ => nomatch hLen

/-- `()` (`.tuple []`) satisfies `IsIntoBytes`. -/
theorem unit_isIntoBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .tuple [], layoutIdx := idx } := by
  refine ⟨0, rfl, ?_⟩
  intro v bs hEnc
  unfold defaultCodecFuel encodeValueToBytes at hEnc
  cases v with
  | unit =>
    injection hEnc with hBs
    subst hBs
    exact ⟨rfl, rfl⟩
  | aggregate varIdx fs =>
    match varIdx, fs with
    | 0, [] =>
      injection hEnc with hBs
      subst hBs
      exact ⟨rfl, rfl⟩
    | _ + 1, _ | 0, _ :: _ => nomatch hEnc
  | _ => nomatch hEnc

/-- `bool` satisfies `IsIntoBytes` and `IsFromZeros`, but NOT `IsFromBytes`. -/
private theorem bool_encode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (idx : LayoutIdx)
    (v : Value) (bs : List AbstractByte)
    (hEnc :
      encodeValueToBytes (fuel + 1) layouts { kind := .bool, layoutIdx := idx }
        v = some bs) :
    length bs = 1 ∧ allBytesInitialized bs = true := by
  unfold encodeValueToBytes at hEnc
  cases v with
  | scalar sv =>
    dsimp only at hEnc
    cases h1 : Nat.beq sv.sizeBytes 1 <;> rw [h1] at hEnc
    · nomatch hEnc
    · dsimp only at hEnc
      cases h0 : Nat.beq sv.bits 0 <;> rw [h0] at hEnc
      · dsimp only at hEnc
        cases hb1 : Nat.beq sv.bits 1 <;> rw [hb1] at hEnc
        · nomatch hEnc
        · injection hEnc with hBs; subst hBs; exact ⟨rfl, rfl⟩
      · injection hEnc with hBs; subst hBs; exact ⟨rfl, rfl⟩
  | _ => nomatch hEnc

theorem bool_isIntoBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .bool, layoutIdx := idx } := by
  refine ⟨1, rfl, ?_⟩
  intro v bs hEnc
  exact bool_encode_anyFuel 15 layouts idx v bs hEnc

theorem bool_isFromZeros (layouts : LayoutTable) (idx : LayoutIdx) :
    IsFromZeros layouts { kind := .bool, layoutIdx := idx } :=
  ⟨1, .scalar ⟨0, 1⟩, rfl, rfl⟩

theorem bool_not_isFromBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    ¬ IsFromBytes layouts { kind := .bool, layoutIdx := idx } := by
  rintro ⟨sz, hSz, hDec⟩
  injection hSz with hSz1
  subst hSz1
  rcases hDec [.init (UInt8.ofNat 2) none] rfl rfl with ⟨v, hv⟩
  nomatch hv

/-- `bool` satisfies `IsTryFromBytes` with validity predicate `bits ≤ 1`. -/
theorem bool_isTryFromBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsTryFromBytes layouts { kind := .bool, layoutIdx := idx }
      (fun v => ∃ bits, bits ≤ 1 ∧ v = .scalar ⟨bits, 1⟩) := by
  refine ⟨1, rfl, ?_⟩
  intro bs v hDec
  unfold defaultCodecFuel decodeValueFromBytes at hDec
  cases bs with
  | nil => nomatch hDec
  | cons b0 rest =>
    cases b0 with
    | uninit => nomatch hDec
    | init b prov =>
      cases rest with
      | cons _ _ => nomatch hDec
      | nil =>
        dsimp only at hDec
        cases h0 : Nat.beq b.toBitVec.toNat 0 <;> rw [h0] at hDec
        · dsimp only at hDec
          cases h1 : Nat.beq b.toBitVec.toNat 1 <;> rw [h1] at hDec
          · nomatch hDec
          · injection hDec with hV
            exact ⟨1, Nat.le_refl 1, hV.symm⟩
        · injection hDec with hV
          exact ⟨0, Nat.zero_le 1, hV.symm⟩

private theorem char_encode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (idx : LayoutIdx)
    (v : Value) (bs : List AbstractByte)
    (hEnc :
      encodeValueToBytes (fuel + 1) layouts { kind := .char, layoutIdx := idx }
        v = some bs) :
    length bs = 4 ∧ allBytesInitialized bs = true := by
  unfold encodeValueToBytes at hEnc
  cases v with
  | scalar sv =>
    dsimp only at hEnc
    cases hCond : Bool.and (Nat.beq sv.sizeBytes 4) (isValidCharCode sv.bits) <;>
      rw [hCond] at hEnc
    · nomatch hEnc
    · simp only [Bool.and_eq_true] at hCond
      have hSz : sv.sizeBytes = 4 := Nat.eq_of_beq_eq_true hCond.1
      have ⟨hLen, hInit⟩ := encodeScalarBytes_length_and_init sv none bs hEnc
      exact ⟨hSz ▸ hLen, hInit⟩
  | _ => nomatch hEnc

/-- `char` satisfies `IsIntoBytes` and `IsFromZeros`, but NOT `IsFromBytes`. -/
theorem char_isIntoBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .char, layoutIdx := idx } := by
  refine ⟨4, rfl, ?_⟩
  intro v bs hEnc
  exact char_encode_anyFuel 15 layouts idx v bs hEnc

theorem char_isFromZeros (layouts : LayoutTable) (idx : LayoutIdx) :
    IsFromZeros layouts { kind := .char, layoutIdx := idx } :=
  ⟨4, .scalar ⟨0, 4⟩, rfl, rfl⟩

theorem char_not_isFromBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    ¬ IsFromBytes layouts { kind := .char, layoutIdx := idx } := by
  rintro ⟨sz, hSz, hDec⟩
  injection hSz with hSz4
  subst hSz4
  rcases hDec
    [.init (UInt8.ofNat 0) none,
     .init (UInt8.ofNat 216) none,
     .init (UInt8.ofNat 0) none,
     .init (UInt8.ofNat 0) none]
    rfl rfl with ⟨v, hv⟩
  nomatch hv

/-- `char` satisfies `IsTryFromBytes` with validity predicate `isValidCharCode bits = true`. -/
theorem char_isTryFromBytes (layouts : LayoutTable) (idx : LayoutIdx) :
    IsTryFromBytes layouts { kind := .char, layoutIdx := idx }
      (fun v => ∃ bits, isValidCharCode bits = true ∧ v = .scalar ⟨bits, 4⟩) := by
  refine ⟨4, rfl, ?_⟩
  intro bs v hDec
  unfold defaultCodecFuel decodeValueFromBytes at hDec
  dsimp only at hDec
  cases hLen : Nat.beq (length bs) 4 <;> rw [hLen] at hDec
  · nomatch hDec
  · dsimp only at hDec
    cases hSc : decodeScalarBytes bs false <;> rw [hSc] at hDec
    · nomatch hDec
    case some pair =>
      rcases pair with ⟨sv, prov⟩
      dsimp only at hDec
      cases hValid : isValidCharCode sv.bits <;> rw [hValid] at hDec
      · nomatch hDec
      · injection hDec with hV
        unfold decodeScalarBytes at hSc
        dsimp only at hSc
        cases hEmpty : Nat.beq (length bs) 0 <;> rw [hEmpty] at hSc
        · cases hLE : decodeLittleEndianBytes bs <;> rw [hLE] at hSc
          · nomatch hSc
          case some bp =>
            rcases bp with ⟨bits, p⟩
            injection hSc with hPair
            injection hPair with hSv _
            have hBsLen : length bs = 4 := Nat.eq_of_beq_eq_true hLen
            subst hSv
            refine ⟨bits, hValid, ?_⟩
            rw [← hV, hBsLen]
        · nomatch hSc

/-! ## 4. Homogeneous Array Combinators (`[T; n]`) -/

theorem decodeArrayChunksWith_of_allBytesInitialized
    (decodeElem : List AbstractByte → Option Value) (elemSz : Nat)
    (hElem :
      ∀ chunk,
        length chunk = elemSz →
        allBytesInitialized chunk = true →
        ∃ v, decodeElem chunk = some v) :
    ∀ (n : Nat) (bs : List AbstractByte),
      length bs = elemSz * n →
      allBytesInitialized bs = true →
      ∃ elems, decodeArrayChunksWith decodeElem elemSz n bs = some elems
  | 0, [], _, _ => ⟨[], rfl⟩
  | 0, _ :: _, hLen, _ => by simp [length] at hLen
  | k + 1, bs, hLen, hInit => by
    have hMul : elemSz * (k + 1) = elemSz * k + elemSz := Nat.mul_succ elemSz k
    have hLe : elemSz ≤ bs.length := by
      simp [length] at hLen; omega
    have hBle : Nat.ble elemSz (length bs) = true := Nat.ble_eq_true_of_le hLe
    have hChunkLen : length (bs.take elemSz) = elemSz := by
      simp [length, List.length_take]; omega
    have hRestLen : length (bs.drop elemSz) = elemSz * k := by
      simp [length, List.length_drop] at hLen ⊢
      omega
    rcases hElem (bs.take elemSz) hChunkLen (allBytesInitialized_take elemSz hInit)
      with ⟨v, hV⟩
    rcases decodeArrayChunksWith_of_allBytesInitialized decodeElem elemSz hElem
      k (bs.drop elemSz) hRestLen (allBytesInitialized_drop elemSz hInit)
      with ⟨vs, hVs⟩
    refine ⟨v :: vs, ?_⟩
    unfold decodeArrayChunksWith
    simp [hBle, hV, hVs]

theorem encodeListWith_length_and_init
    (encodeElem : Value → Option (List AbstractByte)) (elemSz : Nat)
    (hElem : ∀ e eBs, encodeElem e = some eBs → allBytesInitialized eBs = true) :
    ∀ (elems : List Value) (bs : List AbstractByte),
      encodeListWith encodeElem elemSz elems = some bs →
      length bs = elemSz * length elems ∧ allBytesInitialized bs = true
  | [], bs, hEnc => by
    injection hEnc with hBs; subst hBs; simp [length]
  | v :: rest, bs, hEnc => by
    unfold encodeListWith at hEnc
    cases hEv : encodeElem v <;> rw [hEv] at hEnc
    · nomatch hEnc
    case some eBs =>
      dsimp only at hEnc
      cases hEq : Nat.beq (length eBs) elemSz <;> rw [hEq] at hEnc
      · nomatch hEnc
      · dsimp only at hEnc
        cases hRest : encodeListWith encodeElem elemSz rest <;> rw [hRest] at hEnc
        · nomatch hEnc
        case some restBs =>
          injection hEnc with hBs; subst hBs
          rw [appendAbstractBytes_eq_append]
          have hEBsLen : eBs.length = elemSz := Nat.eq_of_beq_eq_true hEq
          have ⟨hRLen, hRInit⟩ :=
            encodeListWith_length_and_init encodeElem elemSz hElem rest restBs hRest
          refine ⟨?_, allBytesInitialized_append (hElem v eBs hEv) hRInit⟩
          simp [length, hEBsLen] at hRLen ⊢
          have : elemSz * (rest.length + 1) = elemSz * rest.length + elemSz :=
            Nat.mul_succ elemSz rest.length
          omega

private theorem array_uint_decode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (w : UintTy) (n : Nat)
    (idx : LayoutIdx) (sz : Nat) (hSz : intCastTargetBytes (.uint w) = some sz)
    (hNz : Nat.beq sz 0 = false) (bs : List AbstractByte)
    (hLen : length bs = sz * n) (hInit : allBytesInitialized bs = true) :
    ∃ v,
      decodeValueFromBytes (fuel + 2) layouts
        { kind := .array (.uint w) n, layoutIdx := idx } bs = some v := by
  cases n with
  | zero =>
    cases bs with
    | nil => exact ⟨.aggregate 0 [], rfl⟩
    | cons _ _ => simp [length] at hLen
  | succ k =>
    rcases decodeArrayChunksWith_of_allBytesInitialized
      (fun chunk =>
        decodeValueFromBytes (fuel + 1) layouts { kind := .uint w, layoutIdx := 0 }
          chunk)
      sz
      (fun chunk hCL hCI => uint_decode_anyFuel fuel layouts w 0 sz hSz hNz chunk hCL hCI)
      (k + 1) bs hLen hInit with ⟨elems, hElems⟩
    refine ⟨.aggregate 0 elems, ?_⟩
    have hK : Nat.beq (k + 1) 0 = false := rfl
    have hBeq : Nat.beq (length bs) (sz * (k + 1)) = true := by simp [hLen]
    unfold decodeValueFromBytes
    simp [rigidTyKindByteSize, hK, hSz, hBeq, hElems]

private theorem array_uint_encode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (w : UintTy) (n : Nat)
    (idx : LayoutIdx) (sz : Nat) (hSz : intCastTargetBytes (.uint w) = some sz)
    (v : Value) (bs : List AbstractByte)
    (hEnc :
      encodeValueToBytes (fuel + 2) layouts
        { kind := .array (.uint w) n, layoutIdx := idx } v = some bs) :
    length bs = sz * n ∧ allBytesInitialized bs = true := by
  cases n with
  | zero =>
    unfold encodeValueToBytes at hEnc
    cases v with
    | unit => injection hEnc with hBs; subst hBs; simp [length]
    | aggregate varIdx fs =>
      match varIdx, fs with
      | 0, [] => injection hEnc with hBs; subst hBs; simp [length]
      | _ + 1, _ | 0, _ :: _ => nomatch hEnc
    | _ => nomatch hEnc
  | succ k =>
    unfold encodeValueToBytes at hEnc
    have hK : Nat.beq (k + 1) 0 = false := rfl
    cases v with
    | aggregate varIdx elems =>
      cases varIdx with
      | succ _ => nomatch hEnc
      | zero =>
        simp only [rigidTyKindByteSize, hK, hSz] at hEnc
        cases hLenEq : Nat.beq (length elems) (k + 1) <;> rw [hLenEq] at hEnc
        · nomatch hEnc
        · dsimp only at hEnc
          have ⟨hBLen, hBInit⟩ :=
            encodeListWith_length_and_init
              (fun e =>
                encodeValueToBytes (fuel + 1) layouts
                  { kind := .uint w, layoutIdx := 0 } e)
              sz
              (fun e eBs hE => (uint_encode_anyFuel fuel layouts w 0 sz hSz e eBs hE).2)
              elems bs hEnc
          have hELen : length elems = k + 1 := Nat.eq_of_beq_eq_true hLenEq
          exact ⟨hELen ▸ hBLen, hBInit⟩
    | _ => nomatch hEnc

private theorem array_int_decode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (w : IntTy) (n : Nat)
    (idx : LayoutIdx) (sz : Nat) (hSz : intCastTargetBytes (.int w) = some sz)
    (hNz : Nat.beq sz 0 = false) (bs : List AbstractByte)
    (hLen : length bs = sz * n) (hInit : allBytesInitialized bs = true) :
    ∃ v,
      decodeValueFromBytes (fuel + 2) layouts
        { kind := .array (.int w) n, layoutIdx := idx } bs = some v := by
  cases n with
  | zero =>
    cases bs with
    | nil => exact ⟨.aggregate 0 [], rfl⟩
    | cons _ _ => simp [length] at hLen
  | succ k =>
    rcases decodeArrayChunksWith_of_allBytesInitialized
      (fun chunk =>
        decodeValueFromBytes (fuel + 1) layouts { kind := .int w, layoutIdx := 0 }
          chunk)
      sz
      (fun chunk hCL hCI => int_decode_anyFuel fuel layouts w 0 sz hSz hNz chunk hCL hCI)
      (k + 1) bs hLen hInit with ⟨elems, hElems⟩
    refine ⟨.aggregate 0 elems, ?_⟩
    have hK : Nat.beq (k + 1) 0 = false := rfl
    have hBeq : Nat.beq (length bs) (sz * (k + 1)) = true := by simp [hLen]
    unfold decodeValueFromBytes
    simp [rigidTyKindByteSize, hK, hSz, hBeq, hElems]

private theorem array_int_encode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (w : IntTy) (n : Nat)
    (idx : LayoutIdx) (sz : Nat) (hSz : intCastTargetBytes (.int w) = some sz)
    (v : Value) (bs : List AbstractByte)
    (hEnc :
      encodeValueToBytes (fuel + 2) layouts
        { kind := .array (.int w) n, layoutIdx := idx } v = some bs) :
    length bs = sz * n ∧ allBytesInitialized bs = true := by
  cases n with
  | zero =>
    unfold encodeValueToBytes at hEnc
    cases v with
    | unit => injection hEnc with hBs; subst hBs; simp [length]
    | aggregate varIdx fs =>
      match varIdx, fs with
      | 0, [] => injection hEnc with hBs; subst hBs; simp [length]
      | _ + 1, _ | 0, _ :: _ => nomatch hEnc
    | _ => nomatch hEnc
  | succ k =>
    unfold encodeValueToBytes at hEnc
    have hK : Nat.beq (k + 1) 0 = false := rfl
    cases v with
    | aggregate varIdx elems =>
      cases varIdx with
      | succ _ => nomatch hEnc
      | zero =>
        simp only [rigidTyKindByteSize, hK, hSz] at hEnc
        cases hLenEq : Nat.beq (length elems) (k + 1) <;> rw [hLenEq] at hEnc
        · nomatch hEnc
        · dsimp only at hEnc
          have ⟨hBLen, hBInit⟩ :=
            encodeListWith_length_and_init
              (fun e =>
                encodeValueToBytes (fuel + 1) layouts
                  { kind := .int w, layoutIdx := 0 } e)
              sz
              (fun e eBs hE => (int_encode_anyFuel fuel layouts w 0 sz hSz e eBs hE).2)
              elems bs hEnc
          have hELen : length elems = k + 1 := Nat.eq_of_beq_eq_true hLenEq
          exact ⟨hELen ▸ hBLen, hBInit⟩
    | _ => nomatch hEnc

theorem array_uint_isFromBytes
    (layouts : LayoutTable) (w : UintTy) (n : Nat) (idx : LayoutIdx) :
    IsFromBytes layouts { kind := .array (.uint w) n, layoutIdx := idx } := by
  rcases uintWidth_targetBytes w with ⟨sz, hSz, hNz⟩
  refine ⟨sz * n, by simp [rigidTyByteSize, rigidTyKindByteSize, hSz], ?_⟩
  exact array_uint_decode_anyFuel 14 layouts w n idx sz hSz hNz

theorem array_uint_isIntoBytes
    (layouts : LayoutTable) (w : UintTy) (n : Nat) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .array (.uint w) n, layoutIdx := idx } := by
  rcases uintWidth_targetBytes w with ⟨sz, hSz, _⟩
  refine ⟨sz * n, by simp [rigidTyByteSize, rigidTyKindByteSize, hSz], ?_⟩
  exact array_uint_encode_anyFuel 14 layouts w n idx sz hSz

theorem array_int_isFromBytes
    (layouts : LayoutTable) (w : IntTy) (n : Nat) (idx : LayoutIdx) :
    IsFromBytes layouts { kind := .array (.int w) n, layoutIdx := idx } := by
  rcases intWidth_targetBytes w with ⟨sz, hSz, hNz⟩
  refine ⟨sz * n, by simp [rigidTyByteSize, rigidTyKindByteSize, hSz], ?_⟩
  exact array_int_decode_anyFuel 14 layouts w n idx sz hSz hNz

theorem array_int_isIntoBytes
    (layouts : LayoutTable) (w : IntTy) (n : Nat) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .array (.int w) n, layoutIdx := idx } := by
  rcases intWidth_targetBytes w with ⟨sz, hSz, _⟩
  refine ⟨sz * n, by simp [rigidTyByteSize, rigidTyKindByteSize, hSz], ?_⟩
  exact array_int_encode_anyFuel 14 layouts w n idx sz hSz

theorem array_u8_n_isFromBytes
    (layouts : LayoutTable) (n : Nat) (idx : LayoutIdx) :
    IsFromBytes layouts { kind := .array (.uint .u8) n, layoutIdx := idx } :=
  array_uint_isFromBytes layouts .u8 n idx

theorem array_u8_n_isIntoBytes
    (layouts : LayoutTable) (n : Nat) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .array (.uint .u8) n, layoutIdx := idx } :=
  array_uint_isIntoBytes layouts .u8 n idx

theorem array_u8_n_isFromZeros
    (layouts : LayoutTable) (n : Nat) (idx : LayoutIdx) :
    IsFromZeros layouts { kind := .array (.uint .u8) n, layoutIdx := idx } :=
  isFromBytes_implies_isFromZeros _ _ (array_u8_n_isFromBytes layouts n idx)

private theorem array_bool_encode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (n : Nat)
    (idx : LayoutIdx) (v : Value) (bs : List AbstractByte)
    (hEnc :
      encodeValueToBytes (fuel + 2) layouts
        { kind := .array .bool n, layoutIdx := idx } v = some bs) :
    length bs = 1 * n ∧ allBytesInitialized bs = true := by
  cases n with
  | zero =>
    unfold encodeValueToBytes at hEnc
    cases v with
    | unit => injection hEnc with hBs; subst hBs; simp [length]
    | aggregate varIdx fs =>
      match varIdx, fs with
      | 0, [] => injection hEnc with hBs; subst hBs; simp [length]
      | _ + 1, _ | 0, _ :: _ => nomatch hEnc
    | _ => nomatch hEnc
  | succ k =>
    unfold encodeValueToBytes at hEnc
    have hK : Nat.beq (k + 1) 0 = false := rfl
    cases v with
    | aggregate varIdx elems =>
      cases varIdx with
      | succ _ => nomatch hEnc
      | zero =>
        simp only [hK] at hEnc
        cases hLenEq : Nat.beq (length elems) (k + 1) <;> rw [hLenEq] at hEnc
        · nomatch hEnc
        · dsimp only at hEnc
          have ⟨hBLen, hBInit⟩ :=
            encodeListWith_length_and_init
              (fun e =>
                encodeValueToBytes (fuel + 1) layouts
                  { kind := .bool, layoutIdx := 0 } e)
              1
              (fun e eBs hE => (bool_encode_anyFuel fuel layouts 0 e eBs hE).2)
              elems bs hEnc
          have hELen : length elems = k + 1 := Nat.eq_of_beq_eq_true hLenEq
          exact ⟨hELen ▸ hBLen, hBInit⟩
    | _ => nomatch hEnc

private theorem array_char_encode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (n : Nat)
    (idx : LayoutIdx) (v : Value) (bs : List AbstractByte)
    (hEnc :
      encodeValueToBytes (fuel + 2) layouts
        { kind := .array .char n, layoutIdx := idx } v = some bs) :
    length bs = 4 * n ∧ allBytesInitialized bs = true := by
  cases n with
  | zero =>
    unfold encodeValueToBytes at hEnc
    cases v with
    | unit => injection hEnc with hBs; subst hBs; simp [length]
    | aggregate varIdx fs =>
      match varIdx, fs with
      | 0, [] => injection hEnc with hBs; subst hBs; simp [length]
      | _ + 1, _ | 0, _ :: _ => nomatch hEnc
    | _ => nomatch hEnc
  | succ k =>
    unfold encodeValueToBytes at hEnc
    have hK : Nat.beq (k + 1) 0 = false := rfl
    cases v with
    | aggregate varIdx elems =>
      cases varIdx with
      | succ _ => nomatch hEnc
      | zero =>
        simp only [hK] at hEnc
        cases hLenEq : Nat.beq (length elems) (k + 1) <;> rw [hLenEq] at hEnc
        · nomatch hEnc
        · dsimp only at hEnc
          have ⟨hBLen, hBInit⟩ :=
            encodeListWith_length_and_init
              (fun e =>
                encodeValueToBytes (fuel + 1) layouts
                  { kind := .char, layoutIdx := 0 } e)
              4
              (fun e eBs hE => (char_encode_anyFuel fuel layouts 0 e eBs hE).2)
              elems bs hEnc
          have hELen : length elems = k + 1 := Nat.eq_of_beq_eq_true hLenEq
          exact ⟨hELen ▸ hBLen, hBInit⟩
    | _ => nomatch hEnc

/-- Homogeneous boolean arrays `[bool; n]` satisfy `IsIntoBytes`. -/
theorem array_bool_isIntoBytes
    (layouts : LayoutTable) (n : Nat) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .array .bool n, layoutIdx := idx } := by
  refine ⟨1 * n, by simp [rigidTyByteSize], ?_⟩
  exact array_bool_encode_anyFuel 14 layouts n idx

/-- Homogeneous character arrays `[char; n]` satisfy `IsIntoBytes`. -/
theorem array_char_isIntoBytes
    (layouts : LayoutTable) (n : Nat) (idx : LayoutIdx) :
    IsIntoBytes layouts { kind := .array .char n, layoutIdx := idx } := by
  refine ⟨4 * n, by simp [rigidTyByteSize], ?_⟩
  exact array_char_encode_anyFuel 14 layouts n idx

/-- Homogeneous boolean arrays `[bool; n]` satisfy `IsFromBytes` if and only if `n = 0`. -/
theorem array_bool_isFromBytes_iff_zero
    (layouts : LayoutTable) (n : Nat) (idx : LayoutIdx) :
    IsFromBytes layouts { kind := .array .bool n, layoutIdx := idx } ↔ n = 0 := by
  constructor
  · rintro ⟨sz, hSz, hDec⟩
    cases n with
    | zero => rfl
    | succ k =>
      injection hSz with hSzEq
      subst hSzEq
      let badBs := .init (UInt8.ofNat 2) none :: zeroInitBytes k
      have hZ : (zeroInitBytes k).length = k := length_zeroInitBytes k
      have hBadLen : length badBs = 1 * (k + 1) := by
        change (zeroInitBytes k).length + 1 = 1 * (k + 1)
        rw [hZ]
        omega
      have hBadInit : allBytesInitialized badBs = true :=
        allBytesInitialized_zeroInitBytes k
      have hBadLenMul : length badBs = Nat.mul 1 (k + 1) := hBadLen
      rcases hDec badBs hBadLenMul hBadInit with ⟨v, hv⟩
      rw [show defaultCodecFuel = 15 + 1 from rfl] at hv
      unfold decodeValueFromBytes at hv
      have hK : Nat.beq (k + 1) 0 = false := rfl
      have hBeqLen : Nat.beq (length badBs) (Nat.mul 1 (k + 1)) = true := by
        change Nat.beq (length badBs) (1 * (k + 1)) = true
        rw [hBadLen]; exact Nat.beq_refl _
      have hBle : Nat.ble 1 (length badBs) = true := by
        rw [hBadLen]
        exact Nat.ble_eq_true_of_le (by omega)
      dsimp only [rigidTyKindByteSize] at hv
      rw [hK] at hv
      dsimp only at hv
      rw [hBeqLen] at hv
      dsimp only at hv
      unfold decodeArrayChunksWith at hv
      rw [hBle] at hv
      dsimp only [badBs, takeAbstractBytes] at hv
      have hChunkNone :
          decodeValueFromBytes 15 layouts { kind := .bool, layoutIdx := 0 }
            [.init (UInt8.ofNat 2) none] = none := rfl
      rw [hChunkNone] at hv
      nomatch hv
  · intro hZero
    subst hZero
    refine ⟨0, rfl, ?_⟩
    intro bs hLen _
    cases bs with
    | nil => exact ⟨.aggregate 0 [], rfl⟩
    | cons _ _ => nomatch hLen

/-- Homogeneous character arrays `[char; n]` satisfy `IsFromBytes` if and only if `n = 0`. -/
theorem array_char_isFromBytes_iff_zero
    (layouts : LayoutTable) (n : Nat) (idx : LayoutIdx) :
    IsFromBytes layouts { kind := .array .char n, layoutIdx := idx } ↔ n = 0 := by
  constructor
  · rintro ⟨sz, hSz, hDec⟩
    cases n with
    | zero => rfl
    | succ k =>
      injection hSz with hSzEq
      subst hSzEq
      let surr : List AbstractByte :=
        [.init (UInt8.ofNat 0) none, .init (UInt8.ofNat 216) none,
         .init (UInt8.ofNat 0) none, .init (UInt8.ofNat 0) none]
      let badBs := surr ++ zeroInitBytes (4 * k)
      have hZ : (zeroInitBytes (4 * k)).length = 4 * k := length_zeroInitBytes (4 * k)
      have hBadLen : length badBs = 4 * (k + 1) := by
        simp [badBs, surr, length, hZ]
        omega
      have hBadInit : allBytesInitialized badBs = true :=
        allBytesInitialized_append rfl (allBytesInitialized_zeroInitBytes (4 * k))
      rcases hDec badBs hBadLen hBadInit with ⟨v, hv⟩
      rw [show defaultCodecFuel = 15 + 1 from rfl] at hv
      unfold decodeValueFromBytes at hv
      have hK : Nat.beq (k + 1) 0 = false := rfl
      have hBeqLen : Nat.beq (length badBs) (Nat.mul 4 (k + 1)) = true := by
        change Nat.beq (length badBs) (4 * (k + 1)) = true
        rw [hBadLen]; exact Nat.beq_refl _
      have hBle : Nat.ble 4 (length badBs) = true := by
        rw [hBadLen]
        exact Nat.ble_eq_true_of_le (by omega)
      dsimp only [rigidTyKindByteSize] at hv
      rw [hK] at hv
      dsimp only at hv
      rw [hBeqLen] at hv
      dsimp only at hv
      unfold decodeArrayChunksWith at hv
      rw [hBle] at hv
      dsimp only [badBs, surr, List.cons_append, List.nil_append, takeAbstractBytes] at hv
      have hChunkNone :
          decodeValueFromBytes 15 layouts { kind := .char, layoutIdx := 0 } surr = none := rfl
      rw [hChunkNone] at hv
      nomatch hv
  · intro hZero
    subst hZero
    refine ⟨0, rfl, ?_⟩
    intro bs hLen _
    cases bs with
    | nil => exact ⟨.aggregate 0 [], rfl⟩
    | cons _ _ => nomatch hLen

/-! ## 5. Decidable Layout Certificate Checkers -/

/-- Decidable certificate checker for `IsUnaligned`. -/
@[reducible]
def checkUnaligned (layouts : LayoutTable) (ty : Ty) : Bool :=
  match tyAlignmentBytes layouts ty with
  | some a => a == 1
  | none => false

theorem checkUnaligned_sound
    (layouts : LayoutTable) (ty : Ty)
    (h : checkUnaligned layouts ty = true) :
    IsUnaligned layouts ty := by
  unfold checkUnaligned IsUnaligned at *
  cases hA : tyAlignmentBytes layouts ty <;> rw [hA] at h
  · nomatch h
  case some a =>
    simp at h
    exact congrArg some h

theorem checkValidForTrait_unaligned_sound
    (layouts : LayoutTable) (ty : Ty)
    (h : checkUnaligned layouts ty = true) :
    ValidForTrait .unaligned layouts ty :=
  checkUnaligned_sound layouts ty h

/-- Decidable certificate checker for `IsFromZeros`. -/
@[reducible]
def checkFromZeros (layouts : LayoutTable) (ty : Ty) : Bool :=
  match rigidTyByteSize layouts ty with
  | none => false
  | some sz =>
    (decodeValueFromBytes defaultCodecFuel layouts ty (zeroInitBytes sz)).isSome

theorem checkFromZeros_sound
    (layouts : LayoutTable) (ty : Ty)
    (h : checkFromZeros layouts ty = true) :
    IsFromZeros layouts ty := by
  unfold checkFromZeros IsFromZeros at *
  cases hSz : rigidTyByteSize layouts ty <;> rw [hSz] at h
  · nomatch h
  case some sz =>
    dsimp only [Option.isSome] at h
    cases hDec :
        decodeValueFromBytes defaultCodecFuel layouts ty (zeroInitBytes sz) <;>
      rw [hDec] at h
    · nomatch h
    case some v =>
      exact ⟨sz, v, rfl, hDec⟩

theorem checkValidForTrait_fromZeros_sound
    (layouts : LayoutTable) (ty : Ty)
    (h : checkFromZeros layouts ty = true) :
    ValidForTrait .fromZeros layouts ty :=
  checkFromZeros_sound layouts ty h

/-- Base `RigidTy` kinds that satisfy both `FromBytes` and `IntoBytes`. -/
def checkBaseFromBytesKind : RigidTy → Bool
  | .uint _ | .int _ | .tuple []
  | .array (.uint _) _ | .array (.int _) _ => true
  | _ => false

private theorem checkBaseFromBytesKind_decode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (k : RigidTy) (idx : LayoutIdx)
    (fSz : Nat) (hBase : checkBaseFromBytesKind k = true)
    (hFSz : rigidTyKindByteSize k = some fSz)
    (bs : List AbstractByte) (hLen : length bs = fSz)
    (hInit : allBytesInitialized bs = true) :
    ∃ v,
      decodeValueFromBytes (fuel + 2) layouts { kind := k, layoutIdx := idx } bs =
        some v := by
  cases k with
  | uint w =>
    rcases uintWidth_targetBytes w with ⟨sz, hSz, hNz⟩
    simp [rigidTyKindByteSize, hSz] at hFSz
    subst hFSz
    exact uint_decode_anyFuel (fuel + 1) layouts w idx sz hSz hNz bs hLen hInit
  | int w =>
    rcases intWidth_targetBytes w with ⟨sz, hSz, hNz⟩
    simp [rigidTyKindByteSize, hSz] at hFSz
    subst hFSz
    exact int_decode_anyFuel (fuel + 1) layouts w idx sz hSz hNz bs hLen hInit
  | tuple ks =>
    cases ks with
    | nil =>
      simp [rigidTyKindByteSize] at hFSz
      subst hFSz
      cases bs with
      | nil => exact ⟨.unit, rfl⟩
      | cons _ _ => nomatch hLen
    | cons _ _ => nomatch hBase
  | array elem n =>
    cases elem with
    | uint w =>
      rcases uintWidth_targetBytes w with ⟨sz, hSz, hNz⟩
      simp [rigidTyKindByteSize, hSz] at hFSz
      subst hFSz
      exact array_uint_decode_anyFuel fuel layouts w n idx sz hSz hNz bs hLen hInit
    | int w =>
      rcases intWidth_targetBytes w with ⟨sz, hSz, hNz⟩
      simp [rigidTyKindByteSize, hSz] at hFSz
      subst hFSz
      exact array_int_decode_anyFuel fuel layouts w n idx sz hSz hNz bs hLen hInit
    | _ => nomatch hBase
  | _ => nomatch hBase

private theorem checkBaseFromBytesKind_encode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (k : RigidTy) (idx : LayoutIdx)
    (fSz : Nat) (hBase : checkBaseFromBytesKind k = true)
    (hFSz : rigidTyKindByteSize k = some fSz)
    (v : Value) (bs : List AbstractByte)
    (hEnc :
      encodeValueToBytes (fuel + 2) layouts { kind := k, layoutIdx := idx } v =
        some bs) :
    length bs = fSz ∧ allBytesInitialized bs = true := by
  cases k with
  | uint w =>
    rcases uintWidth_targetBytes w with ⟨sz, hSz, _⟩
    simp [rigidTyKindByteSize, hSz] at hFSz
    subst hFSz
    exact uint_encode_anyFuel (fuel + 1) layouts w idx sz hSz v bs hEnc
  | int w =>
    rcases intWidth_targetBytes w with ⟨sz, hSz, _⟩
    simp [rigidTyKindByteSize, hSz] at hFSz
    subst hFSz
    exact int_encode_anyFuel (fuel + 1) layouts w idx sz hSz v bs hEnc
  | tuple ks =>
    cases ks with
    | nil =>
      simp [rigidTyKindByteSize] at hFSz
      subst hFSz
      unfold encodeValueToBytes at hEnc
      cases v with
      | unit => injection hEnc with hBs; subst hBs; exact ⟨rfl, rfl⟩
      | aggregate varIdx fs =>
        match varIdx, fs with
        | 0, [] => injection hEnc with hBs; subst hBs; exact ⟨rfl, rfl⟩
        | _ + 1, _ | 0, _ :: _ => nomatch hEnc
      | _ => nomatch hEnc
    | cons _ _ => nomatch hBase
  | array elem n =>
    cases elem with
    | uint w =>
      rcases uintWidth_targetBytes w with ⟨sz, hSz, _⟩
      simp [rigidTyKindByteSize, hSz] at hFSz
      subst hFSz
      exact array_uint_encode_anyFuel fuel layouts w n idx sz hSz v bs hEnc
    | int w =>
      rcases intWidth_targetBytes w with ⟨sz, hSz, _⟩
      simp [rigidTyKindByteSize, hSz] at hFSz
      subst hFSz
      exact array_int_encode_anyFuel fuel layouts w n idx sz hSz v bs hEnc
    | _ => nomatch hBase
  | _ => nomatch hBase

private theorem checkBaseFromBytesKind_hasByteSize
    {k : RigidTy} (hBase : checkBaseFromBytesKind k = true) :
    ∃ sz, rigidTyKindByteSize k = some sz := by
  cases k with
  | uint w =>
    rcases uintWidth_targetBytes w with ⟨sz, hSz, _⟩
    exact ⟨sz, hSz⟩
  | int w =>
    rcases intWidth_targetBytes w with ⟨sz, hSz, _⟩
    exact ⟨sz, hSz⟩
  | tuple ks =>
    cases ks with
    | nil => exact ⟨0, rfl⟩
    | cons _ _ => nomatch hBase
  | array elem n =>
    cases elem with
    | uint w =>
      rcases uintWidth_targetBytes w with ⟨sz, hSz, _⟩
      exact ⟨sz * n, by simp [rigidTyKindByteSize, hSz]⟩
    | int w =>
      rcases intWidth_targetBytes w with ⟨sz, hSz, _⟩
      exact ⟨sz * n, by simp [rigidTyKindByteSize, hSz]⟩
    | _ => nomatch hBase
  | _ => nomatch hBase

theorem checkBaseFromBytesKind_isFromBytes
    (layouts : LayoutTable) (k : RigidTy) (idx : LayoutIdx)
    (hBase : checkBaseFromBytesKind k = true) :
    IsFromBytes layouts { kind := k, layoutIdx := idx } := by
  rcases checkBaseFromBytesKind_hasByteSize hBase with ⟨sz, hSz⟩
  refine ⟨sz, by simp [rigidTyByteSize, hSz], ?_⟩
  exact checkBaseFromBytesKind_decode_anyFuel 14 layouts k idx sz hBase hSz

theorem checkBaseFromBytesKind_isIntoBytes
    (layouts : LayoutTable) (k : RigidTy) (idx : LayoutIdx)
    (hBase : checkBaseFromBytesKind k = true) :
    IsIntoBytes layouts { kind := k, layoutIdx := idx } := by
  rcases checkBaseFromBytesKind_hasByteSize hBase with ⟨sz, hSz⟩
  refine ⟨sz, by simp [rigidTyByteSize, hSz], ?_⟩
  exact checkBaseFromBytesKind_encode_anyFuel 14 layouts k idx sz hBase hSz

/--
Checks that `offs` and `fks` are base `FromBytes`/`IntoBytes` fields placed
contiguously starting at `curOff`, returning the final cumulative offset.
-/
def checkAdtFieldsContiguous
    (curOff : Nat) : List Size → List RigidTy → Option Nat
  | [], [] => some curOff
  | off :: offs, fk :: fks =>
    if checkBaseFromBytesKind fk && (off.bytes == curOff) then
      match rigidTyKindByteSize fk with
      | none => none
      | some fSz => checkAdtFieldsContiguous (curOff + fSz) offs fks
    else
      none
  | _, _ => none

private theorem checkAdtFieldsContiguous_props :
    ∀ (offs : List Size) (fks : List RigidTy) (curOff totalOff : Nat),
      checkAdtFieldsContiguous curOff offs fks = some totalOff →
      fks.length = offs.length ∧ curOff ≤ totalOff
  | [], [], _, _, h => by
    injection h with hEq; subst hEq; exact ⟨rfl, Nat.le_refl _⟩
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | off :: offs, fk :: fks, curOff, totalOff, h => by
    unfold checkAdtFieldsContiguous at h
    split at h
    · cases hSz : rigidTyKindByteSize fk <;> rw [hSz] at h
      · nomatch h
      case some fSz =>
        have ⟨hLen, hLe⟩ :=
          checkAdtFieldsContiguous_props offs fks (curOff + fSz) totalOff h
        exact ⟨congrArg Nat.succ hLen, by omega⟩
    · nomatch h

@[simp]
private theorem writeAbstractBytesAt_nil
    (buf : List AbstractByte) (off : Nat) :
    writeAbstractBytesAt buf off [] = some buf := by
  cases buf <;> rfl

private theorem writeAbstractBytesAt_append_replicate :
    ∀ (pre patch : List AbstractByte) (rem : Nat),
      writeAbstractBytesAt
        (pre ++ List.replicate (patch.length + rem) .uninit)
        pre.length
        patch =
        some (pre ++ patch ++ List.replicate rem .uninit)
  | [], [], _ => by simp
  | [], w :: ws, rem => by
    have ih := writeAbstractBytesAt_append_replicate [] ws rem
    simp only [List.nil_append, List.length_nil, List.length_cons] at ih ⊢
    have hAdd : ws.length + 1 + rem = (ws.length + rem) + 1 := by omega
    rw [hAdd, List.replicate_succ]
    dsimp only [writeAbstractBytesAt]
    rw [ih]
    rfl
  | _ :: _, [], _ => by simp
  | b :: bs, w :: ws, rem => by
    have ih := writeAbstractBytesAt_append_replicate bs (w :: ws) rem
    dsimp only [List.cons_append, List.length_cons] at ih ⊢
    dsimp only [writeAbstractBytesAt]
    rw [ih]

private theorem checkAdtFieldsContiguous_decode
    (layouts : LayoutTable) (bs : List AbstractByte)
    (hInit : allBytesInitialized bs = true) :
    ∀ (offs : List Size) (fks : List RigidTy) (curOff totalOff : Nat),
      checkAdtFieldsContiguous curOff offs fks = some totalOff →
      totalOff ≤ bs.length →
      ∃ vals,
        decodeFieldsAtOffsetsWith
          (fun k s =>
            decodeValueFromBytes 15 layouts { kind := k, layoutIdx := 0 } s)
          (fun k => rigidTyByteSize layouts { kind := k, layoutIdx := 0 })
          bs offs fks = some vals
  | [], [], _, _, _, _ => ⟨[], rfl⟩
  | [], _ :: _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, h, _ => nomatch h
  | off :: offs, fk :: fks, curOff, totalOff, hContig, hLe => by
    unfold checkAdtFieldsContiguous at hContig
    split at hContig
    case isTrue hCond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨hBase, hOff⟩
      cases hFSz : rigidTyKindByteSize fk <;> rw [hFSz] at hContig
      · nomatch hContig
      case some fSz =>
        have ⟨_, hNextLe⟩ :=
          checkAdtFieldsContiguous_props offs fks (curOff + fSz) totalOff hContig
        have hInBounds : off.bytes + fSz ≤ bs.length := by omega
        have hBle : Nat.ble (off.bytes + fSz) (length bs) = true :=
          Nat.ble_eq_true_of_le hInBounds
        let fSlice := (bs.drop off.bytes).take fSz
        have hSliceLen : length fSlice = fSz := by
          simp [fSlice, length, List.length_take, List.length_drop]; omega
        have hSliceInit : allBytesInitialized fSlice = true :=
          allBytesInitialized_take fSz (allBytesInitialized_drop off.bytes hInit)
        rcases checkBaseFromBytesKind_decode_anyFuel 13 layouts fk 0 fSz hBase
          hFSz fSlice hSliceLen hSliceInit with ⟨v, hV⟩
        rcases checkAdtFieldsContiguous_decode layouts bs hInit offs fks
          (curOff + fSz) totalOff hContig hLe with ⟨vs, hVs⟩
        refine ⟨v :: vs, ?_⟩
        unfold decodeFieldsAtOffsetsWith sliceAbstractBytes
        simp [rigidTyByteSize, hFSz, hBle, fSlice, hV, hVs]
    case isFalse => nomatch hContig

private theorem checkAdtFieldsContiguous_encode
    (layouts : LayoutTable) :
    ∀ (offs : List Size) (fks : List RigidTy) (vals : List Value)
      (pre : List AbstractByte) (curOff totalOff : Nat)
      (outBs : List AbstractByte),
      checkAdtFieldsContiguous curOff offs fks = some totalOff →
      pre.length = curOff →
      allBytesInitialized pre = true →
      encodeFieldsAtOffsetsWith
        (fun k fv =>
          encodeValueToBytes 15 layouts { kind := k, layoutIdx := 0 } fv)
        (fun fv => encodeUntypedValueToBytes 15 fv)
        offs fks vals
        (pre ++ List.replicate (totalOff - curOff) .uninit) = some outBs →
      length outBs = totalOff ∧ allBytesInitialized outBs = true
  | [], [], [], pre, curOff, totalOff, outBs, hContig, hPreLen, hPreInit, hEnc => by
    injection hContig with hEq; subst hEq
    simp [encodeFieldsAtOffsetsWith] at hEnc
    subst hEnc
    exact ⟨hPreLen, hPreInit⟩
  | [], [], _ :: _, _, _, _, _, _, _, _, hEnc => nomatch hEnc
  | [], _ :: _, _, _, _, _, _, hContig, _, _, _ => nomatch hContig
  | _ :: _, [], _, _, _, _, _, hContig, _, _, _ => nomatch hContig
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, hEnc => nomatch hEnc
  | off :: offs, fk :: fks, v :: vs, pre, curOff, totalOff, outBs,
      hContig, hPreLen, hPreInit, hEnc => by
    unfold checkAdtFieldsContiguous at hContig
    split at hContig
    case isTrue hCond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨hBase, hOff⟩
      cases hFSz : rigidTyKindByteSize fk <;> rw [hFSz] at hContig
      · nomatch hContig
      case some fSz =>
        have ⟨_, hNextLe⟩ :=
          checkAdtFieldsContiguous_props offs fks (curOff + fSz) totalOff hContig
        unfold encodeFieldsAtOffsetsWith at hEnc
        dsimp only at hEnc
        cases hEv :
            encodeValueToBytes 15 layouts { kind := fk, layoutIdx := 0 } v <;>
          rw [hEv] at hEnc
        · simp [hFSz] at hEnc
        case some fBytes =>
          dsimp only at hEnc
          have ⟨hFLen, hFInit⟩ :=
            checkBaseFromBytesKind_encode_anyFuel 13 layouts fk 0 fSz hBase hFSz
              v fBytes hEv
          have hSub : totalOff - curOff = fBytes.length + (totalOff - (curOff + fSz)) := by
            simp [length] at hFLen; omega
          have hOffPre : off.bytes = pre.length := by omega
          rw [hSub, hOffPre,
              writeAbstractBytesAt_append_replicate pre fBytes
                (totalOff - (curOff + fSz))] at hEnc
          dsimp only at hEnc
          exact checkAdtFieldsContiguous_encode layouts offs fks vs
            (pre ++ fBytes) (curOff + fSz) totalOff outBs hContig
            (by simp [length] at hFLen; simp [hPreLen, hFLen])
            (allBytesInitialized_append hPreInit hFInit)
            hEnc
    case isFalse => nomatch hContig

/--
Checks whether `ty` has a single-variant struct layout whose field offsets
match `fieldKinds` contiguously from byte offset `0` up to `l.size.bytes`.
-/
def checkAdtContiguousLayout
    (layouts : LayoutTable) (ty : Ty) (fieldKinds : List RigidTy) : Bool :=
  match LayoutTable.lookup layouts ty.layoutIdx with
  | none => false
  | some l =>
    match l.isUninhabited, l.variants, l.fields with
    | false, .single _, .arbitrary offs _ =>
      match checkAdtFieldsContiguous 0 offs fieldKinds with
      | none => false
      | some totalOff => l.size.bytes == totalOff
    | _, _, _ => false

theorem checkAdtContiguousLayout_isFromBytes
    (layouts : LayoutTable) (defPath : DefPath) (fk : RigidTy)
    (fks : List RigidTy) (layoutIdx : LayoutIdx)
    (hLayout :
      checkAdtContiguousLayout layouts
        { kind := .adt defPath (fk :: fks), layoutIdx := layoutIdx }
        (fk :: fks) = true) :
    IsFromBytes layouts
      { kind := .adt defPath (fk :: fks), layoutIdx := layoutIdx } := by
  unfold checkAdtContiguousLayout at hLayout
  cases hLookup : LayoutTable.lookup layouts layoutIdx <;>
    simp [hLookup] at hLayout
  case some l =>
    rcases l with ⟨⟨sb⟩, lAlign, lRepr, lFields, lVariants, lUninhabited⟩
    cases lUninhabited <;> cases lVariants <;> cases lFields <;>
      try simp at hLayout
    case false.single.arbitrary variantIdx offs fieldOrder =>
      cases offs with
      | nil => simp [checkAdtFieldsContiguous] at hLayout
      | cons off0 restOffs =>
        cases hContig :
            checkAdtFieldsContiguous 0 (off0 :: restOffs) (fk :: fks) <;>
          simp [hContig] at hLayout
        case some totalOff =>
          subst hLayout
          have ⟨hArgsLen, _⟩ :=
            checkAdtFieldsContiguous_props (off0 :: restOffs) (fk :: fks)
              0 sb hContig
          refine ⟨sb, by simp [rigidTyByteSize, hLookup], ?_⟩
          intro bs hLen hInit
          rcases checkAdtFieldsContiguous_decode layouts bs hInit
            (off0 :: restOffs) (fk :: fks) 0 sb hContig
            (by simp [length] at hLen; omega) with ⟨vals, hVals⟩
          refine ⟨.aggregate variantIdx vals, ?_⟩
          have hBeqBs : Nat.beq (length bs) sb = true := by simp [hLen]
          have hBeqArgs :
              Nat.beq (length (fk :: fks)) (length (off0 :: restOffs)) = true := by
            simp [length, hArgsLen]
          unfold defaultCodecFuel decodeValueFromBytes
          simp [hLookup, hBeqBs, hBeqArgs, hVals]

theorem checkAdtContiguousLayout_isIntoBytes
    (layouts : LayoutTable) (defPath : DefPath) (fk : RigidTy)
    (fks : List RigidTy) (layoutIdx : LayoutIdx)
    (hLayout :
      checkAdtContiguousLayout layouts
        { kind := .adt defPath (fk :: fks), layoutIdx := layoutIdx }
        (fk :: fks) = true) :
    IsIntoBytes layouts
      { kind := .adt defPath (fk :: fks), layoutIdx := layoutIdx } := by
  unfold checkAdtContiguousLayout at hLayout
  cases hLookup : LayoutTable.lookup layouts layoutIdx <;>
    simp [hLookup] at hLayout
  case some l =>
    rcases l with ⟨⟨sb⟩, lAlign, lRepr, lFields, lVariants, lUninhabited⟩
    cases lUninhabited <;> cases lVariants <;> cases lFields <;>
      try simp at hLayout
    case false.single.arbitrary variantIdx offs fieldOrder =>
      cases offs with
      | nil => simp [checkAdtFieldsContiguous] at hLayout
      | cons off0 restOffs =>
        cases hContig :
            checkAdtFieldsContiguous 0 (off0 :: restOffs) (fk :: fks) <;>
          simp [hContig] at hLayout
        case some totalOff =>
          subst hLayout
          have ⟨hArgsLen, _⟩ :=
            checkAdtFieldsContiguous_props (off0 :: restOffs) (fk :: fks)
              0 sb hContig
          refine ⟨sb, by simp [rigidTyByteSize, hLookup], ?_⟩
          intro v bs hEnc
          unfold defaultCodecFuel encodeValueToBytes at hEnc
          simp only [hLookup] at hEnc
          cases v with
          | aggregate varIdx fieldVals =>
            dsimp only at hEnc
            cases hCond :
                Bool.and (Nat.beq varIdx variantIdx)
                  (Nat.beq (length (off0 :: restOffs)) (length fieldVals)) <;>
              rw [hCond] at hEnc
            · nomatch hEnc
            · have hBeqArgs :
                  Nat.beq (length (fk :: fks)) (length (off0 :: restOffs)) = true := by
                simp [length, hArgsLen]
              simp only [hBeqArgs, replicateUninitBytes_eq_replicate] at hEnc
              exact checkAdtFieldsContiguous_encode layouts
                (off0 :: restOffs) (fk :: fks) fieldVals [] 0 sb bs
                hContig rfl rfl (by simpa using hEnc)
          | _ => nomatch hEnc

/--
Decidable certificate checker for `IsFromBytes` accepting all primitive integer
types, `()`, homogeneous integer arrays `[uN; M]` / `[iN; M]`, and contiguous
padding-free single-variant structs `.adt defPath (fk :: fks)`.
-/
def checkFromBytes (layouts : LayoutTable) (ty : Ty) : Bool :=
  if checkBaseFromBytesKind ty.kind then
    true
  else
    match ty.kind with
    | .adt _ (fk :: fks) => checkAdtContiguousLayout layouts ty (fk :: fks)
    | _ => false

abbrev checkPrimitiveFromBytes : LayoutTable → Ty → Bool := checkFromBytes

theorem checkFromBytes_sound
    (layouts : LayoutTable) (ty : Ty)
    (h : checkFromBytes layouts ty = true) :
    IsFromBytes layouts ty := by
  rcases ty with ⟨kind, layoutIdx⟩
  unfold checkFromBytes at h
  split at h
  case isTrue hBase =>
    exact checkBaseFromBytesKind_isFromBytes layouts kind layoutIdx hBase
  case isFalse =>
    cases kind with
    | adt defPath fks =>
      cases fks with
      | nil => nomatch h
      | cons fk rest =>
        exact checkAdtContiguousLayout_isFromBytes
          layouts defPath fk rest layoutIdx h
    | _ => nomatch h

theorem checkPrimitiveFromBytes_sound :
    ∀ layouts ty, checkPrimitiveFromBytes layouts ty = true →
      IsFromBytes layouts ty :=
  checkFromBytes_sound

theorem checkValidForTrait_fromBytes_sound
    (layouts : LayoutTable) (ty : Ty)
    (h : checkFromBytes layouts ty = true) :
    ValidForTrait .fromBytes layouts ty :=
  checkFromBytes_sound layouts ty h

/--
Base `RigidTy` kinds that satisfy `IntoBytes`: every `checkBaseFromBytesKind`
kind plus `bool`, `char`, `[bool; M]`, and `[char; M]`, whose encodings are
always fully initialized even though not every byte pattern is a valid value.
-/
def checkBaseIntoBytesKind : RigidTy → Bool
  | .uint _ | .int _ | .bool | .char | .tuple []
  | .array (.uint _) _ | .array (.int _) _
  | .array .bool _ | .array .char _ => true
  | _ => false

theorem checkBaseFromBytesKind_implies_checkBaseIntoBytesKind
    {k : RigidTy} (h : checkBaseFromBytesKind k = true) :
    checkBaseIntoBytesKind k = true := by
  cases k with
  | uint _ | int _ => rfl
  | tuple ks =>
    cases ks with
    | nil => rfl
    | cons _ _ => nomatch h
  | array elem _ =>
    cases elem with
    | uint _ | int _ => rfl
    | _ => nomatch h
  | _ => nomatch h

private theorem checkBaseIntoBytesKind_encode_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (k : RigidTy) (idx : LayoutIdx)
    (fSz : Nat) (hBase : checkBaseIntoBytesKind k = true)
    (hFSz : rigidTyKindByteSize k = some fSz)
    (v : Value) (bs : List AbstractByte)
    (hEnc :
      encodeValueToBytes (fuel + 2) layouts { kind := k, layoutIdx := idx } v =
        some bs) :
    length bs = fSz ∧ allBytesInitialized bs = true := by
  cases k with
  | uint w =>
    rcases uintWidth_targetBytes w with ⟨sz, hSz, _⟩
    simp [rigidTyKindByteSize, hSz] at hFSz
    subst hFSz
    exact uint_encode_anyFuel (fuel + 1) layouts w idx sz hSz v bs hEnc
  | int w =>
    rcases intWidth_targetBytes w with ⟨sz, hSz, _⟩
    simp [rigidTyKindByteSize, hSz] at hFSz
    subst hFSz
    exact int_encode_anyFuel (fuel + 1) layouts w idx sz hSz v bs hEnc
  | bool =>
    simp [rigidTyKindByteSize] at hFSz
    subst hFSz
    exact bool_encode_anyFuel (fuel + 1) layouts idx v bs hEnc
  | char =>
    simp [rigidTyKindByteSize] at hFSz
    subst hFSz
    exact char_encode_anyFuel (fuel + 1) layouts idx v bs hEnc
  | tuple ks =>
    cases ks with
    | nil =>
      simp [rigidTyKindByteSize] at hFSz
      subst hFSz
      unfold encodeValueToBytes at hEnc
      cases v with
      | unit => injection hEnc with hBs; subst hBs; exact ⟨rfl, rfl⟩
      | aggregate varIdx fs =>
        match varIdx, fs with
        | 0, [] => injection hEnc with hBs; subst hBs; exact ⟨rfl, rfl⟩
        | _ + 1, _ | 0, _ :: _ => nomatch hEnc
      | _ => nomatch hEnc
    | cons _ _ => nomatch hBase
  | array elem n =>
    cases elem with
    | uint w =>
      rcases uintWidth_targetBytes w with ⟨sz, hSz, _⟩
      simp [rigidTyKindByteSize, hSz] at hFSz
      subst hFSz
      exact array_uint_encode_anyFuel fuel layouts w n idx sz hSz v bs hEnc
    | int w =>
      rcases intWidth_targetBytes w with ⟨sz, hSz, _⟩
      simp [rigidTyKindByteSize, hSz] at hFSz
      subst hFSz
      exact array_int_encode_anyFuel fuel layouts w n idx sz hSz v bs hEnc
    | bool =>
      simp [rigidTyKindByteSize] at hFSz
      subst hFSz
      have ⟨hL, hI⟩ := array_bool_encode_anyFuel fuel layouts n idx v bs hEnc
      rw [Nat.one_mul] at hL
      exact ⟨hL, hI⟩
    | char =>
      simp [rigidTyKindByteSize] at hFSz
      subst hFSz
      exact array_char_encode_anyFuel fuel layouts n idx v bs hEnc
    | _ => nomatch hBase
  | _ => nomatch hBase

private theorem checkBaseIntoBytesKind_hasByteSize
    {k : RigidTy} (hBase : checkBaseIntoBytesKind k = true) :
    ∃ sz, rigidTyKindByteSize k = some sz := by
  cases k with
  | uint w =>
    rcases uintWidth_targetBytes w with ⟨sz, hSz, _⟩
    exact ⟨sz, hSz⟩
  | int w =>
    rcases intWidth_targetBytes w with ⟨sz, hSz, _⟩
    exact ⟨sz, hSz⟩
  | bool => exact ⟨1, rfl⟩
  | char => exact ⟨4, rfl⟩
  | tuple ks =>
    cases ks with
    | nil => exact ⟨0, rfl⟩
    | cons _ _ => nomatch hBase
  | array elem n =>
    cases elem with
    | uint w =>
      rcases uintWidth_targetBytes w with ⟨sz, hSz, _⟩
      exact ⟨sz * n, by simp [rigidTyKindByteSize, hSz]⟩
    | int w =>
      rcases intWidth_targetBytes w with ⟨sz, hSz, _⟩
      exact ⟨sz * n, by simp [rigidTyKindByteSize, hSz]⟩
    | bool => exact ⟨1 * n, rfl⟩
    | char => exact ⟨4 * n, rfl⟩
    | _ => nomatch hBase
  | _ => nomatch hBase

theorem checkBaseIntoBytesKind_isIntoBytes
    (layouts : LayoutTable) (k : RigidTy) (idx : LayoutIdx)
    (hBase : checkBaseIntoBytesKind k = true) :
    IsIntoBytes layouts { kind := k, layoutIdx := idx } := by
  rcases checkBaseIntoBytesKind_hasByteSize hBase with ⟨sz, hSz⟩
  refine ⟨sz, by simp [rigidTyByteSize, hSz], ?_⟩
  exact checkBaseIntoBytesKind_encode_anyFuel 14 layouts k idx sz hBase hSz

/--
Checks that `offs` and `fks` are base `IntoBytes` fields placed contiguously
starting at `curOff`, returning the final cumulative offset.
-/
def checkAdtFieldsContiguousIntoBytes
    (curOff : Nat) : List Size → List RigidTy → Option Nat
  | [], [] => some curOff
  | off :: offs, fk :: fks =>
    if checkBaseIntoBytesKind fk && (off.bytes == curOff) then
      match rigidTyKindByteSize fk with
      | none => none
      | some fSz => checkAdtFieldsContiguousIntoBytes (curOff + fSz) offs fks
    else
      none
  | _, _ => none

private theorem checkAdtFieldsContiguousIntoBytes_props :
    ∀ (offs : List Size) (fks : List RigidTy) (curOff totalOff : Nat),
      checkAdtFieldsContiguousIntoBytes curOff offs fks = some totalOff →
      fks.length = offs.length ∧ curOff ≤ totalOff
  | [], [], _, _, h => by
    injection h with hEq; subst hEq; exact ⟨rfl, Nat.le_refl _⟩
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | off :: offs, fk :: fks, curOff, totalOff, h => by
    unfold checkAdtFieldsContiguousIntoBytes at h
    split at h
    · cases hSz : rigidTyKindByteSize fk <;> rw [hSz] at h
      · nomatch h
      case some fSz =>
        have ⟨hLen, hLe⟩ :=
          checkAdtFieldsContiguousIntoBytes_props offs fks (curOff + fSz) totalOff h
        exact ⟨congrArg Nat.succ hLen, by omega⟩
    · nomatch h

theorem checkAdtFieldsContiguous_implies_intoBytes :
    ∀ (offs : List Size) (fks : List RigidTy) (curOff totalOff : Nat),
      checkAdtFieldsContiguous curOff offs fks = some totalOff →
      checkAdtFieldsContiguousIntoBytes curOff offs fks = some totalOff
  | [], [], _, _, h => h
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | off :: offs, fk :: fks, curOff, totalOff, h => by
    unfold checkAdtFieldsContiguous at h
    split at h
    case isTrue hCond =>
      simp only [Bool.and_eq_true] at hCond
      rcases hCond with ⟨hBase, hOff⟩
      have hInto : checkBaseIntoBytesKind fk = true :=
        checkBaseFromBytesKind_implies_checkBaseIntoBytesKind hBase
      unfold checkAdtFieldsContiguousIntoBytes
      simp only [hInto, hOff, Bool.and_self, ↓reduceIte]
      cases hSz : rigidTyKindByteSize fk <;> rw [hSz] at h
      · nomatch h
      case some fSz =>
        exact checkAdtFieldsContiguous_implies_intoBytes offs fks (curOff + fSz) totalOff h
    case isFalse => nomatch h

private theorem checkAdtFieldsContiguousIntoBytes_encode
    (layouts : LayoutTable) :
    ∀ (offs : List Size) (fks : List RigidTy) (vals : List Value)
      (pre : List AbstractByte) (curOff totalOff : Nat)
      (outBs : List AbstractByte),
      checkAdtFieldsContiguousIntoBytes curOff offs fks = some totalOff →
      pre.length = curOff →
      allBytesInitialized pre = true →
      encodeFieldsAtOffsetsWith
        (fun k fv =>
          encodeValueToBytes 15 layouts { kind := k, layoutIdx := 0 } fv)
        (fun fv => encodeUntypedValueToBytes 15 fv)
        offs fks vals
        (pre ++ List.replicate (totalOff - curOff) .uninit) = some outBs →
      length outBs = totalOff ∧ allBytesInitialized outBs = true
  | [], [], [], pre, curOff, totalOff, outBs, hContig, hPreLen, hPreInit, hEnc => by
    injection hContig with hEq; subst hEq
    simp [encodeFieldsAtOffsetsWith] at hEnc
    subst hEnc
    exact ⟨hPreLen, hPreInit⟩
  | [], [], _ :: _, _, _, _, _, _, _, _, hEnc => nomatch hEnc
  | [], _ :: _, _, _, _, _, _, hContig, _, _, _ => nomatch hContig
  | _ :: _, [], _, _, _, _, _, hContig, _, _, _ => nomatch hContig
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, hEnc => nomatch hEnc
  | off :: offs, fk :: fks, v :: vs, pre, curOff, totalOff, outBs,
      hContig, hPreLen, hPreInit, hEnc => by
    unfold checkAdtFieldsContiguousIntoBytes at hContig
    split at hContig
    case isTrue hCond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨hBase, hOff⟩
      cases hFSz : rigidTyKindByteSize fk <;> rw [hFSz] at hContig
      · nomatch hContig
      case some fSz =>
        have ⟨_, hNextLe⟩ :=
          checkAdtFieldsContiguousIntoBytes_props offs fks (curOff + fSz) totalOff hContig
        unfold encodeFieldsAtOffsetsWith at hEnc
        dsimp only at hEnc
        cases hEv :
            encodeValueToBytes 15 layouts { kind := fk, layoutIdx := 0 } v <;>
          rw [hEv] at hEnc
        · simp [hFSz] at hEnc
        case some fBytes =>
          dsimp only at hEnc
          have ⟨hFLen, hFInit⟩ :=
            checkBaseIntoBytesKind_encode_anyFuel 13 layouts fk 0 fSz hBase hFSz
              v fBytes hEv
          have hSub : totalOff - curOff = fBytes.length + (totalOff - (curOff + fSz)) := by
            simp [length] at hFLen; omega
          have hOffPre : off.bytes = pre.length := by omega
          rw [hSub, hOffPre,
              writeAbstractBytesAt_append_replicate pre fBytes
                (totalOff - (curOff + fSz))] at hEnc
          dsimp only at hEnc
          exact checkAdtFieldsContiguousIntoBytes_encode layouts offs fks vs
            (pre ++ fBytes) (curOff + fSz) totalOff outBs hContig
            (by simp [length] at hFLen; simp [hPreLen, hFLen])
            (allBytesInitialized_append hPreInit hFInit)
            hEnc
    case isFalse => nomatch hContig

/--
Checks whether `ty` has a single-variant struct layout whose field offsets
match `fieldKinds` contiguously from byte offset `0` up to `l.size.bytes` and
whose fields all satisfy `checkBaseIntoBytesKind`.
-/
def checkAdtContiguousIntoBytesLayout
    (layouts : LayoutTable) (ty : Ty) (fieldKinds : List RigidTy) : Bool :=
  match LayoutTable.lookup layouts ty.layoutIdx with
  | none => false
  | some l =>
    match l.isUninhabited, l.variants, l.fields with
    | false, .single _, .arbitrary offs _ =>
      match checkAdtFieldsContiguousIntoBytes 0 offs fieldKinds with
      | none => false
      | some totalOff => l.size.bytes == totalOff
    | _, _, _ => false

theorem checkAdtContiguousLayout_implies_intoBytes
    (layouts : LayoutTable) (ty : Ty) (fieldKinds : List RigidTy)
    (h : checkAdtContiguousLayout layouts ty fieldKinds = true) :
    checkAdtContiguousIntoBytesLayout layouts ty fieldKinds = true := by
  unfold checkAdtContiguousLayout at h
  unfold checkAdtContiguousIntoBytesLayout
  cases hLookup : LayoutTable.lookup layouts ty.layoutIdx <;>
    simp [hLookup] at h ⊢
  case some l =>
    rcases l with ⟨⟨sb⟩, lAlign, lRepr, lFields, lVariants, lUninhabited⟩
    cases lUninhabited <;> cases lVariants <;> cases lFields <;>
      try simp at h
    case false.single.arbitrary variantIdx offs fieldOrder =>
      dsimp only at h ⊢
      cases hContig : checkAdtFieldsContiguous 0 offs fieldKinds <;>
        rw [hContig] at h
      · nomatch h
      case some totalOff =>
        rw [checkAdtFieldsContiguous_implies_intoBytes offs fieldKinds 0 totalOff hContig]
        exact h

theorem checkAdtContiguousIntoBytesLayout_isIntoBytes
    (layouts : LayoutTable) (defPath : DefPath) (fk : RigidTy)
    (fks : List RigidTy) (layoutIdx : LayoutIdx)
    (hLayout :
      checkAdtContiguousIntoBytesLayout layouts
        { kind := .adt defPath (fk :: fks), layoutIdx := layoutIdx }
        (fk :: fks) = true) :
    IsIntoBytes layouts
      { kind := .adt defPath (fk :: fks), layoutIdx := layoutIdx } := by
  unfold checkAdtContiguousIntoBytesLayout at hLayout
  cases hLookup : LayoutTable.lookup layouts layoutIdx <;>
    simp [hLookup] at hLayout
  case some l =>
    rcases l with ⟨⟨sb⟩, lAlign, lRepr, lFields, lVariants, lUninhabited⟩
    cases lUninhabited <;> cases lVariants <;> cases lFields <;>
      try simp at hLayout
    case false.single.arbitrary variantIdx offs fieldOrder =>
      cases offs with
      | nil => simp [checkAdtFieldsContiguousIntoBytes] at hLayout
      | cons off0 restOffs =>
        cases hContig :
            checkAdtFieldsContiguousIntoBytes 0 (off0 :: restOffs) (fk :: fks) <;>
          simp [hContig] at hLayout
        case some totalOff =>
          subst hLayout
          have ⟨hArgsLen, _⟩ :=
            checkAdtFieldsContiguousIntoBytes_props (off0 :: restOffs) (fk :: fks)
              0 sb hContig
          refine ⟨sb, by simp [rigidTyByteSize, hLookup], ?_⟩
          intro v bs hEnc
          unfold defaultCodecFuel encodeValueToBytes at hEnc
          simp only [hLookup] at hEnc
          cases v with
          | aggregate varIdx fieldVals =>
            dsimp only at hEnc
            cases hCond :
                Bool.and (Nat.beq varIdx variantIdx)
                  (Nat.beq (length (off0 :: restOffs)) (length fieldVals)) <;>
              rw [hCond] at hEnc
            · nomatch hEnc
            · have hBeqArgs :
                  Nat.beq (length (fk :: fks)) (length (off0 :: restOffs)) = true := by
                simp [length, hArgsLen]
              simp only [hBeqArgs, replicateUninitBytes_eq_replicate] at hEnc
              exact checkAdtFieldsContiguousIntoBytes_encode layouts
                (off0 :: restOffs) (fk :: fks) fieldVals [] 0 sb bs
                hContig rfl rfl (by simpa using hEnc)
          | _ => nomatch hEnc

/--
Decidable certificate checker for `IsIntoBytes` accepting all primitive integer
types, `bool`, `char`, `()`, homogeneous arrays `[uN; M]` / `[iN; M]` /
`[bool; M]` / `[char; M]`, and contiguous padding-free single-variant structs
`.adt defPath (fk :: fks)` whose fields satisfy `checkBaseIntoBytesKind`. It
accepts every type accepted by `checkFromBytes`
(`checkFromBytes_implies_checkIntoBytes`), and strictly more
(`checkIntoBytes_strictly_extends_checkFromBytes`).
-/
def checkIntoBytes (layouts : LayoutTable) (ty : Ty) : Bool :=
  if checkBaseIntoBytesKind ty.kind then
    true
  else
    match ty.kind with
    | .adt _ (fk :: fks) => checkAdtContiguousIntoBytesLayout layouts ty (fk :: fks)
    | _ => false

abbrev checkPrimitiveIntoBytes : LayoutTable → Ty → Bool := checkIntoBytes

theorem checkIntoBytes_sound
    (layouts : LayoutTable) (ty : Ty)
    (h : checkIntoBytes layouts ty = true) :
    IsIntoBytes layouts ty := by
  rcases ty with ⟨kind, layoutIdx⟩
  unfold checkIntoBytes at h
  split at h
  case isTrue hBase =>
    exact checkBaseIntoBytesKind_isIntoBytes layouts kind layoutIdx hBase
  case isFalse =>
    cases kind with
    | adt defPath fks =>
      cases fks with
      | nil => nomatch h
      | cons fk rest =>
        exact checkAdtContiguousIntoBytesLayout_isIntoBytes
          layouts defPath fk rest layoutIdx h
    | _ => nomatch h

theorem checkPrimitiveIntoBytes_sound :
    ∀ layouts ty, checkPrimitiveIntoBytes layouts ty = true →
      IsIntoBytes layouts ty :=
  checkIntoBytes_sound

theorem checkValidForTrait_intoBytes_sound
    (layouts : LayoutTable) (ty : Ty)
    (h : checkIntoBytes layouts ty = true) :
    ValidForTrait .intoBytes layouts ty :=
  checkIntoBytes_sound layouts ty h

theorem checkFromBytes_implies_checkIntoBytes
    (layouts : LayoutTable) (ty : Ty)
    (h : checkFromBytes layouts ty = true) :
    checkIntoBytes layouts ty = true := by
  rcases ty with ⟨kind, layoutIdx⟩
  unfold checkFromBytes at h
  unfold checkIntoBytes
  split at h
  case isTrue hBase =>
    have hInto := checkBaseFromBytesKind_implies_checkBaseIntoBytesKind hBase
    simp [hInto]
  case isFalse =>
    split
    case isTrue => rfl
    case isFalse =>
      cases kind with
      | adt defPath fks =>
        cases fks with
        | nil => nomatch h
        | cons fk rest =>
          exact checkAdtContiguousLayout_implies_intoBytes
            layouts { kind := .adt defPath (fk :: rest), layoutIdx := layoutIdx }
            (fk :: rest) h
      | _ => nomatch h

theorem checkFromBytes_implies_isIntoBytes
    (layouts : LayoutTable) (ty : Ty)
    (h : checkFromBytes layouts ty = true) :
    IsIntoBytes layouts ty :=
  checkIntoBytes_sound layouts ty (checkFromBytes_implies_checkIntoBytes layouts ty h)

/--
The strengthened `checkIntoBytes` strictly extends `checkFromBytes`: it accepts
`bool`, `char`, `[bool; n]`, and `[char; n]`, which `checkFromBytes` still
rejects (matching `bool_not_isFromBytes` and `char_not_isFromBytes`).
-/
theorem checkIntoBytes_strictly_extends_checkFromBytes
    (layouts : LayoutTable) (idx : LayoutIdx) (n : Nat) :
    (checkIntoBytes layouts { kind := .bool, layoutIdx := idx } = true ∧
      checkFromBytes layouts { kind := .bool, layoutIdx := idx } = false) ∧
    (checkIntoBytes layouts { kind := .char, layoutIdx := idx } = true ∧
      checkFromBytes layouts { kind := .char, layoutIdx := idx } = false) ∧
    (checkIntoBytes layouts { kind := .array .bool n, layoutIdx := idx } = true ∧
      checkFromBytes layouts { kind := .array .bool n, layoutIdx := idx } = false) ∧
    (checkIntoBytes layouts { kind := .array .char n, layoutIdx := idx } = true ∧
      checkFromBytes layouts { kind := .array .char n, layoutIdx := idx } = false) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/--
Struct-level strictness of the strengthened `checkIntoBytes`: on a contiguous
padding-free `struct { a: u8, b: bool }` layout (fields at offsets `0` and `1`,
size `2`), `checkIntoBytes` accepts the struct, so it satisfies `IsIntoBytes`,
while `checkFromBytes` rejects it because of the `bool` field.
-/
theorem checkIntoBytes_struct_u8_bool_strict
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩, ⟨1⟩] memoryOrder)
    (hSz : l.size.bytes = 2) :
    checkIntoBytes layouts { kind := .adt defPath [.uint .u8, .bool], layoutIdx := idx } = true ∧
    checkFromBytes layouts { kind := .adt defPath [.uint .u8, .bool], layoutIdx := idx } = false ∧
    IsIntoBytes layouts { kind := .adt defPath [.uint .u8, .bool], layoutIdx := idx } := by
  have hInto :
      checkIntoBytes layouts { kind := .adt defPath [.uint .u8, .bool], layoutIdx := idx } =
        true := by
    rcases l with ⟨⟨sb⟩, lAlign, lRepr, lFields, lVariants, lUninhabited, lFieldLayouts⟩
    dsimp only at hInhab hVar hFields hSz
    subst hInhab hVar hFields hSz
    unfold checkIntoBytes checkAdtContiguousIntoBytesLayout
    dsimp only
    rw [hLookup]
    rfl
  have hFrom :
      checkFromBytes layouts { kind := .adt defPath [.uint .u8, .bool], layoutIdx := idx } =
        false := by
    rcases l with ⟨⟨sb⟩, lAlign, lRepr, lFields, lVariants, lUninhabited, lFieldLayouts⟩
    dsimp only at hInhab hVar hFields hSz
    subst hInhab hVar hFields hSz
    unfold checkFromBytes checkAdtContiguousLayout
    dsimp only
    rw [hLookup]
    rfl
  exact ⟨hInto, hFrom, checkIntoBytes_sound layouts _ hInto⟩

/-! ## 6. `ScalarLayout.validRange` & `wrappingRangeContains` Bridges -/

/-- Every little-endian byte sequence's bit pattern is strictly below `scalarModulus (length bs)`. -/
theorem decodeLittleEndianBits_lt_scalarModulus :
    ∀ (bs : List AbstractByte) (bits : Nat),
      decodeLittleEndianBits bs = some bits →
      bits < scalarModulus (length bs)
  | [], bits, h => by
    injection h with hBits
    subst hBits
    exact Nat.zero_lt_one
  | .uninit :: _, _, h => nomatch h
  | .init b _ :: rest, bits, h => by
    unfold decodeLittleEndianBits at h
    cases hRest : decodeLittleEndianBits rest <;> rw [hRest] at h
    · nomatch h
    case some highBits =>
      injection h with hBits
      have hHigh := decodeLittleEndianBits_lt_scalarModulus rest highBits hRest
      have hLow : b.toBitVec.toNat < 256 := b.toBitVec.isLt
      subst hBits
      change b.toBitVec.toNat + 256 * highBits < 256 * scalarModulus (length rest)
      have hStep : 256 * (highBits + 1) ≤ 256 * scalarModulus (length rest) :=
        Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt hHigh)
      have hAdd : b.toBitVec.toNat + 256 * highBits < 256 + 256 * highBits :=
        Nat.add_lt_add_right hLow (256 * highBits)
      have hDist : 256 + 256 * highBits = 256 * (highBits + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      exact Nat.lt_of_lt_of_le (hDist ▸ hAdd) hStep

/-- Every little-endian byte sequence decodes to a bit pattern strictly below `scalarModulus (length bs)`. -/
theorem decodeLittleEndianBytes_lt_scalarModulus
    (bs : List AbstractByte) (bits : Nat) (prov : Option (Nat × Nat))
    (h : decodeLittleEndianBytes bs = some (bits, prov)) :
    bits < scalarModulus (length bs) := by
  unfold decodeLittleEndianBytes at h
  cases hBits : decodeLittleEndianBits bs with
  | none => rw [hBits] at h; nomatch h
  | some b =>
    rw [hBits] at h
    injection h with hPair
    injection hPair with hEq _
    subst hEq
    exact decodeLittleEndianBits_lt_scalarModulus bs b hBits

/-- Any `ScalarVal` decoded via `decodeScalarBytes` has `sv.sizeBytes = length bs` and `sv.bits < scalarModulus (length bs)`. -/
theorem decodeScalarBytes_bits_lt
    (bs : List AbstractByte) (signed : Bool)
    (sv : ScalarVal) (prov : Option (Nat × Nat))
    (h : decodeScalarBytes bs signed = some (sv, prov)) :
    sv.sizeBytes = length bs ∧ sv.bits < scalarModulus (length bs) := by
  unfold decodeScalarBytes at h
  dsimp only at h
  cases hZero : Nat.beq (length bs) 0 <;> rw [hZero] at h
  · cases hLE : decodeLittleEndianBytes bs <;> rw [hLE] at h
    · nomatch h
    case some bp =>
      rcases bp with ⟨bits, p⟩
      injection h with hPair
      injection hPair with hSv _
      subst hSv
      exact ⟨rfl, decodeLittleEndianBytes_lt_scalarModulus bs bits p hLE⟩
  · nomatch h

private theorem decodeLittleEndianBits_zeroInitBytes :
    ∀ n : Nat, decodeLittleEndianBits (zeroInitBytes n) = some 0
  | 0 => rfl
  | k + 1 => by
    unfold zeroInitBytes decodeLittleEndianBits
    rw [decodeLittleEndianBits_zeroInitBytes k]
    rfl

private theorem abstractBytesCoherentPtrProv?_zeroInitBytes :
    ∀ n : Nat, abstractBytesCoherentPtrProv? (zeroInitBytes n) = none
  | 0 => rfl
  | _ + 1 => rfl

@[simp]
theorem decodeLittleEndianBytes_zeroInitBytes (n : Nat) :
    decodeLittleEndianBytes (zeroInitBytes n) = some (0, none) := by
  unfold decodeLittleEndianBytes
  rw [decodeLittleEndianBits_zeroInitBytes n, abstractBytesCoherentPtrProv?_zeroInitBytes n]

theorem decodeScalarBytes_zeroInitBytes
    (sz : Nat) (signed : Bool) (hNz : Nat.beq sz 0 = false) :
    decodeScalarBytes (zeroInitBytes sz) signed = some (⟨0, sz⟩, none) := by
  unfold decodeScalarBytes
  dsimp only
  rw [length_zeroInitBytes sz, hNz, decodeLittleEndianBytes_zeroInitBytes sz]

private theorem decodeLittleEndianBits_encodePlain_of_lt :
    ∀ (n bits : Nat), bits < scalarModulus n →
      decodeLittleEndianBits (encodePlainLittleEndianBytes bits n) = some bits
  | 0, bits, h => by
    have h0 : bits = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    subst h0; rfl
  | n + 1, bits, h => by
    have hDiv : bits / 256 < scalarModulus n := by
      change bits < 256 * scalarModulus n at h
      exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ 255)).mpr (Nat.mul_comm 256 (scalarModulus n) ▸ h)
    have hRest := decodeLittleEndianBits_encodePlain_of_lt n (bits / 256) hDiv
    have hLow : (UInt8.ofNat bits).toBitVec.toNat = bits % 256 := by
      simp [UInt8.ofNat, BitVec.ofNat]
    unfold encodePlainLittleEndianBytes decodeLittleEndianBits
    rw [show Nat.div bits 256 = bits / 256 from rfl, hRest]
    dsimp only
    rw [hLow]
    exact congrArg some (Nat.mod_add_div bits 256)

private theorem decodeLittleEndianBits_encodePtrBytesAux_of_lt
    (a t orig ptrBytes : Nat) :
    ∀ (n bits idx : Nat), bits < scalarModulus n →
      decodeLittleEndianBits (encodePtrBytesAux a t orig ptrBytes bits idx n) = some bits
  | 0, bits, _, h => by
    have h0 : bits = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    subst h0; rfl
  | n + 1, bits, idx, h => by
    have hDiv : bits / 256 < scalarModulus n := by
      change bits < 256 * scalarModulus n at h
      exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ 255)).mpr (Nat.mul_comm 256 (scalarModulus n) ▸ h)
    have hRest := decodeLittleEndianBits_encodePtrBytesAux_of_lt a t orig ptrBytes n (bits / 256) (idx + 1) hDiv
    have hLow : (UInt8.ofNat bits).toBitVec.toNat = bits % 256 := by
      simp [UInt8.ofNat, BitVec.ofNat]
    unfold encodePtrBytesAux decodeLittleEndianBits
    rw [show Nat.div bits 256 = bits / 256 from rfl, show Nat.add idx 1 = idx + 1 from rfl, hRest]
    dsimp only
    rw [hLow]
    exact congrArg some (Nat.mod_add_div bits 256)

private theorem abstractBytesCoherentPtrProvAux_encodePtrBytesAux_bv
    (a t orig ptrBytes : Nat) :
    ∀ (k bits idx : Nat), idx + k = ptrBytes →
      abstractBytesCoherentPtrProvAux a t orig ptrBytes idx
        (encodePtrBytesAux a t orig ptrBytes bits idx k) = true
  | 0, _, idx, h => by
    have hEq : idx = ptrBytes := by simpa using h
    subst hEq
    simp [abstractBytesCoherentPtrProvAux]
  | k + 1, bits, idx, h => by
    have hNext : (idx + 1) + k = ptrBytes := by
      rw [Nat.add_right_comm, Nat.add_assoc]; exact h
    simp only [abstractBytesCoherentPtrProvAux, Nat.beq_refl, Bool.and_self]
    exact abstractBytesCoherentPtrProvAux_encodePtrBytesAux_bv a t orig ptrBytes k (bits / 256) (idx + 1) hNext

private theorem abstractBytesCoherentPtrProv?_encodePtrBytes_bv
    (a t bits n : Nat) :
    abstractBytesCoherentPtrProv? (encodePtrBytes bits (n + 1) a t) =
      some { allocId := a, tag := t, byteIdx := 0,
             origOffset := normPtrByteOffset (n + 1) bits, ptrBytes := n + 1 } := by
  have hPos : Nat.blt 0 (n + 1) = true := Nat.blt_eq.mpr (Nat.succ_pos n)
  have hSum : 1 + n = n + 1 := Nat.add_comm 1 n
  have hAux := abstractBytesCoherentPtrProvAux_encodePtrBytesAux_bv a t
    (normPtrByteOffset (n + 1) bits) (n + 1) n (bits / 256) 1 hSum
  unfold encodePtrBytes
  dsimp only [encodePtrBytesAux]
  unfold abstractBytesCoherentPtrProv?
  dsimp only
  rw [hPos, show Nat.div bits 256 = bits / 256 from rfl, hAux]
  rfl

/-- Little-endian round trip: decoding `encodeLittleEndianBytes bits (n + 1) prov`
recovers `bits` and `prov` whenever `bits < scalarModulus (n + 1)`. -/
theorem decodeLittleEndianBytes_encodeLittleEndianBytes_of_lt
    (prov : Option (Nat × Nat))
    (n bits : Nat) (h : bits < scalarModulus (n + 1)) :
    decodeLittleEndianBytes (encodeLittleEndianBytes bits (n + 1) prov) = some (bits, prov) := by
  cases prov with
  | none =>
    unfold decodeLittleEndianBytes encodeLittleEndianBytes
    rw [decodeLittleEndianBits_encodePlain_of_lt (n + 1) bits h]
  | some p =>
    rcases p with ⟨a, t⟩
    unfold decodeLittleEndianBytes encodeLittleEndianBytes
    rw [decodeLittleEndianBits_encodePtrBytesAux_of_lt a t (normPtrByteOffset (n + 1) bits) (n + 1)
          (n + 1) bits 0 h,
        abstractBytesCoherentPtrProv?_encodePtrBytes_bv a t bits n]

/-- Scalar round trip: `decodeScalarBytes` on `encodeLittleEndianBytes bits sz prov`
returns `⟨bits, sz⟩` with provenance `prov` whenever `0 < sz` and
`bits < scalarModulus sz`. -/
theorem decodeScalarBytes_encodeLittleEndianBytes_of_lt
    (sz bits : Nat) (prov : Option (Nat × Nat)) (signed : Bool)
    (hSz : 0 < sz) (hBits : bits < scalarModulus sz) :
    decodeScalarBytes (encodeLittleEndianBytes bits sz prov) signed =
      some (⟨bits, sz⟩, prov) := by
  obtain ⟨n, rfl⟩ : ∃ n, sz = n + 1 := ⟨sz - 1, by omega⟩
  unfold decodeScalarBytes
  rw [length_encodeLittleEndianBytes prov (n + 1) bits,
    decodeLittleEndianBytes_encodeLittleEndianBytes_of_lt prov n bits hBits]
  rfl

/-- Non-wrapping `WrappingRange` characterization (`lo ≤ hi`). -/
theorem wrappingRangeContains_nonwrapping_iff
    {lo hi v : Nat} (hLe : lo ≤ hi) :
    wrappingRangeContains ⟨lo, hi⟩ v = true ↔ (lo ≤ v ∧ v ≤ hi) := by
  unfold wrappingRangeContains
  have hBle : Nat.ble lo hi = true := Nat.ble_eq_true_of_le hLe
  rw [hBle]
  simp only [Bool.and_eq_true, Nat.ble_eq]

/-- Non-wrapping `WrappingRange` rejection characterization (`lo ≤ hi`). -/
theorem wrappingRangeContains_nonwrapping_eq_false_iff
    {lo hi v : Nat} (hLe : lo ≤ hi) :
    wrappingRangeContains ⟨lo, hi⟩ v = false ↔ (v < lo ∨ hi < v) := by
  rw [← Bool.not_eq_true, wrappingRangeContains_nonwrapping_iff hLe]
  omega

/-- Contiguous `0..=maxTag` enum discriminant range characterization. -/
theorem wrappingRangeContains_zero_max_iff (maxTag v : Nat) :
    wrappingRangeContains ⟨0, maxTag⟩ v = true ↔ v ≤ maxTag := by
  rw [wrappingRangeContains_nonwrapping_iff (Nat.zero_le maxTag)]
  omega

/-- Full scalar range `0..=scalarModulus sz - 1` characterization. -/
theorem wrappingRangeContains_fullRange_iff (sz v : Nat) :
    wrappingRangeContains ⟨0, scalarModulus sz - 1⟩ v = true ↔
      v < scalarModulus sz := by
  have hPos : 0 < scalarModulus sz := Anneal.Scalars.scalarModulus_pos sz
  rw [wrappingRangeContains_zero_max_iff]
  omega

theorem wrappingRangeContains_fullRange_of_lt
    {sz v : Nat} (hLt : v < scalarModulus sz) :
    wrappingRangeContains ⟨0, scalarModulus sz - 1⟩ v = true :=
  (wrappingRangeContains_fullRange_iff sz v).mpr hLt

/-- `NonZero*` niche range `1..=scalarModulus sz - 1` characterization (`1 ≤ sz`). -/
theorem wrappingRangeContains_nonZeroRange_iff
    {sz : Nat} (hSz : 0 < sz) (v : Nat) :
    wrappingRangeContains ⟨1, scalarModulus sz - 1⟩ v = true ↔
      (0 < v ∧ v < scalarModulus sz) := by
  have hMod : 256 ≤ scalarModulus sz := by
    cases sz with
    | zero => omega
    | succ k =>
      have hk : 0 < scalarModulus k := Anneal.Scalars.scalarModulus_pos k
      change 256 ≤ 256 * scalarModulus k
      omega
  rw [wrappingRangeContains_nonwrapping_iff (by omega)]
  omega

/-- `NonZero*` niche range rejects `0` for every positive byte width `0 < sz`. -/
theorem wrappingRangeContains_nonZeroRange_zero
    {sz : Nat} (hSz : 0 < sz) :
    wrappingRangeContains ⟨1, scalarModulus sz - 1⟩ 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro hTrue
  have ⟨hPos, _⟩ := (wrappingRangeContains_nonZeroRange_iff hSz 0).mp hTrue
  omega

/-- Closed-form reduction of `decodeScalarLayoutBytes` for an initialized integer scalar layout. -/
theorem decodeScalarLayoutBytes_initialized_int_eq
    (bitsWidth : Nat) (signed : Bool) (validRange : WrappingRange)
    (sz : Nat) (bs : List AbstractByte)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some sz)
    (ptrBytes : Nat := 8) :
    decodeScalarLayoutBytes (.initialized (.int bitsWidth signed) validRange) bs ptrBytes =
      match Nat.beq (length bs) sz with
      | false => none
      | true =>
        match decodeScalarBytes bs false with
        | none => none
        | some (sv, _) =>
          match wrappingRangeContains validRange sv.bits with
          | false => none
          | true => some (.scalar sv) := by
  unfold decodeScalarLayoutBytes scalarLayoutByteWidth
  dsimp only
  have hW : primitiveKindByteWidth (.int bitsWidth signed) ptrBytes = some sz := hWidth
  rw [hW]
  rfl

/-- Exact characterization of when `decodeScalarLayoutBytes (.initialized pk validRange) bs ptrBytes` succeeds. -/
theorem decodeScalarLayoutBytes_initialized_some_iff
    (pk : PrimitiveKind) (validRange : WrappingRange)
    (sz : Nat) (bs : List AbstractByte)
    (ptrBytes : Nat := 8)
    (hWidth : primitiveKindByteWidth pk ptrBytes = some sz) :
    (∃ v, decodeScalarLayoutBytes (.initialized pk validRange) bs ptrBytes = some v) ↔
      (length bs = sz ∧
       ∃ sv prov,
         decodeScalarBytes bs false = some (sv, prov) ∧
         wrappingRangeContains validRange sv.bits = true) := by
  unfold decodeScalarLayoutBytes scalarLayoutByteWidth
  dsimp only
  rw [hWidth]
  dsimp only
  cases hLen : Nat.beq (length bs) sz
  · simp only [reduceCtorEq, exists_false, false_iff]
    rintro ⟨hEq, _⟩
    have : Nat.beq (length bs) sz = true := Nat.beq_eq.mpr hEq
    rw [hLen] at this
    nomatch this
  · have hLenEq : length bs = sz := Nat.eq_of_beq_eq_true hLen
    simp only [hLenEq, true_and]
    cases hSc : decodeScalarBytes bs false
    · simp
    case some pair =>
      rcases pair with ⟨sv, prov⟩
      dsimp only
      cases hRange : wrappingRangeContains validRange sv.bits
      · constructor
        · rintro ⟨v, hv⟩; nomatch hv
        · rintro ⟨sv', prov', hEq, hR⟩
          injection hEq with hPair
          injection hPair with hSv _
          subst hSv
          rw [hRange] at hR
          nomatch hR
      · constructor
        · intro _
          exact ⟨sv, prov, rfl, hRange⟩
        · intro _
          cases pk with
          | pointer _ =>
            dsimp only
            cases abstractBytesCoherentPtrProv? bs with
            | none => exact ⟨_, rfl⟩
            | some frag =>
              dsimp only
              cases Nat.beq frag.ptrBytes sz <;> exact ⟨_, rfl⟩
          | int _ _ => exact ⟨_, rfl⟩
          | float _ => exact ⟨_, rfl⟩

/-- Any initialized scalar layout whose `validRange` contains `[0, scalarModulus sz)` decodes all initialized `sz`-byte sequences. -/
theorem decodeScalarLayoutBytes_initialized_fullRange_of_allBytesInitialized
    (pk : PrimitiveKind) (validRange : WrappingRange) (sz : Nat)
    (ptrBytes : Nat := 8)
    (hWidth : primitiveKindByteWidth pk ptrBytes = some sz)
    (hNz : Nat.beq sz 0 = false)
    (hFull : ∀ b, b < scalarModulus sz → wrappingRangeContains validRange b = true)
    (bs : List AbstractByte)
    (hLen : length bs = sz)
    (hInit : allBytesInitialized bs = true) :
    ∃ v, decodeScalarLayoutBytes (.initialized pk validRange) bs ptrBytes = some v := by
  rcases decodeScalarBytes_of_allBytesInitialized bs false (hLen ▸ hNz) hInit
    with ⟨sv, prov, hSc⟩
  have ⟨_, hLt⟩ := decodeScalarBytes_bits_lt bs false sv prov hSc
  rw [hLen] at hLt
  exact (decodeScalarLayoutBytes_initialized_some_iff pk validRange sz bs ptrBytes hWidth).mpr
    ⟨hLen, sv, prov, hSc, hFull sv.bits hLt⟩

/-- Zero-byte decoding characterization for `ScalarLayout.initialized`. -/
theorem decodeScalarLayoutBytes_initialized_zeroInitBytes_iff
    (pk : PrimitiveKind) (validRange : WrappingRange) (sz : Nat)
    (ptrBytes : Nat := 8)
    (hWidth : primitiveKindByteWidth pk ptrBytes = some sz)
    (hNz : Nat.beq sz 0 = false) :
    (∃ v, decodeScalarLayoutBytes (.initialized pk validRange) (zeroInitBytes sz) ptrBytes = some v) ↔
      wrappingRangeContains validRange 0 = true := by
  rw [decodeScalarLayoutBytes_initialized_some_iff pk validRange sz (zeroInitBytes sz) ptrBytes hWidth]
  rw [length_zeroInitBytes sz, decodeScalarBytes_zeroInitBytes sz false hNz]
  constructor
  · rintro ⟨_, sv, prov, hEq, hRange⟩
    injection hEq with hPair
    injection hPair with hSv _
    subst hSv
    exact hRange
  · intro hRange
    exact ⟨rfl, ⟨0, sz⟩, none, rfl, hRange⟩

/--
Candidate-validation characterization of `decodeScalarLayoutBytes
(.initialized pk validRange)` for any `PrimitiveKind` of byte width `sz`: the
encoding of a bit pattern `bits < scalarModulus sz` (carrying any byte
provenance `prov`) is accepted exactly when
`wrappingRangeContains validRange bits = true`.
-/
theorem decodeScalarLayoutBytes_initialized_encode_some_iff
    (pk : PrimitiveKind) (validRange : WrappingRange) (sz bits : Nat)
    (prov : Option (Nat × Nat))
    (hWidth : primitiveKindByteWidth pk = some sz)
    (hNz : Nat.beq sz 0 = false)
    (hBits : bits < scalarModulus sz) :
    (∃ v, decodeScalarLayoutBytes (.initialized pk validRange)
        (encodeLittleEndianBytes bits sz prov) = some v) ↔
      wrappingRangeContains validRange bits = true := by
  have hPos : 0 < sz := by
    cases sz with
    | zero => nomatch hNz
    | succ k => exact Nat.succ_pos k
  rw [decodeScalarLayoutBytes_initialized_some_iff pk validRange sz _ 8 hWidth,
    length_encodeLittleEndianBytes prov sz bits,
    decodeScalarBytes_encodeLittleEndianBytes_of_lt sz bits prov false hPos hBits]
  constructor
  · rintro ⟨_, sv, p, hEq, hRange⟩
    injection hEq with hPair
    injection hPair with hSv _
    subst hSv
    exact hRange
  · intro hRange
    exact ⟨rfl, ⟨bits, sz⟩, prov, rfl, hRange⟩

/--
Exact decoding equation for an initialized integer scalar layout on an encoded
candidate bit pattern `bits < scalarModulus sz`: the result is
`.scalar ⟨bits, sz⟩` when `wrappingRangeContains validRange bits = true` and
`none` otherwise.
-/
theorem decodeScalarLayoutBytes_initialized_int_encode_eq
    (bitsWidth : Nat) (signed : Bool) (validRange : WrappingRange) (sz bits : Nat)
    (prov : Option (Nat × Nat))
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some sz)
    (hNz : Nat.beq sz 0 = false)
    (hBits : bits < scalarModulus sz) :
    decodeScalarLayoutBytes (.initialized (.int bitsWidth signed) validRange)
        (encodeLittleEndianBytes bits sz prov) =
      match wrappingRangeContains validRange bits with
      | true => some (.scalar ⟨bits, sz⟩)
      | false => none := by
  have hPos : 0 < sz := by
    cases sz with
    | zero => nomatch hNz
    | succ k => exact Nat.succ_pos k
  have hBeq : Nat.beq (length (encodeLittleEndianBytes bits sz prov)) sz = true := by
    rw [length_encodeLittleEndianBytes prov sz bits]
    exact Nat.beq_refl sz
  rw [decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange sz _ hWidth, hBeq]
  dsimp only
  rw [decodeScalarBytes_encodeLittleEndianBytes_of_lt sz bits prov false hPos hBits]
  dsimp only
  cases wrappingRangeContains validRange bits <;> rfl

/--
For any inhabited, non-zero-sized single-variant `.primitive` ADT whose backend
representation is `.scalar s0`, `decodeValueFromBytes` reduces directly to
`decodeScalarLayoutBytes s0` whenever `scalarLayoutByteWidth s0 = some l.size.bytes`.
-/
theorem decodeValueFromBytes_adt_primitive_scalarLayout
    (fuel : Nat) (layouts : LayoutTable) (defPath : DefPath)
    (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (s0 : ScalarLayout)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr : l.backendRepr = .scalar s0)
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : scalarLayoutByteWidth s0 (layoutPointerBytes layouts) = some l.size.bytes)
    (bs : List AbstractByte) :
    decodeValueFromBytes (fuel + 1) layouts { kind := .adt defPath args, layoutIdx := idx } bs =
      decodeScalarLayoutBytes s0 bs (layoutPointerBytes layouts) := by
  unfold decodeValueFromBytes
  simp only [hLookup, hInhab, Bool.false_or, hVar, hFields, hNz, hRepr]
  unfold decodeScalarLayoutBytes
  rw [hWidth]
  cases hBeq : Nat.beq (length bs) l.size.bytes <;> simp [hBeq]

/--
Exact decodability characterization (`try_transmute` completeness) for an
inhabited single-variant `.primitive` ADT with `ScalarLayout.initialized pk
validRange`: `decodeValueFromBytes` accepts `bs` if and only if `bs` has the
layout size, all of its bytes are initialized (so `decodeScalarBytes`
succeeds), and the decoded bit pattern lies in `validRange`.
-/
theorem adt_primitive_scalarLayout_decode_some_iff
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (pk : PrimitiveKind) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr : l.backendRepr = .scalar (.initialized pk validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth pk (layoutPointerBytes layouts) = some l.size.bytes)
    (bs : List AbstractByte) :
    (∃ v, decodeValueFromBytes defaultCodecFuel layouts
        { kind := .adt defPath args, layoutIdx := idx } bs = some v) ↔
      (length bs = l.size.bytes ∧
       ∃ sv prov,
         decodeScalarBytes bs false = some (sv, prov) ∧
         wrappingRangeContains validRange sv.bits = true) := by
  rw [show defaultCodecFuel = 15 + 1 from rfl,
    decodeValueFromBytes_adt_primitive_scalarLayout 15 layouts defPath args idx l variantIdx
      (.initialized pk validRange) hLookup hInhab hVar hFields hRepr hNz hWidth bs]
  exact decodeScalarLayoutBytes_initialized_some_iff pk validRange l.size.bytes bs
    (layoutPointerBytes layouts) hWidth

/--
Candidate-validation form of `adt_primitive_scalarLayout_decode_some_iff` for an
integer scalar layout: the encoding of any bit pattern
`bits < scalarModulus l.size.bytes` (carrying any byte provenance `prov`)
decodes to `.scalar ⟨bits, l.size.bytes⟩` when
`wrappingRangeContains validRange bits = true`, and is rejected otherwise.
-/
theorem adt_primitive_scalarLayout_decode_encode_eq
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth : Nat) (signed : Bool) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr : l.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (bits : Nat) (prov : Option (Nat × Nat))
    (hBits : bits < scalarModulus l.size.bytes) :
    decodeValueFromBytes defaultCodecFuel layouts
        { kind := .adt defPath args, layoutIdx := idx }
        (encodeLittleEndianBytes bits l.size.bytes prov) =
      match wrappingRangeContains validRange bits with
      | true => some (.scalar ⟨bits, l.size.bytes⟩)
      | false => none := by
  rw [show defaultCodecFuel = 15 + 1 from rfl,
    decodeValueFromBytes_adt_primitive_scalarLayout 15 layouts defPath args idx l variantIdx
      (.initialized (.int bitsWidth signed) validRange) hLookup hInhab hVar hFields hRepr hNz
      hWidth _]
  exact decodeScalarLayoutBytes_initialized_int_encode_eq bitsWidth signed validRange
    l.size.bytes bits prov hWidth hNz hBits

/--
A single-variant `.primitive` ADT with `ScalarLayout.initialized pk validRange`
satisfies `IsFromBytes` whenever `validRange` covers all bit patterns `< scalarModulus l.size.bytes`.
-/
theorem adt_primitive_scalarLayout_isFromBytes_of_fullRange
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (pk : PrimitiveKind) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr : l.backendRepr = .scalar (.initialized pk validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth pk (layoutPointerBytes layouts) = some l.size.bytes)
    (hFull : ∀ b, b < scalarModulus l.size.bytes → wrappingRangeContains validRange b = true) :
    IsFromBytes layouts { kind := .adt defPath args, layoutIdx := idx } := by
  refine ⟨l.size.bytes, by simp [rigidTyByteSize, hLookup], ?_⟩
  intro bs hLen hInit
  rw [show defaultCodecFuel = 15 + 1 from rfl,
      decodeValueFromBytes_adt_primitive_scalarLayout 15 layouts defPath args idx l variantIdx
        (.initialized pk validRange) hLookup hInhab hVar hFields hRepr hNz hWidth bs]
  exact decodeScalarLayoutBytes_initialized_fullRange_of_allBytesInitialized
    pk validRange l.size.bytes (layoutPointerBytes layouts) hWidth hNz hFull bs hLen hInit

/--
A single-variant `.primitive` ADT with full-range `validRange = ⟨0, scalarModulus l.size.bytes - 1⟩`
satisfies `IsFromBytes`.
-/
theorem adt_primitive_scalarLayout_isFromBytes
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (pk : PrimitiveKind)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr : l.backendRepr = .scalar (.initialized pk ⟨0, scalarModulus l.size.bytes - 1⟩))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth pk (layoutPointerBytes layouts) = some l.size.bytes) :
    IsFromBytes layouts { kind := .adt defPath args, layoutIdx := idx } :=
  adt_primitive_scalarLayout_isFromBytes_of_fullRange
    layouts defPath args idx l variantIdx pk ⟨0, scalarModulus l.size.bytes - 1⟩
    hLookup hInhab hVar hFields hRepr hNz hWidth
    (fun _ hLt => wrappingRangeContains_fullRange_of_lt hLt)

/--
Exact `IsFromBytes` characterization for a single-variant `.primitive` ADT with
`ScalarLayout.initialized pk validRange`: it satisfies `IsFromBytes` if and only
if `validRange` contains every bit pattern below `scalarModulus l.size.bytes`.
-/
theorem adt_primitive_scalarLayout_isFromBytes_iff
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (pk : PrimitiveKind) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr : l.backendRepr = .scalar (.initialized pk validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth pk (layoutPointerBytes layouts) = some l.size.bytes) :
    IsFromBytes layouts { kind := .adt defPath args, layoutIdx := idx } ↔
      ∀ b, b < scalarModulus l.size.bytes → wrappingRangeContains validRange b = true := by
  constructor
  · rintro ⟨sz, hSz, hDec⟩ b hB
    have hSzEq : sz = l.size.bytes := by
      have h : rigidTyByteSize layouts { kind := .adt defPath args, layoutIdx := idx } =
          some l.size.bytes := by
        simp [rigidTyByteSize, hLookup]
      rw [h] at hSz
      exact (Option.some.inj hSz).symm
    rw [hSzEq] at hDec
    rcases hDec (encodeLittleEndianBytes b l.size.bytes none)
      (length_encodeLittleEndianBytes none l.size.bytes b)
      (allBytesInitialized_encodeLittleEndianBytes none l.size.bytes b) with ⟨v, hv⟩
    have hDecIff := (adt_primitive_scalarLayout_decode_some_iff layouts defPath args idx l
      variantIdx pk validRange hLookup hInhab hVar hFields hRepr hNz hWidth
      (encodeLittleEndianBytes b l.size.bytes none)).mp ⟨v, hv⟩
    rcases hDecIff with ⟨_, sv, prov, hSc, hRange⟩
    have hPos : 0 < l.size.bytes := by
      cases h : l.size.bytes with
      | zero => rw [h] at hNz; nomatch hNz
      | succ k => exact Nat.succ_pos k
    rw [decodeScalarBytes_encodeLittleEndianBytes_of_lt l.size.bytes b none false hPos hB] at hSc
    injection hSc with hPair
    injection hPair with hSv _
    subst hSv
    exact hRange
  · intro hFull
    exact adt_primitive_scalarLayout_isFromBytes_of_fullRange layouts defPath args idx l
      variantIdx pk validRange hLookup hInhab hVar hFields hRepr hNz hWidth hFull

/--
Exact `IsFromZeros` characterization for a single-variant `.primitive` ADT with
`ScalarLayout.initialized pk validRange`: it satisfies `IsFromZeros` iff
`wrappingRangeContains validRange 0 = true`.
-/
theorem adt_primitive_scalarLayout_isFromZeros_iff
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (pk : PrimitiveKind) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr : l.backendRepr = .scalar (.initialized pk validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth pk (layoutPointerBytes layouts) = some l.size.bytes) :
    IsFromZeros layouts { kind := .adt defPath args, layoutIdx := idx } ↔
      wrappingRangeContains validRange 0 = true := by
  have hSz : rigidTyByteSize layouts { kind := .adt defPath args, layoutIdx := idx } =
      some l.size.bytes := by
    simp [rigidTyByteSize, hLookup]
  have hRed := decodeValueFromBytes_adt_primitive_scalarLayout 15 layouts defPath args idx
    l variantIdx (.initialized pk validRange) hLookup hInhab hVar hFields hRepr hNz hWidth
    (zeroInitBytes l.size.bytes)
  rw [← decodeScalarLayoutBytes_initialized_zeroInitBytes_iff pk validRange l.size.bytes
    (layoutPointerBytes layouts) hWidth hNz]
  constructor
  · rintro ⟨sz, v, hSzEq, hDec⟩
    rw [hSz] at hSzEq
    injection hSzEq with hEq
    subst hEq
    rw [show defaultCodecFuel = 15 + 1 from rfl, hRed] at hDec
    exact ⟨v, hDec⟩
  · rintro ⟨v, hDec⟩
    refine ⟨l.size.bytes, v, hSz, ?_⟩
    rw [show defaultCodecFuel = 15 + 1 from rfl, hRed]
    exact hDec

theorem adt_primitive_scalarLayout_isFromZeros
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (pk : PrimitiveKind) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr : l.backendRepr = .scalar (.initialized pk validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth pk (layoutPointerBytes layouts) = some l.size.bytes)
    (hZero : wrappingRangeContains validRange 0 = true) :
    IsFromZeros layouts { kind := .adt defPath args, layoutIdx := idx } :=
  (adt_primitive_scalarLayout_isFromZeros_iff layouts defPath args idx l variantIdx pk validRange
    hLookup hInhab hVar hFields hRepr hNz hWidth).mpr hZero

theorem adt_primitive_scalarLayout_not_isFromZeros
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (pk : PrimitiveKind) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr : l.backendRepr = .scalar (.initialized pk validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth pk (layoutPointerBytes layouts) = some l.size.bytes)
    (hNoZero : wrappingRangeContains validRange 0 = false) :
    ¬ IsFromZeros layouts { kind := .adt defPath args, layoutIdx := idx } := by
  intro hFZ
  have hTrue := (adt_primitive_scalarLayout_isFromZeros_iff layouts defPath args idx l variantIdx
    pk validRange hLookup hInhab hVar hFields hRepr hNz hWidth).mp hFZ
  rw [hNoZero] at hTrue
  nomatch hTrue

/--
`IsTryFromBytes` bridge for a single-variant `.primitive` ADT with
`ScalarLayout.initialized (.int bitsWidth signed) validRange`: every decoded value is
a `.scalar sv` of width `l.size.bytes` whose bit pattern satisfies
`wrappingRangeContains validRange sv.bits = true`.
-/
theorem adt_primitive_scalarLayout_isTryFromBytes
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth : Nat) (signed : Bool) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr : l.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes) :
    IsTryFromBytes layouts { kind := .adt defPath args, layoutIdx := idx }
      (fun v =>
        ∃ sv : ScalarVal,
          v = .scalar sv ∧
          sv.sizeBytes = l.size.bytes ∧
          sv.bits < scalarModulus l.size.bytes ∧
          wrappingRangeContains validRange sv.bits = true) := by
  refine ⟨l.size.bytes, by simp [rigidTyByteSize, hLookup], ?_⟩
  intro bs v hDec
  rw [show defaultCodecFuel = 15 + 1 from rfl,
      decodeValueFromBytes_adt_primitive_scalarLayout 15 layouts defPath args idx l variantIdx
        (.initialized (.int bitsWidth signed) validRange) hLookup hInhab hVar hFields hRepr hNz hWidth bs,
      decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange l.size.bytes bs hWidth] at hDec
  cases hLen : Nat.beq (length bs) l.size.bytes <;> rw [hLen] at hDec
  · nomatch hDec
  · dsimp only at hDec
    cases hSc : decodeScalarBytes bs false <;> rw [hSc] at hDec
    · nomatch hDec
    case some pair =>
      rcases pair with ⟨sv, prov⟩
      dsimp only at hDec
      cases hRange : wrappingRangeContains validRange sv.bits <;> rw [hRange] at hDec
      · nomatch hDec
      · injection hDec with hV
        have hBsLen : length bs = l.size.bytes := Nat.eq_of_beq_eq_true hLen
        have ⟨hSvSz, hSvLt⟩ := decodeScalarBytes_bits_lt bs false sv prov hSc
        rw [hBsLen] at hSvSz hSvLt
        exact ⟨sv, hV.symm, hSvSz, hSvLt, hRange⟩

/--
Concrete `IsTryFromBytes` helper for a contiguous `#[repr(Int)]` enum or bounded
scalar ADT with `validRange = ⟨lo, hi⟩` (`lo ≤ hi`).
-/
theorem adt_primitive_range_isTryFromBytes
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth lo hi : Nat) (signed : Bool)
    (hLe : lo ≤ hi)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr : l.backendRepr = .scalar (.initialized (.int bitsWidth signed) ⟨lo, hi⟩))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes) :
    IsTryFromBytes layouts { kind := .adt defPath args, layoutIdx := idx }
      (fun v =>
        ∃ sv : ScalarVal,
          v = .scalar sv ∧
          sv.sizeBytes = l.size.bytes ∧
          lo ≤ sv.bits ∧ sv.bits ≤ hi) := by
  rcases adt_primitive_scalarLayout_isTryFromBytes layouts defPath args idx l variantIdx
    bitsWidth signed ⟨lo, hi⟩ hLookup hInhab hVar hFields hRepr hNz hWidth with ⟨sz, hSz, hTry⟩
  refine ⟨sz, hSz, fun bs v hDec => ?_⟩
  rcases hTry bs v hDec with ⟨sv, rfl, hSvSz, _, hRange⟩
  have ⟨hLo, hHi⟩ := (wrappingRangeContains_nonwrapping_iff hLe).mp hRange
  exact ⟨sv, rfl, hSvSz, hLo, hHi⟩

/--
Concrete `IsTryFromBytes` helper for a `#[repr(u8)]` / contiguous `0..=maxTag`
enum tag layout.
-/
theorem adt_primitive_enumTag_isTryFromBytes
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth maxTag : Nat) (signed : Bool)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr : l.backendRepr = .scalar (.initialized (.int bitsWidth signed) ⟨0, maxTag⟩))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes) :
    IsTryFromBytes layouts { kind := .adt defPath args, layoutIdx := idx }
      (fun v =>
        ∃ sv : ScalarVal,
          v = .scalar sv ∧
          sv.sizeBytes = l.size.bytes ∧
          sv.bits ≤ maxTag) := by
  rcases adt_primitive_range_isTryFromBytes layouts defPath args idx l variantIdx
    bitsWidth 0 maxTag signed (Nat.zero_le maxTag) hLookup hInhab hVar hFields hRepr hNz hWidth
    with ⟨sz, hSz, hTry⟩
  refine ⟨sz, hSz, fun bs v hDec => ?_⟩
  rcases hTry bs v hDec with ⟨sv, rfl, hSvSz, _, hHi⟩
  exact ⟨sv, rfl, hSvSz, hHi⟩

/--
Every contiguous `0..=maxTag` enum tag layout satisfies `IsFromZeros` (`0` is a
valid discriminant).
-/
theorem adt_primitive_enumTag_isFromZeros
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (pk : PrimitiveKind) (maxTag : Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr : l.backendRepr = .scalar (.initialized pk ⟨0, maxTag⟩))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth pk (layoutPointerBytes layouts) = some l.size.bytes) :
    IsFromZeros layouts { kind := .adt defPath args, layoutIdx := idx } :=
  adt_primitive_scalarLayout_isFromZeros layouts defPath args idx l variantIdx pk ⟨0, maxTag⟩
    hLookup hInhab hVar hFields hRepr hNz hWidth
    ((wrappingRangeContains_zero_max_iff maxTag 0).mpr (Nat.zero_le maxTag))

/--
Concrete `IsTryFromBytes` helper for `NonZero*` scalar niche layouts
(`validRange = ⟨1, scalarModulus l.size.bytes - 1⟩`): every decoded value is a
non-zero scalar (`0 < sv.bits < scalarModulus l.size.bytes`).
-/
theorem adt_primitive_nonZero_isTryFromBytes
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth : Nat) (signed : Bool)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr :
      l.backendRepr =
        .scalar (.initialized (.int bitsWidth signed) ⟨1, scalarModulus l.size.bytes - 1⟩))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes) :
    IsTryFromBytes layouts { kind := .adt defPath args, layoutIdx := idx }
      (fun v =>
        ∃ sv : ScalarVal,
          v = .scalar sv ∧
          sv.sizeBytes = l.size.bytes ∧
          0 < sv.bits ∧
          sv.bits < scalarModulus l.size.bytes) := by
  have hPos : 0 < l.size.bytes := by
    cases h : l.size.bytes with
    | zero => rw [h] at hNz; nomatch hNz
    | succ k => exact Nat.succ_pos k
  rcases adt_primitive_scalarLayout_isTryFromBytes layouts defPath args idx l variantIdx
    bitsWidth signed ⟨1, scalarModulus l.size.bytes - 1⟩
    hLookup hInhab hVar hFields hRepr hNz hWidth with ⟨sz, hSz, hTry⟩
  refine ⟨sz, hSz, fun bs v hDec => ?_⟩
  rcases hTry bs v hDec with ⟨sv, rfl, hSvSz, _, hRange⟩
  have ⟨hGt, hLt⟩ := (wrappingRangeContains_nonZeroRange_iff hPos sv.bits).mp hRange
  exact ⟨sv, rfl, hSvSz, hGt, hLt⟩

/--
Every `NonZero*` scalar niche layout (`validRange = ⟨1, scalarModulus l.size.bytes - 1⟩`)
rejects all-zero bytes (`¬ IsFromZeros`).
-/
theorem adt_primitive_nonZero_not_isFromZeros
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (pk : PrimitiveKind)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hRepr :
      l.backendRepr =
        .scalar (.initialized pk ⟨1, scalarModulus l.size.bytes - 1⟩))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth pk (layoutPointerBytes layouts) = some l.size.bytes) :
    ¬ IsFromZeros layouts { kind := .adt defPath args, layoutIdx := idx } := by
  have hPos : 0 < l.size.bytes := by
    cases h : l.size.bytes with
    | zero => rw [h] at hNz; nomatch hNz
    | succ k => exact Nat.succ_pos k
  exact adt_primitive_scalarLayout_not_isFromZeros layouts defPath args idx l variantIdx
    pk ⟨1, scalarModulus l.size.bytes - 1⟩ hLookup hInhab hVar hFields hRepr hNz hWidth
    (wrappingRangeContains_nonZeroRange_zero hPos)

/-! ### 6.4 Single-Field Scalar-Wrapper Newtype ADTs (`FieldsShape.arbitrary [⟨0⟩]`) & Multi-Variant Fieldless Enums (`VariantsShape.multiple`)

Which decoding path applies. For a single-variant `.adt defPath args` with
`FieldsShape.arbitrary offsets`, `decodeValueFromBytes` first decodes the fields
at the type arguments `args` when `args` has the same length as `offsets`, then
at the recorded per-field layouts `l.fieldLayouts` when those have the same
length, and only otherwise falls back to the backend scalar representation
`l.backendRepr`. Only that last path enforces a scalar niche recorded in
`l.backendRepr`. The `adt_newtype_*` theorems below assume it (`args = []` and
`l.fieldLayouts = []`). A monomorphized generic wrapper such as `NonZero<u32>`
(`args = [u32]`) takes the type-argument path, where the niche is **not**
enforced (`adt_generic_nonZero_typeArg_path_niche_unenforced`). The
field-layout path does not read the wrapper's `l.backendRepr` either: it decodes
each field at its own recorded layout. So it enforces exactly the niches recorded
on those field layouts (`adt_fieldLayout_path_inner_primitive_scalarLayout_decode_encode_eq`)
and ignores a niche recorded only on the wrapper
(`adt_fieldLayout_path_outer_niche_unenforced`).

The `.multiple` codec resolves tag bit patterns through
`resolveEnumVariantIdxByTag l.variantDiscriminants` and encodes variants through
`resolveEnumDiscriminantForVariant`: when `l.variantDiscriminants` is populated,
it maps between variant indices `0..n-1` and explicit `#[repr(Int)]` machine
discriminants (`adt_multiple_enum_explicit_discriminant_roundtrip`,
`adt_multiple_enum_explicit_discriminant_agreement`), and when empty (`.nil`), it
falls back to direct `0..n-1` variant indices.
-/

@[simp]
theorem sliceAbstractBytes_zero_full
    (bs : List AbstractByte) (sz : Nat)
    (hLen : length bs = sz) :
    sliceAbstractBytes bs 0 sz = some bs := by
  unfold sliceAbstractBytes
  have hBle : Nat.ble (Nat.add 0 sz) (length bs) = true := by
    change Nat.ble (0 + sz) (length bs) = true
    rw [Nat.zero_add, hLen]
    exact Nat.ble_eq_true_of_le (Nat.le_refl sz)
  rw [hBle]
  dsimp only
  rw [dropAbstractBytes_eq_drop, List.drop_zero, takeAbstractBytes_eq_take]
  have hBsLen : bs.length = sz := hLen
  rw [← hBsLen, List.take_length]

/--
Unfolding lemma for `decodeValueFromBytes` on an inhabited single-variant
single-field scalar-wrapper newtype `.adt defPath []` (`l.fields = .arbitrary [⟨0⟩] memoryOrder`,
`l.fieldLayouts = []`, `l.backendRepr = .scalar sl`, `scalarLayoutByteWidth sl = some l.size.bytes`):
with no type arguments and no recorded field layouts, decoding reaches the
backend scalar path and enforces `sl`. This is the shape of a scalar-niche
wrapper such as `core::num::NonZero*` when its layout entry records no per-field
layouts; see the section note for the type-argument path, which does not
enforce the niche.
-/
theorem decodeValueFromBytes_adt_newtype_scalarLayout
    (fuel : Nat) (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (memoryOrder : List Nat) (sl : ScalarLayout)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hRepr : l.backendRepr = .scalar sl)
    (hWidth : scalarLayoutByteWidth sl (layoutPointerBytes layouts) = some l.size.bytes)
    (bs : List AbstractByte) :
    decodeValueFromBytes (fuel + 1) layouts { kind := .adt defPath [], layoutIdx := idx } bs =
      match Nat.beq (length bs) l.size.bytes with
      | false => none
      | true =>
        match decodeScalarLayoutBytes sl bs (layoutPointerBytes layouts) with
        | some v0 => some (.aggregate variantIdx [v0])
        | none => none := by
  unfold decodeValueFromBytes
  dsimp only
  rw [hLookup]
  dsimp only
  rw [hInhab]
  cases hLen : Nat.beq (length bs) l.size.bytes
  · rfl
  · dsimp only [Bool.not, Bool.or]
    rw [hVar, hFields, hNoFieldLayouts, hRepr]
    dsimp only
    have hBeqNil : Nat.beq (length ([] : List RigidTy)) (length ([{ bytes := 0 }] : List Size)) = false := rfl
    have hBeqFl : Nat.beq (length ([] : List Nat)) (length ([{ bytes := 0 }] : List Size)) = false := rfl
    rw [hBeqNil, hBeqFl]
    dsimp only
    rw [hWidth]
    dsimp only
    have hBsLen : length bs = l.size.bytes := Nat.eq_of_beq_eq_true hLen
    rw [sliceAbstractBytes_zero_full bs l.size.bytes hBsLen]
    rfl

/--
Exact evaluation of `decodeValueFromBytes` on `encodeLittleEndianBytes bits l.size.bytes prov`
for a single-field scalar-wrapper newtype `.adt defPath []` with
`ScalarLayout.initialized (.int bitsWidth signed) validRange`.
-/
theorem adt_newtype_scalarLayout_decode_encode_eq
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth : Nat) (memoryOrder : List Nat)
    (signed : Bool) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hRepr : l.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (bits : Nat) (prov : Option (Nat × Nat))
    (hBits : bits < scalarModulus l.size.bytes) :
    decodeValueFromBytes defaultCodecFuel layouts
        { kind := .adt defPath [], layoutIdx := idx }
        (encodeLittleEndianBytes bits l.size.bytes prov) =
      match wrappingRangeContains validRange bits with
      | true => some (.aggregate variantIdx [.scalar ⟨bits, l.size.bytes⟩])
      | false => none := by
  have hPos : 0 < l.size.bytes := by
    cases h : l.size.bytes with
    | zero => rw [h] at hNz; nomatch hNz
    | succ k => exact Nat.succ_pos k
  have hBeqLen :
      Nat.beq (length (encodeLittleEndianBytes bits l.size.bytes prov)) l.size.bytes = true := by
    rw [length_encodeLittleEndianBytes]
    exact Nat.beq_refl _
  rw [show defaultCodecFuel = 15 + 1 from rfl,
      decodeValueFromBytes_adt_newtype_scalarLayout 15 layouts defPath idx l variantIdx
        memoryOrder (.initialized (.int bitsWidth signed) validRange)
        hLookup hInhab hVar hFields hNoFieldLayouts hRepr hWidth,
      hBeqLen]
  dsimp only
  rw [decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange l.size.bytes _ hWidth,
      hBeqLen]
  dsimp only
  rw [decodeScalarBytes_encodeLittleEndianBytes_of_lt l.size.bytes bits prov false hPos hBits]
  dsimp only
  cases wrappingRangeContains validRange bits <;> rfl

/--
A single-field scalar-wrapper newtype `.adt defPath []` with
`ScalarLayout.initialized (.int bitsWidth signed) validRange` satisfies `IsFromBytes`
whenever `validRange` covers all bit patterns `< scalarModulus l.size.bytes`.
-/
theorem adt_newtype_scalarLayout_isFromBytes_of_fullRange
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth : Nat) (memoryOrder : List Nat)
    (signed : Bool) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hRepr : l.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (hAllValid : ∀ bits < scalarModulus l.size.bytes, wrappingRangeContains validRange bits = true) :
    IsFromBytes layouts { kind := .adt defPath [], layoutIdx := idx } := by
  refine ⟨l.size.bytes, by simp [rigidTyByteSize, hLookup], ?_⟩
  intro bs hLen hInit
  have hBeqLen : Nat.beq (length bs) l.size.bytes = true := by
    rw [hLen]; exact Nat.beq_refl _
  rcases decodeScalarBytes_of_allBytesInitialized bs false (hLen ▸ hNz) hInit with
    ⟨sv, prov, hDec⟩
  have ⟨_, hBitsLt⟩ := decodeScalarBytes_bits_lt bs false sv prov hDec
  rw [hLen] at hBitsLt
  have hValid : wrappingRangeContains validRange sv.bits = true :=
    hAllValid sv.bits hBitsLt
  refine ⟨.aggregate variantIdx [.scalar sv], ?_⟩
  rw [show defaultCodecFuel = 15 + 1 from rfl,
      decodeValueFromBytes_adt_newtype_scalarLayout 15 layouts defPath idx l variantIdx
        memoryOrder (.initialized (.int bitsWidth signed) validRange)
        hLookup hInhab hVar hFields hNoFieldLayouts hRepr hWidth,
      hBeqLen]
  dsimp only
  rw [decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange l.size.bytes bs hWidth]
  simp [hBeqLen, hDec, hValid]

/--
Conversely, if any bit pattern `bits < scalarModulus l.size.bytes` falls outside
`validRange`, then a single-field scalar-wrapper newtype `.adt defPath []` does NOT
satisfy `IsFromBytes`.
-/
theorem adt_newtype_scalarLayout_not_isFromBytes_of_invalidBit
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth : Nat) (memoryOrder : List Nat)
    (signed : Bool) (validRange : WrappingRange) (bits : Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hRepr : l.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (hBits : bits < scalarModulus l.size.bytes)
    (hInvalid : wrappingRangeContains validRange bits = false) :
    ¬ IsFromBytes layouts { kind := .adt defPath [], layoutIdx := idx } := by
  rintro ⟨sz, hSz, hDecAll⟩
  simp [rigidTyByteSize, hLookup] at hSz
  subst hSz
  let bs := encodeLittleEndianBytes bits l.size.bytes none
  rcases hDecAll bs (length_encodeLittleEndianBytes none l.size.bytes bits)
    (allBytesInitialized_encodeLittleEndianBytes none l.size.bytes bits) with ⟨v, hDec⟩
  rw [adt_newtype_scalarLayout_decode_encode_eq layouts defPath idx l variantIdx
      bitsWidth memoryOrder signed validRange hLookup hInhab hVar hFields hNoFieldLayouts
      hRepr hNz hWidth bits none hBits, hInvalid] at hDec
  nomatch hDec

/--
Exact bidirectional characterization of `IsFromBytes` for single-field scalar-wrapper
newtype ADTs (`FieldsShape.arbitrary [⟨0⟩]`): `IsFromBytes` holds if and only if
`wrappingRangeContains validRange bits = true` for every `bits < scalarModulus l.size.bytes`.
-/
theorem adt_newtype_scalarLayout_isFromBytes_iff_allInRange
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth : Nat) (memoryOrder : List Nat)
    (signed : Bool) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hRepr : l.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes) :
    IsFromBytes layouts { kind := .adt defPath [], layoutIdx := idx } ↔
      (∀ bits < scalarModulus l.size.bytes, wrappingRangeContains validRange bits = true) := by
  constructor
  · intro hFrom bits hBits
    cases hValid : wrappingRangeContains validRange bits
    · exfalso
      exact adt_newtype_scalarLayout_not_isFromBytes_of_invalidBit
        layouts defPath idx l variantIdx bitsWidth memoryOrder signed validRange bits
        hLookup hInhab hVar hFields hNoFieldLayouts hRepr hNz hWidth hBits hValid hFrom
    · rfl
  · exact adt_newtype_scalarLayout_isFromBytes_of_fullRange
      layouts defPath idx l variantIdx bitsWidth memoryOrder signed validRange
      hLookup hInhab hVar hFields hNoFieldLayouts hRepr hNz hWidth

/--
A single-field scalar-wrapper newtype `.adt defPath []` with
`ScalarLayout.initialized (.int bitsWidth signed) validRange` satisfies `IsFromZeros`
whenever `0` lies in `validRange`.
-/
theorem adt_newtype_scalarLayout_isFromZeros_of_zeroInRange
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth : Nat) (memoryOrder : List Nat)
    (signed : Bool) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hRepr : l.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (hZeroValid : wrappingRangeContains validRange 0 = true) :
    IsFromZeros layouts { kind := .adt defPath [], layoutIdx := idx } := by
  refine ⟨l.size.bytes, .aggregate variantIdx [.scalar ⟨0, l.size.bytes⟩],
    by simp [rigidTyByteSize, hLookup], ?_⟩
  have hBeqLen : Nat.beq (length (zeroInitBytes l.size.bytes)) l.size.bytes = true := by
    rw [length_zeroInitBytes]; exact Nat.beq_refl _
  rw [show defaultCodecFuel = 15 + 1 from rfl,
      decodeValueFromBytes_adt_newtype_scalarLayout 15 layouts defPath idx l variantIdx
        memoryOrder (.initialized (.int bitsWidth signed) validRange)
        hLookup hInhab hVar hFields hNoFieldLayouts hRepr hWidth,
      hBeqLen]
  dsimp only
  rw [decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange l.size.bytes
        (zeroInitBytes l.size.bytes) hWidth,
      hBeqLen]
  dsimp only
  rw [decodeScalarBytes_zeroInitBytes l.size.bytes false hNz]
  dsimp only
  rw [hZeroValid]

/--
A single-field scalar-wrapper newtype `.adt defPath []` with
`ScalarLayout.initialized pk validRange` does NOT satisfy `IsFromZeros` whenever
`wrappingRangeContains validRange 0 = false`.
-/
theorem adt_newtype_scalarLayout_not_isFromZeros
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (memoryOrder : List Nat)
    (pk : PrimitiveKind) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hRepr : l.backendRepr = .scalar (.initialized pk validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth pk (layoutPointerBytes layouts) = some l.size.bytes)
    (hZeroInvalid : wrappingRangeContains validRange 0 = false) :
    ¬ IsFromZeros layouts { kind := .adt defPath [], layoutIdx := idx } := by
  rintro ⟨sz, v, hSz, hDec⟩
  simp [rigidTyByteSize, hLookup] at hSz
  subst hSz
  have hBeqLen : Nat.beq (length (zeroInitBytes l.size.bytes)) l.size.bytes = true := by
    rw [length_zeroInitBytes]; exact Nat.beq_refl _
  rw [show defaultCodecFuel = 15 + 1 from rfl,
      decodeValueFromBytes_adt_newtype_scalarLayout 15 layouts defPath idx l variantIdx
        memoryOrder (.initialized pk validRange)
        hLookup hInhab hVar hFields hNoFieldLayouts hRepr hWidth,
      hBeqLen] at hDec
  dsimp only at hDec
  unfold decodeScalarLayoutBytes scalarLayoutByteWidth at hDec
  dsimp only at hDec
  rw [hWidth] at hDec
  dsimp only at hDec
  rw [hBeqLen] at hDec
  dsimp only at hDec
  rw [decodeScalarBytes_zeroInitBytes l.size.bytes false hNz] at hDec
  dsimp only at hDec
  rw [hZeroInvalid] at hDec
  nomatch hDec

/--
Exact bidirectional characterization of `IsFromZeros` for single-field scalar-wrapper
newtype ADTs (`FieldsShape.arbitrary [⟨0⟩]`): `IsFromZeros` holds iff `0` lies in `validRange`.
-/
theorem adt_newtype_scalarLayout_isFromZeros_iff
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth : Nat) (memoryOrder : List Nat)
    (signed : Bool) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hRepr : l.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes) :
    IsFromZeros layouts { kind := .adt defPath [], layoutIdx := idx } ↔
      wrappingRangeContains validRange 0 = true := by
  constructor
  · intro hFz
    cases hZ : wrappingRangeContains validRange 0
    · exfalso
      exact adt_newtype_scalarLayout_not_isFromZeros layouts defPath idx l variantIdx
        memoryOrder (.int bitsWidth signed) validRange
        hLookup hInhab hVar hFields hNoFieldLayouts hRepr hNz hWidth hZ hFz
    · rfl
  · exact adt_newtype_scalarLayout_isFromZeros_of_zeroInRange
      layouts defPath idx l variantIdx bitsWidth memoryOrder signed validRange
      hLookup hInhab hVar hFields hNoFieldLayouts hRepr hNz hWidth

/--
`IsTryFromBytes` characterization for single-field scalar-wrapper newtype ADTs
(`FieldsShape.arbitrary [⟨0⟩]`): every decoded value has the form
`.aggregate variantIdx [.scalar sv]` with `sv.sizeBytes = l.size.bytes`,
`sv.bits < scalarModulus l.size.bytes`, and `wrappingRangeContains validRange sv.bits = true`.
-/
theorem adt_newtype_scalarLayout_isTryFromBytes
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth : Nat) (memoryOrder : List Nat)
    (signed : Bool) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hRepr : l.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes) :
    IsTryFromBytes layouts { kind := .adt defPath [], layoutIdx := idx }
      (fun v =>
        ∃ sv : ScalarVal,
          v = .aggregate variantIdx [.scalar sv] ∧
          sv.sizeBytes = l.size.bytes ∧
          sv.bits < scalarModulus l.size.bytes ∧
          wrappingRangeContains validRange sv.bits = true) := by
  refine ⟨l.size.bytes, by simp [rigidTyByteSize, hLookup], ?_⟩
  intro bs v hDec
  rw [show defaultCodecFuel = 15 + 1 from rfl,
      decodeValueFromBytes_adt_newtype_scalarLayout 15 layouts defPath idx l variantIdx
        memoryOrder (.initialized (.int bitsWidth signed) validRange)
        hLookup hInhab hVar hFields hNoFieldLayouts hRepr hWidth] at hDec
  cases hLen : Nat.beq (length bs) l.size.bytes <;> rw [hLen] at hDec
  · nomatch hDec
  · dsimp only at hDec
    rw [decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange l.size.bytes bs hWidth,
        hLen] at hDec
    dsimp only at hDec
    cases hSc : decodeScalarBytes bs false <;> rw [hSc] at hDec
    · nomatch hDec
    case some pair =>
      rcases pair with ⟨sv, prov⟩
      dsimp only at hDec
      cases hRange : wrappingRangeContains validRange sv.bits <;> rw [hRange] at hDec
      · nomatch hDec
      · injection hDec with hV
        have hBsLen : length bs = l.size.bytes := Nat.eq_of_beq_eq_true hLen
        have ⟨hSvSz, hSvLt⟩ := decodeScalarBytes_bits_lt bs false sv prov hSc
        rw [hBsLen] at hSvSz hSvLt
        exact ⟨sv, hV.symm, hSvSz, hSvLt, hRange⟩

/--
Concrete `IsTryFromBytes` theorem for `NonZero*`-style single-field newtype layouts
(`FieldsShape.arbitrary [⟨0⟩] memoryOrder`, `validRange = ⟨1, scalarModulus l.size.bytes - 1⟩`)
decoded on the backend scalar path (`.adt defPath []`, `l.fieldLayouts = []`):
every decoded value is `.aggregate variantIdx [.scalar sv]` with `0 < sv.bits < scalarModulus l.size.bytes`.
-/
theorem adt_newtype_nonZero_isTryFromBytes
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth : Nat) (memoryOrder : List Nat) (signed : Bool)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hRepr :
      l.backendRepr =
        .scalar (.initialized (.int bitsWidth signed) ⟨1, scalarModulus l.size.bytes - 1⟩))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes) :
    IsTryFromBytes layouts { kind := .adt defPath [], layoutIdx := idx }
      (fun v =>
        ∃ sv : ScalarVal,
          v = .aggregate variantIdx [.scalar sv] ∧
          sv.sizeBytes = l.size.bytes ∧
          0 < sv.bits ∧
          sv.bits < scalarModulus l.size.bytes) := by
  have hPos : 0 < l.size.bytes := by
    cases h : l.size.bytes with
    | zero => rw [h] at hNz; nomatch hNz
    | succ k => exact Nat.succ_pos k
  rcases adt_newtype_scalarLayout_isTryFromBytes layouts defPath idx l variantIdx
    bitsWidth memoryOrder signed ⟨1, scalarModulus l.size.bytes - 1⟩
    hLookup hInhab hVar hFields hNoFieldLayouts hRepr hWidth with ⟨sz, hSz, hTry⟩
  refine ⟨sz, hSz, fun bs v hDec => ?_⟩
  rcases hTry bs v hDec with ⟨sv, rfl, hSvSz, _, hRange⟩
  have ⟨hGt, hLt⟩ := (wrappingRangeContains_nonZeroRange_iff hPos sv.bits).mp hRange
  exact ⟨sv, rfl, hSvSz, hGt, hLt⟩

/--
Every `NonZero*` single-field newtype layout (`FieldsShape.arbitrary [⟨0⟩] memoryOrder`,
`validRange = ⟨1, scalarModulus l.size.bytes - 1⟩`) rejects all-zero bytes (`¬ IsFromZeros`).
-/
theorem adt_newtype_nonZero_not_isFromZeros
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (memoryOrder : List Nat) (pk : PrimitiveKind)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hRepr :
      l.backendRepr =
        .scalar (.initialized pk ⟨1, scalarModulus l.size.bytes - 1⟩))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth pk (layoutPointerBytes layouts) = some l.size.bytes) :
    ¬ IsFromZeros layouts { kind := .adt defPath [], layoutIdx := idx } := by
  have hPos : 0 < l.size.bytes := by
    cases h : l.size.bytes with
    | zero => rw [h] at hNz; nomatch hNz
    | succ k => exact Nat.succ_pos k
  exact adt_newtype_scalarLayout_not_isFromZeros layouts defPath idx l variantIdx
    memoryOrder pk ⟨1, scalarModulus l.size.bytes - 1⟩
    hLookup hInhab hVar hFields hNoFieldLayouts hRepr hNz hWidth
    (wrappingRangeContains_nonZeroRange_zero hPos)

/--
General unfolding lemma for `decodeValueFromBytes` on an inhabited multi-variant enum
`.adt defPath args` (`l.variants = .multiple tagLayout 0 variantShapes`,
`l.fields = .arbitrary [⟨0⟩] memoryOrder`, `scalarLayoutByteWidth tagLayout = some l.size.bytes`),
resolving the decoded tag bits via `resolveEnumVariantIdxByTag l.variantDiscriminants`.
-/
theorem blt_length_of_get?_some {α : Type} :
    ∀ (xs : List α) (i : Nat) (x : α),
      get? xs i = some x → Nat.blt i (length xs) = true
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, x, h => blt_length_of_get?_some xs i x h

theorem allVariantShapesFieldless_get? :
    ∀ (vs : List FieldsShape) (i : Nat),
      allVariantShapesFieldless vs = true →
      Nat.blt i (length vs) = true →
      ∃ vm, get? vs i = some (.arbitrary [] vm)
  | [], _, _, hLt => by cases hLt
  | shape :: rest, i, hAll, hLt => by
    cases shape with
    | arbitrary offs vm =>
      cases offs with
      | nil =>
        cases i with
        | zero => exact ⟨vm, rfl⟩
        | succ i' => exact allVariantShapesFieldless_get? rest i' hAll hLt
      | cons _ _ => cases hAll
    | primitive => cases hAll
    | union _ => cases hAll
    | array _ _ => cases hAll

/--
`[adv ep2-B1]` The `discrsConsistent` guard of the V06 fieldless-enum byte codec
(`encodeValueToBytes`, `decodeValueFromBytes`, `validateMultiVariantTagBytes`): an
explicit discriminant table lists one discriminant per variant, and an empty table is
only accepted for the dense non-wrapping tag range `[0, n - 1]`
(`emptyDiscriminantTableDense`).
-/
abbrev enumDiscrsConsistent
    (l : TypeLayout) (tagLayout : ScalarLayout) (variantShapes : List FieldsShape) : Bool :=
  match l.variantDiscriminants with
  | .nil => emptyDiscriminantTableDense tagLayout (length variantShapes)
  | ds => Nat.beq (length ds) (length variantShapes)

theorem decodeValueFromBytes_adt_multiple_enum_explicit_scalarLayout
    (fuel : Nat) (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (pk : PrimitiveKind) (validRange : WrappingRange)
    (variantShapes : List FieldsShape) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .multiple (.initialized pk validRange) 0 variantShapes)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hWidth : scalarLayoutByteWidth (.initialized pk validRange) (layoutPointerBytes layouts) = some l.size.bytes)
    (bs : List AbstractByte)
    (hAllFieldless : allVariantShapesFieldless variantShapes = true := by decide)
    (hDiscrsOk : enumDiscrsConsistent l (.initialized pk validRange) variantShapes = true := by
      first | rfl | decide) :
    decodeValueFromBytes (fuel + 1) layouts { kind := .adt defPath args, layoutIdx := idx } bs =
      match Nat.beq (length bs) l.size.bytes with
      | false => none
      | true =>
        match decodeScalarLayoutBytes (.initialized pk validRange) bs (layoutPointerBytes layouts) with
        | some (.scalar tagSc) =>
          match resolveEnumVariantIdxByTag l.variantDiscriminants tagSc.bits with
          | some varIdx =>
            match Nat.blt varIdx (length variantShapes) with
            | true => some (.aggregate varIdx [])
            | false => none
          | none => none
        | _ => none := by
  unfold decodeValueFromBytes
  dsimp only
  rw [hLookup]
  dsimp only
  rw [hInhab]
  cases hLen : Nat.beq (length bs) l.size.bytes
  · rfl
  · dsimp only [Bool.not, Bool.or]
    rw [hVar]
    dsimp only
    rw [hAllFieldless]
    dsimp only
    have hBsLen : length bs = l.size.bytes := Nat.eq_of_beq_eq_true hLen
    have hGet0 : get? ([{ bytes := 0 }] : List Size) 0 = some { bytes := 0 } := rfl
    cases hD : l.variantDiscriminants with
    | nil =>
      have hDense : emptyDiscriminantTableDense (.initialized pk validRange) (length variantShapes) = true := by
        unfold enumDiscrsConsistent at hDiscrsOk; rw [hD] at hDiscrsOk; exact hDiscrsOk
      dsimp only
      rw [hDense, hWidth]
      dsimp only
      rw [hFields]
      dsimp only
      rw [hGet0]
      dsimp only
      rw [sliceAbstractBytes_zero_full bs l.size.bytes hBsLen]
      rfl
    | cons d ds =>
      have hEq : Nat.beq (length (d :: ds)) (length variantShapes) = true := by
        unfold enumDiscrsConsistent at hDiscrsOk; rw [hD] at hDiscrsOk; exact hDiscrsOk
      dsimp only
      rw [hEq, hWidth]
      dsimp only
      rw [hFields]
      dsimp only
      rw [hGet0]
      dsimp only
      rw [sliceAbstractBytes_zero_full bs l.size.bytes hBsLen]
      rfl

/--
Unfolding lemma for `decodeValueFromBytes` on an inhabited multi-variant fieldless enum
`.adt defPath args` (`l.variants = .multiple (.initialized pk validRange) 0 variantShapes`,
`l.fields = .arbitrary [⟨0⟩] memoryOrder`, `scalarLayoutByteWidth tagLayout (layoutPointerBytes layouts) = some l.size.bytes`)
with default `0..n-1` discriminants (`l.variantDiscriminants = []`).
-/
theorem decodeValueFromBytes_adt_multiple_enum_scalarLayout
    (fuel : Nat) (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (pk : PrimitiveKind) (validRange : WrappingRange)
    (variantShapes : List FieldsShape) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .multiple (.initialized pk validRange) 0 variantShapes)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hWidth : scalarLayoutByteWidth (.initialized pk validRange) (layoutPointerBytes layouts) = some l.size.bytes)
    (bs : List AbstractByte)
    (hNoDiscr : l.variantDiscriminants = [] := by rfl)
    (hAllFieldless : allVariantShapesFieldless variantShapes = true := by decide)
    (hDense : emptyDiscriminantTableDense (.initialized pk validRange) (length variantShapes) = true := by
      rfl) :
    decodeValueFromBytes (fuel + 1) layouts { kind := .adt defPath args, layoutIdx := idx } bs =
      match Nat.beq (length bs) l.size.bytes with
      | false => none
      | true =>
        match decodeScalarLayoutBytes (.initialized pk validRange) bs (layoutPointerBytes layouts) with
        | some (.scalar tagSc) =>
          match Nat.blt tagSc.bits (length variantShapes) with
          | true => some (.aggregate tagSc.bits [])
          | false => none
        | _ => none := by
  rw [decodeValueFromBytes_adt_multiple_enum_explicit_scalarLayout fuel layouts defPath args idx l
    pk validRange variantShapes memoryOrder hLookup hInhab hVar hFields hWidth bs
    hAllFieldless (by unfold enumDiscrsConsistent; rw [hNoDiscr]; exact hDense), hNoDiscr]

/--
Exact evaluation of `decodeValueFromBytes` on `encodeLittleEndianBytes bits l.size.bytes prov`
for a fieldless multi-variant `#[repr(Int)]` / `#[repr(u8)]` enum with default `0..n-1`
discriminants (`l.variantDiscriminants = []`) where every valid tag in `validRange` maps to a
fieldless variant `.arbitrary [] _` in `variantShapes`.
-/
theorem adt_multiple_enum_scalarLayout_decode_encode_eq
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (bitsWidth : Nat) (signed : Bool) (validRange : WrappingRange)
    (variantShapes : List FieldsShape) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .multiple (.initialized (.int bitsWidth signed) validRange) 0 variantShapes)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (hFieldless :
      ∀ tag < scalarModulus l.size.bytes,
        wrappingRangeContains validRange tag = true →
        ∃ varMemOrder, get? variantShapes tag = some (.arbitrary [] varMemOrder))
    (bits : Nat) (prov : Option (Nat × Nat))
    (hBits : bits < scalarModulus l.size.bytes)
    (hNoDiscr : l.variantDiscriminants = [] := by rfl)
    (hAllFieldless : allVariantShapesFieldless variantShapes = true := by decide)
    (hDense : emptyDiscriminantTableDense (.initialized (.int bitsWidth signed) validRange)
      (length variantShapes) = true := by first | rfl | assumption) :
    decodeValueFromBytes defaultCodecFuel layouts
        { kind := .adt defPath args, layoutIdx := idx }
        (encodeLittleEndianBytes bits l.size.bytes prov) =
      match wrappingRangeContains validRange bits with
      | true => some (.aggregate bits [])
      | false => none := by
  have hPos : 0 < l.size.bytes := by
    cases h : l.size.bytes with
    | zero => rw [h] at hNz; nomatch hNz
    | succ k => exact Nat.succ_pos k
  have hBeqLen :
      Nat.beq (length (encodeLittleEndianBytes bits l.size.bytes prov)) l.size.bytes = true := by
    rw [length_encodeLittleEndianBytes]
    exact Nat.beq_refl _
  rw [show defaultCodecFuel = 15 + 1 from rfl,
      decodeValueFromBytes_adt_multiple_enum_scalarLayout 15 layouts defPath args idx l
        (.int bitsWidth signed) validRange variantShapes memoryOrder
        hLookup hInhab hVar hFields hWidth _ hNoDiscr hAllFieldless hDense,
      hBeqLen]
  dsimp only
  rw [decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange l.size.bytes _ hWidth,
      hBeqLen]
  dsimp only
  rw [decodeScalarBytes_encodeLittleEndianBytes_of_lt l.size.bytes bits prov false hPos hBits]
  dsimp only
  cases hW : wrappingRangeContains validRange bits
  · rfl
  · dsimp only
    rcases hFieldless bits hBits hW with ⟨varMemOrder, hGet⟩
    rw [blt_length_of_get?_some _ _ _ hGet]

/--
A fieldless multi-variant `#[repr(Int)]` / `#[repr(u8)]` enum satisfies `IsFromZeros`
whenever `0` lies in `validRange` and resolves via `l.variantDiscriminants` (or `0` when empty)
to a fieldless variant `.arbitrary [] _`.
-/
theorem adt_multiple_enum_scalarLayout_isFromZeros_of_zeroInRange
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (bitsWidth : Nat) (signed : Bool) (validRange : WrappingRange)
    (variantShapes : List FieldsShape) (memoryOrder varMemOrder0 : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .multiple (.initialized (.int bitsWidth signed) validRange) 0 variantShapes)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (hZeroValid : wrappingRangeContains validRange 0 = true)
    (hVar0 : get? variantShapes 0 = some (.arbitrary [] varMemOrder0))
    (hNoDiscr : l.variantDiscriminants = [] := by rfl)
    (hAllFieldless : allVariantShapesFieldless variantShapes = true := by decide)
    (hDense : emptyDiscriminantTableDense (.initialized (.int bitsWidth signed) validRange)
      (length variantShapes) = true := by first | rfl | assumption) :
    IsFromZeros layouts { kind := .adt defPath args, layoutIdx := idx } := by
  refine ⟨l.size.bytes, .aggregate 0 [], by simp [rigidTyByteSize, hLookup], ?_⟩
  have hBeqLen : Nat.beq (length (zeroInitBytes l.size.bytes)) l.size.bytes = true := by
    rw [length_zeroInitBytes]; exact Nat.beq_refl _
  rw [show defaultCodecFuel = 15 + 1 from rfl,
      decodeValueFromBytes_adt_multiple_enum_scalarLayout 15 layouts defPath args idx l
        (.int bitsWidth signed) validRange variantShapes memoryOrder
        hLookup hInhab hVar hFields hWidth _ hNoDiscr hAllFieldless hDense,
      hBeqLen]
  dsimp only
  rw [decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange l.size.bytes
        (zeroInitBytes l.size.bytes) hWidth,
      hBeqLen]
  dsimp only
  rw [decodeScalarBytes_zeroInitBytes l.size.bytes false hNz]
  dsimp only
  rw [hZeroValid]
  dsimp only
  rw [blt_length_of_get?_some _ _ _ hVar0]

/--
A multi-variant `#[repr(Int)]` / `#[repr(u8)]` enum (with arbitrary `l.variantDiscriminants`)
does NOT satisfy `IsFromZeros` whenever `wrappingRangeContains validRange 0 = false`
(e.g., when discriminant `0` is uninhabited).
-/
theorem adt_multiple_enum_scalarLayout_not_isFromZeros
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (pk : PrimitiveKind) (validRange : WrappingRange)
    (variantShapes : List FieldsShape) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .multiple (.initialized pk validRange) 0 variantShapes)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth pk (layoutPointerBytes layouts) = some l.size.bytes)
    (hZeroInvalid : wrappingRangeContains validRange 0 = false) :
    ¬ IsFromZeros layouts { kind := .adt defPath args, layoutIdx := idx } := by
  rintro ⟨sz, v, hSz, hDec⟩
  simp [rigidTyByteSize, hLookup] at hSz
  subst hSz
  have hBeqLen : Nat.beq (length (zeroInitBytes l.size.bytes)) l.size.bytes = true := by
    rw [length_zeroInitBytes]; exact Nat.beq_refl _
  rw [show defaultCodecFuel = 15 + 1 from rfl] at hDec
  unfold decodeValueFromBytes at hDec
  simp only [hLookup, hInhab, hBeqLen, Bool.not_true, Bool.or_false, hVar] at hDec
  cases hAF : allVariantShapesFieldless variantShapes <;> rw [hAF] at hDec
  · nomatch hDec
  · dsimp only at hDec
    have hFinish :
        (match true, scalarLayoutByteWidth (.initialized pk validRange) (layoutPointerBytes layouts) with
         | true, some tagSz =>
           match
             match l.fields with
             | .arbitrary outerOffsets _ =>
               match get? outerOffsets 0 with
               | some tagOff => sliceAbstractBytes (zeroInitBytes l.size.bytes) tagOff.bytes tagSz
               | none => none
             | .primitive =>
               match Bool.and (Nat.beq 0 0) (Nat.beq tagSz l.size.bytes) with
               | true =>
                 match l.backendRepr with
                 | .scalar _ => sliceAbstractBytes (zeroInitBytes l.size.bytes) 0 tagSz
                 | _ => none
               | false => none
             | _ => none with
           | none => none
           | some tagSlice =>
             match decodeScalarLayoutBytes (.initialized pk validRange) tagSlice (layoutPointerBytes layouts) with
             | some (.scalar tagSc) =>
               match resolveEnumVariantIdxByTag l.variantDiscriminants tagSc.bits with
               | some varIdx =>
                 match Nat.blt varIdx (length variantShapes) with
                 | true => some (.aggregate varIdx [])
                 | false => none
               | none => none
             | _ => none
         | _, _ => none) ≠ some v := by
      intro hStep
      have hW : scalarLayoutByteWidth (.initialized pk validRange) (layoutPointerBytes layouts) = some l.size.bytes := hWidth
      rw [hW] at hStep
      dsimp only at hStep
      rw [hFields] at hStep
      dsimp only at hStep
      have hGet0 : get? ([{ bytes := 0 }] : List Size) 0 = some { bytes := 0 } := rfl
      rw [hGet0] at hStep
      dsimp only at hStep
      rw [sliceAbstractBytes_zero_full _ l.size.bytes (Nat.eq_of_beq_eq_true hBeqLen)] at hStep
      dsimp only at hStep
      unfold decodeScalarLayoutBytes scalarLayoutByteWidth at hStep
      dsimp only at hStep
      rw [hWidth] at hStep
      dsimp only at hStep
      rw [hBeqLen] at hStep
      dsimp only at hStep
      rw [decodeScalarBytes_zeroInitBytes l.size.bytes false hNz] at hStep
      dsimp only at hStep
      rw [hZeroInvalid] at hStep
      nomatch hStep
    cases hD : l.variantDiscriminants with
    | nil =>
      rw [hD] at hDec hFinish
      dsimp only at hDec
      cases hDense : emptyDiscriminantTableDense (.initialized pk validRange) (length variantShapes) with
      | false => rw [hDense] at hDec; nomatch hDec
      | true => rw [hDense] at hDec; exact hFinish hDec
    | cons d ds =>
      rw [hD] at hDec hFinish
      dsimp only at hDec
      cases hEq : Nat.beq (length (d :: ds)) (length variantShapes) with
      | false => rw [hEq] at hDec; nomatch hDec
      | true => rw [hEq] at hDec; exact hFinish hDec

/--
`IsTryFromBytes` characterization for multi-variant `#[repr(Int)]` / `#[repr(u8)]` enums
(`l.variants = .multiple (.initialized (.int bitsWidth signed) validRange) 0 variantShapes`,
`l.fields = .arbitrary [⟨0⟩] memoryOrder`) with default `0..n-1` discriminants:
every decoded value has the form `.aggregate tag vals` where `tag < scalarModulus l.size.bytes`
and `wrappingRangeContains validRange tag = true`.
-/
theorem adt_multiple_enum_scalarLayout_isTryFromBytes
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (bitsWidth : Nat) (signed : Bool) (validRange : WrappingRange)
    (variantShapes : List FieldsShape) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .multiple (.initialized (.int bitsWidth signed) validRange) 0 variantShapes)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (hNoDiscr : l.variantDiscriminants = [] := by rfl) :
    IsTryFromBytes layouts { kind := .adt defPath args, layoutIdx := idx }
      (fun v =>
        ∃ (tag : Nat) (vals : List Value) (varOffsets : List Size) (varMemOrder : List Nat),
          v = .aggregate tag vals ∧
          tag < scalarModulus l.size.bytes ∧
          wrappingRangeContains validRange tag = true ∧
          get? variantShapes tag = some (.arbitrary varOffsets varMemOrder)) := by
  refine ⟨l.size.bytes, by simp [rigidTyByteSize, hLookup], ?_⟩
  intro bs v hDec
  rw [show defaultCodecFuel = 15 + 1 from rfl] at hDec
  unfold decodeValueFromBytes at hDec
  simp only [hLookup, hInhab, hVar] at hDec
  cases hLen : Nat.beq (length bs) l.size.bytes <;> rw [hLen] at hDec
  · nomatch hDec
  · simp only [Bool.not_true, Bool.or_false] at hDec
    cases hAF : allVariantShapesFieldless variantShapes <;> rw [hAF] at hDec
    · nomatch hDec
    · dsimp only at hDec
      rw [hNoDiscr] at hDec
      dsimp only at hDec
      cases hDense : emptyDiscriminantTableDense (.initialized (.int bitsWidth signed) validRange)
          (length variantShapes)
      · rw [hDense] at hDec; nomatch hDec
      rw [hDense] at hDec
      have hW : scalarLayoutByteWidth (.initialized (.int bitsWidth signed) validRange) (layoutPointerBytes layouts) = some l.size.bytes := hWidth
      rw [hW] at hDec
      dsimp only at hDec
      rw [hFields] at hDec
      dsimp only at hDec
      have hGet0 : get? ([{ bytes := 0 }] : List Size) 0 = some { bytes := 0 } := rfl
      have hBsLen : length bs = l.size.bytes := Nat.eq_of_beq_eq_true hLen
      rw [hGet0] at hDec
      dsimp only at hDec
      rw [sliceAbstractBytes_zero_full bs l.size.bytes hBsLen] at hDec
      dsimp only at hDec
      rw [decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange l.size.bytes bs hWidth,
          hLen] at hDec
      dsimp only at hDec
      cases hSc : decodeScalarBytes bs false <;> rw [hSc] at hDec
      · nomatch hDec
      case some pair =>
        rcases pair with ⟨sv, prov⟩
        dsimp only at hDec
        cases hRange : wrappingRangeContains validRange sv.bits <;> rw [hRange] at hDec
        · nomatch hDec
        · dsimp only at hDec
          cases hLt : Nat.blt sv.bits (length variantShapes) <;> rw [hLt] at hDec
          · nomatch hDec
          · injection hDec with hV
            have ⟨_, hSvLt⟩ := decodeScalarBytes_bits_lt bs false sv prov hSc
            rw [hBsLen] at hSvLt
            obtain ⟨varMemOrder, hGet⟩ := allVariantShapesFieldless_get? variantShapes sv.bits hAF hLt
            exact ⟨sv.bits, [], [], varMemOrder, hV.symm, hSvLt, hRange, hGet⟩

/--
A multi-variant fieldless enum (`VariantsShape.multiple tagLayout 0 variantShapes`,
`l.fields = .arbitrary [⟨0⟩] memoryOrder`, `scalarLayoutByteWidth tagLayout = some l.size.bytes`,
where every variant in `variantShapes` has empty field offsets `.arbitrary [] _`)
satisfies `IsIntoBytes` for **both** default (`0..n-1`) and explicit
(`l.variantDiscriminants = d :: _`) discriminants: every valid variant encoding writes its
`l.size.bytes`-byte discriminant tag at offset `0` with no uninitialized padding bytes.
-/
theorem adt_multiple_enum_fieldless_isIntoBytes
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (tagLayout : ScalarLayout)
    (variantShapes : List FieldsShape) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .multiple tagLayout 0 variantShapes)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hWidth : scalarLayoutByteWidth tagLayout (layoutPointerBytes layouts) = some l.size.bytes)
    (hFieldless :
      ∀ (varIdx : Nat) (varOffsets : List Size) (varMemOrder : List Nat),
        get? variantShapes varIdx = some (.arbitrary varOffsets varMemOrder) →
        varOffsets = []) :
    IsIntoBytes layouts { kind := .adt defPath args, layoutIdx := idx } := by
  refine ⟨l.size.bytes, by simp [rigidTyByteSize, hLookup], ?_⟩
  intro v bs hEnc
  unfold defaultCodecFuel encodeValueToBytes at hEnc
  dsimp only at hEnc
  rw [hLookup] at hEnc
  dsimp only at hEnc
  rw [hInhab, hVar] at hEnc
  dsimp only at hEnc
  cases hAF : allVariantShapesFieldless variantShapes
  · rw [hAF] at hEnc; dsimp only at hEnc; nomatch hEnc
  rw [hAF] at hEnc
  cases tagLayout with
  | union _ => dsimp only at hEnc; nomatch hEnc
  | initialized pk vr =>
    dsimp only at hEnc
    cases hD : l.variantDiscriminants with
    | nil =>
      rw [hD] at hEnc; dsimp only at hEnc
      cases hDense : emptyDiscriminantTableDense (.initialized pk vr) (length variantShapes)
      · rw [hDense] at hEnc; dsimp only at hEnc; nomatch hEnc
      rw [hDense] at hEnc
      cases v with
      | aggregate varIdx fieldVals =>
        cases fieldVals with
        | cons _ _ => nomatch hEnc
        | nil =>
          dsimp only at hEnc
          rw [hWidth] at hEnc
          cases hGet : get? variantShapes varIdx <;> rw [hGet] at hEnc
          · nomatch hEnc
          case some varShape =>
            cases varShape with
            | arbitrary varOffsets varMemOrder =>
              have hNil := hFieldless varIdx varOffsets varMemOrder hGet
              subst hNil
              dsimp only at hEnc
              rw [hFields] at hEnc
              dsimp only at hEnc
              have hGet0 : get? ([{ bytes := 0 }] : List Size) 0 = some { bytes := 0 } := rfl
              rw [hGet0] at hEnc
              dsimp only at hEnc
              cases hDiscr :
                resolveEnumDiscriminantForVariant (.initialized pk vr) l.size.bytes [] varIdx <;>
                rw [hDiscr] at hEnc
              · nomatch hEnc
              case some tagBits =>
                dsimp only at hEnc
                cases hTagEnc : encodeScalarBytes ⟨tagBits, l.size.bytes⟩ none <;> rw [hTagEnc] at hEnc
                · nomatch hEnc
                case some tagBytes =>
                  dsimp only at hEnc
                  have ⟨hTagLen, hTagInit⟩ :=
                    encodeScalarBytes_length_and_init ⟨tagBits, l.size.bytes⟩ none tagBytes hTagEnc
                  dsimp only at hTagLen
                  have hWrite :
                      writeAbstractBytesAt (replicateUninitBytes l.size.bytes) 0 tagBytes =
                        some tagBytes := by
                    rw [replicateUninitBytes_eq_replicate]
                    have hRep :
                        List.replicate l.size.bytes AbstractByte.uninit =
                          ([] : List AbstractByte) ++ List.replicate (tagBytes.length + 0) .uninit := by
                      change List.replicate l.size.bytes AbstractByte.uninit =
                        List.replicate (length tagBytes) AbstractByte.uninit
                      rw [hTagLen]
                    rw [hRep]
                    simpa using writeAbstractBytesAt_append_replicate [] tagBytes 0
                  rw [hWrite] at hEnc
                  injection hEnc with hBs
                  subst hBs
                  exact ⟨hTagLen, hTagInit⟩
            | _ => nomatch hEnc
      | _ => nomatch hEnc
    | cons d ds =>
      rw [hD] at hEnc; dsimp only at hEnc
      cases hDC : Nat.beq (length (d :: ds)) (length variantShapes)
      · rw [hDC] at hEnc; dsimp only at hEnc; nomatch hEnc
      rw [hDC] at hEnc
      cases v with
      | aggregate varIdx fieldVals =>
        cases fieldVals with
        | cons _ _ => nomatch hEnc
        | nil =>
          dsimp only at hEnc
          rw [hWidth] at hEnc
          cases hGet : get? variantShapes varIdx <;> rw [hGet] at hEnc
          · nomatch hEnc
          case some varShape =>
            cases varShape with
            | arbitrary varOffsets varMemOrder =>
              have hNil := hFieldless varIdx varOffsets varMemOrder hGet
              subst hNil
              dsimp only at hEnc
              rw [hFields] at hEnc
              dsimp only at hEnc
              have hGet0 : get? ([{ bytes := 0 }] : List Size) 0 = some { bytes := 0 } := rfl
              rw [hGet0] at hEnc
              dsimp only at hEnc
              cases hDiscr :
                resolveEnumDiscriminantForVariant (.initialized pk vr) l.size.bytes (d :: ds) varIdx <;>
                rw [hDiscr] at hEnc
              · nomatch hEnc
              case some tagBits =>
                dsimp only at hEnc
                cases hTagEnc : encodeScalarBytes ⟨tagBits, l.size.bytes⟩ none <;> rw [hTagEnc] at hEnc
                · nomatch hEnc
                case some tagBytes =>
                  dsimp only at hEnc
                  have ⟨hTagLen, hTagInit⟩ :=
                    encodeScalarBytes_length_and_init ⟨tagBits, l.size.bytes⟩ none tagBytes hTagEnc
                  dsimp only at hTagLen
                  have hWrite :
                      writeAbstractBytesAt (replicateUninitBytes l.size.bytes) 0 tagBytes =
                        some tagBytes := by
                    rw [replicateUninitBytes_eq_replicate]
                    have hRep :
                        List.replicate l.size.bytes AbstractByte.uninit =
                          ([] : List AbstractByte) ++ List.replicate (tagBytes.length + 0) .uninit := by
                      change List.replicate l.size.bytes AbstractByte.uninit =
                        List.replicate (length tagBytes) AbstractByte.uninit
                      rw [hTagLen]
                    rw [hRep]
                    simpa using writeAbstractBytesAt_append_replicate [] tagBytes 0
                  rw [hWrite] at hEnc
                  injection hEnc with hBs
                  subst hBs
                  exact ⟨hTagLen, hTagInit⟩
            | _ => nomatch hEnc
      | _ => nomatch hEnc

/--
**Divergence (generic `NonZero<T>` niche on the type-argument decoding path).**
For a single-variant `.adt defPath args` whose `FieldsShape.arbitrary` offsets
have the same length as `args`, `decodeValueFromBytes` decodes each field at the
corresponding *type argument* and never reads `l.backendRepr`. Take a
`NonZero<u32>`-shaped layout: one field at offset `0`, `4` bytes, and backend
representation `ScalarLayout.initialized (.int 32 false) ⟨1, 2^32 - 1⟩`. Carried
by the monomorphized type `.adt defPath [.uint .u32]`, it accepts the all-zero
candidate even though the recorded niche excludes `0`. So `Trusted` does not
enforce the `NonZero*` niche on this path, and the type satisfies `IsFromZeros`,
whereas in Rust all-zero bytes are not a valid `NonZero<u32>`. The
niche-enforcing `.primitive` and `adt_newtype_*` theorems apply only when
decoding reaches the backend scalar path.
-/
theorem adt_generic_nonZero_typeArg_path_niche_unenforced
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hSz : l.size.bytes = 4)
    (_hRepr : l.backendRepr = .scalar (.initialized (.int 32 false) ⟨1, scalarModulus 4 - 1⟩)) :
    wrappingRangeContains ⟨1, scalarModulus 4 - 1⟩ 0 = false ∧
    decodeValueFromBytes defaultCodecFuel layouts
        { kind := .adt defPath [.uint .u32], layoutIdx := idx } (zeroInitBytes 4) =
      some (.aggregate variantIdx [.scalar ⟨0, 4⟩]) ∧
    IsFromZeros layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } := by
  have hDec : decodeValueFromBytes defaultCodecFuel layouts
      { kind := .adt defPath [.uint .u32], layoutIdx := idx } (zeroInitBytes 4) =
      some (.aggregate variantIdx [.scalar ⟨0, 4⟩]) := by
    rcases l with ⟨⟨sb⟩, lAlign, lRepr, lFields, lVariants, lUninhabited, lFieldLayouts⟩
    dsimp only at hInhab hVar hFields hSz
    subst hInhab hVar hFields hSz
    rw [show defaultCodecFuel = 15 + 1 from rfl]
    unfold decodeValueFromBytes
    dsimp only
    rw [hLookup]
    rfl
  have hSize : rigidTyByteSize layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } =
      some 4 := by
    simp [rigidTyByteSize, hLookup, hSz]
  exact ⟨rfl, hDec, ⟨4, _, hSize, hDec⟩⟩

/--
**General explicit-discriminant round-trip theorem for multi-variant fieldless `#[repr(Int)]` enums.**
For any `#[repr(u8/u16/u32/u64/u128/i8/i16/i32/i64/i128)]` fieldless enum layout `l` (including
explicit non-zero, sparse, `u128`, or two's-complement negative discriminants recorded in
`l.variantDiscriminants`), whenever variant `varIdx` has canonical machine discriminant `discrBits`
(`resolveEnumDiscriminantForVariant ... varIdx = some discrBits` and
`resolveEnumVariantIdxByTag l.variantDiscriminants discrBits = some varIdx`), `discrBits` fits in
`l.size.bytes` and lies in `validRange`, and `variantShapes[varIdx]` is fieldless:
1. `encodeValueToBytes` on `.aggregate varIdx []` produces `some (encodeLittleEndianBytes discrBits l.size.bytes none)`.
2. `decodeValueFromBytes` on those encoded bytes recovers `some (.aggregate varIdx [])`.
-/
theorem adt_multiple_enum_explicit_discriminant_encode
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (bitsWidth varIdx discrBits : Nat) (signed : Bool) (validRange : WrappingRange)
    (variantShapes : List FieldsShape) (memoryOrder varMemOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants =
      .multiple (.initialized (.int bitsWidth signed) validRange) 0 variantShapes)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (hGetVar : get? variantShapes varIdx = some (.arbitrary [] varMemOrder))
    (hEncDiscr :
      resolveEnumDiscriminantForVariant (.initialized (.int bitsWidth signed) validRange)
        l.size.bytes l.variantDiscriminants varIdx = some discrBits)
    (hAllFieldless : allVariantShapesFieldless variantShapes = true := by decide)
    (hDiscrsOk : enumDiscrsConsistent l (.initialized (.int bitsWidth signed) validRange) variantShapes = true := by
      first | rfl | decide | assumption) :
    encodeValueToBytes defaultCodecFuel layouts { kind := .adt defPath args, layoutIdx := idx }
        (.aggregate varIdx []) =
      some (encodeLittleEndianBytes discrBits l.size.bytes none) := by
  let enumTy : Ty := { kind := .adt defPath args, layoutIdx := idx }
  let tagBytes := encodeLittleEndianBytes discrBits l.size.bytes none
  unfold defaultCodecFuel encodeValueToBytes
  dsimp only [enumTy]
  rw [hLookup]
  dsimp only
  rw [hInhab, hVar]
  dsimp only
  rw [hAllFieldless]
  dsimp only
  have hFinish :
      (match scalarLayoutByteWidth (.initialized (.int bitsWidth signed) validRange) (layoutPointerBytes layouts),
          get? variantShapes varIdx with
       | some tagSz, some (.arbitrary [] _) =>
         let tagOffOpt : Option Nat :=
           match l.fields with
           | .arbitrary outerOffsets _ =>
             match get? outerOffsets 0 with
             | some tagOff => some tagOff.bytes
             | none => none
           | .primitive =>
             match Bool.and (Nat.beq 0 0) (Nat.beq tagSz l.size.bytes) with
             | true =>
               match l.backendRepr with
               | .scalar _ => some 0
               | _ => none
             | false => none
           | _ => none
         match tagOffOpt with
         | none => none
         | some tagOffBytes =>
           match resolveEnumDiscriminantForVariant (.initialized (.int bitsWidth signed) validRange) tagSz
             l.variantDiscriminants varIdx with
           | none => none
           | some tagBits =>
             match encodeScalarBytes ⟨tagBits, tagSz⟩ none with
             | none => none
             | some tb => writeAbstractBytesAt (replicateUninitBytes l.size.bytes) tagOffBytes tb
       | _, _ => none) = some tagBytes := by
    rw [show scalarLayoutByteWidth (.initialized (.int bitsWidth signed) validRange) (layoutPointerBytes layouts) =
      some l.size.bytes from hWidth, hGetVar]
    dsimp only
    rw [hFields]
    dsimp only
    have hGet0 : get? ([{ bytes := 0 }] : List Size) 0 = some { bytes := 0 } := rfl
    rw [hGet0]
    dsimp only
    rw [hEncDiscr]
    dsimp only
    unfold encodeScalarBytes
    dsimp only
    rw [hNz]
    dsimp only
    have hWrite :
        writeAbstractBytesAt (replicateUninitBytes l.size.bytes) 0 tagBytes = some tagBytes := by
      rw [replicateUninitBytes_eq_replicate]
      have hTagLen : length tagBytes = l.size.bytes :=
        length_encodeLittleEndianBytes none l.size.bytes discrBits
      have hRep :
          List.replicate l.size.bytes AbstractByte.uninit =
            ([] : List AbstractByte) ++ List.replicate (tagBytes.length + 0) .uninit := by
        change List.replicate l.size.bytes AbstractByte.uninit =
          List.replicate (length tagBytes) AbstractByte.uninit
        rw [hTagLen]
      rw [hRep]
      simpa using writeAbstractBytesAt_append_replicate [] tagBytes 0
    rw [hWrite]
  cases hD : l.variantDiscriminants with
  | nil =>
    have hDense : emptyDiscriminantTableDense (.initialized (.int bitsWidth signed) validRange)
        (length variantShapes) = true := by
      unfold enumDiscrsConsistent at hDiscrsOk; rw [hD] at hDiscrsOk; exact hDiscrsOk
    dsimp only
    rw [hDense]
    dsimp only
    rw [← hD]
    exact hFinish
  | cons d ds =>
    dsimp only
    have hLen : Nat.beq (length (d :: ds)) (length variantShapes) = true := by
      unfold enumDiscrsConsistent at hDiscrsOk; rw [hD] at hDiscrsOk; exact hDiscrsOk
    rw [hLen]
    dsimp only
    rw [← hD]
    exact hFinish

theorem adt_multiple_enum_explicit_discriminant_roundtrip
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (bitsWidth varIdx discrBits : Nat) (signed : Bool) (validRange : WrappingRange)
    (variantShapes : List FieldsShape) (memoryOrder varMemOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants =
      .multiple (.initialized (.int bitsWidth signed) validRange) 0 variantShapes)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (hDiscrLt : discrBits < scalarModulus l.size.bytes)
    (hInRange : wrappingRangeContains validRange discrBits = true)
    (hGetVar : get? variantShapes varIdx = some (.arbitrary [] varMemOrder))
    (hEncDiscr :
      resolveEnumDiscriminantForVariant (.initialized (.int bitsWidth signed) validRange)
        l.size.bytes l.variantDiscriminants varIdx = some discrBits)
    (hDecDiscr : resolveEnumVariantIdxByTag l.variantDiscriminants discrBits = some varIdx)
    (hAllFieldless : allVariantShapesFieldless variantShapes = true := by decide)
    (hDiscrsOk : enumDiscrsConsistent l (.initialized (.int bitsWidth signed) validRange) variantShapes = true := by
      first | rfl | decide) :
    let enumTy : Ty := { kind := .adt defPath args, layoutIdx := idx }
    let tagBytes := encodeLittleEndianBytes discrBits l.size.bytes none
    encodeValueToBytes defaultCodecFuel layouts enumTy (.aggregate varIdx []) = some tagBytes ∧
    decodeValueFromBytes defaultCodecFuel layouts enumTy tagBytes =
      some (.aggregate varIdx []) := by
  intro enumTy tagBytes
  have hPos : 0 < l.size.bytes := by
    cases h : l.size.bytes with
    | zero => rw [h] at hNz; nomatch hNz
    | succ k => exact Nat.succ_pos k
  have hEnc := adt_multiple_enum_explicit_discriminant_encode layouts defPath args idx l bitsWidth
    varIdx discrBits signed validRange variantShapes memoryOrder varMemOrder hLookup hInhab hVar
    hFields hNz hWidth hGetVar hEncDiscr hAllFieldless hDiscrsOk
  have hDec :
      decodeValueFromBytes defaultCodecFuel layouts enumTy tagBytes =
        some (.aggregate varIdx []) := by
    have hBeqLen : Nat.beq (length tagBytes) l.size.bytes = true := by
      unfold tagBytes
      rw [length_encodeLittleEndianBytes]
      exact Nat.beq_refl _
    rw [show defaultCodecFuel = 15 + 1 from rfl,
        decodeValueFromBytes_adt_multiple_enum_explicit_scalarLayout 15 layouts defPath args idx l
          (.int bitsWidth signed) validRange variantShapes memoryOrder
          hLookup hInhab hVar hFields hWidth tagBytes hAllFieldless hDiscrsOk,
        hBeqLen]
    dsimp only
    rw [decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange l.size.bytes _ hWidth,
        hBeqLen]
    dsimp only
    unfold tagBytes
    rw [decodeScalarBytes_encodeLittleEndianBytes_of_lt l.size.bytes discrBits none false hPos hDiscrLt]
    dsimp only
    rw [hInRange]
    dsimp only
    rw [hDecDiscr]
    dsimp only
    rw [blt_length_of_get?_some _ _ _ hGetVar]
  exact ⟨hEnc, hDec⟩

/--
**Positive agreement for explicit enum discriminants (`#[repr(u8)] enum E { A = 1, B = 2 }`).**
When `l.variantDiscriminants = [1, 2]` (`validRange = ⟨1, 2⟩`, two fieldless variants):
1. discriminant `1` decodes to variant `0` (`E::A`, `some (.aggregate 0 [])`);
2. discriminant `2` decodes to variant `1` (`E::B`, `some (.aggregate 1 [])`);
3. encoding `E::A` (`.aggregate 0 []`) writes byte `1`, and encoding `E::B` (`.aggregate 1 []`)
   writes byte `2`;
4. byte `0` (outside `validRange`) is rejected (`= none`).
-/
theorem adt_multiple_enum_explicit_discriminant_agreement
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (memoryOrder vm0 vm1 : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants =
      .multiple (.initialized (.int 8 false) ⟨1, 2⟩) 0 [.arbitrary [] vm0, .arbitrary [] vm1])
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hSz : l.size.bytes = 1)
    (hDiscr : l.variantDiscriminants = [1, 2]) :
    let enumTy : Ty := { kind := .adt defPath args, layoutIdx := idx }
    decodeValueFromBytes defaultCodecFuel layouts enumTy (encodeLittleEndianBytes 1 1 none) =
      some (.aggregate 0 []) ∧
    decodeValueFromBytes defaultCodecFuel layouts enumTy (encodeLittleEndianBytes 2 1 none) =
      some (.aggregate 1 []) ∧
    encodeValueToBytes defaultCodecFuel layouts enumTy (.aggregate 0 []) =
      some (encodeLittleEndianBytes 1 1 none) ∧
    encodeValueToBytes defaultCodecFuel layouts enumTy (.aggregate 1 []) =
      some (encodeLittleEndianBytes 2 1 none) ∧
    decodeValueFromBytes defaultCodecFuel layouts enumTy (encodeLittleEndianBytes 0 1 none) =
      none := by
  intro enumTy
  rcases l with ⟨⟨sb⟩, lAlign, lRepr, lFields, lVariants, lUninhabited, lFieldLayouts, lVarDiscrs⟩
  dsimp only at hInhab hVar hFields hSz hDiscr
  subst hInhab hVar hFields hSz hDiscr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show defaultCodecFuel = 15 + 1 from rfl]
    unfold decodeValueFromBytes
    dsimp only [enumTy]
    rw [hLookup]
    rfl
  · rw [show defaultCodecFuel = 15 + 1 from rfl]
    unfold decodeValueFromBytes
    dsimp only [enumTy]
    rw [hLookup]
    rfl
  · rw [show defaultCodecFuel = 15 + 1 from rfl]
    unfold encodeValueToBytes
    dsimp only [enumTy]
    rw [hLookup]
    rfl
  · rw [show defaultCodecFuel = 15 + 1 from rfl]
    unfold encodeValueToBytes
    dsimp only [enumTy]
    rw [hLookup]
    rfl
  · rw [show defaultCodecFuel = 15 + 1 from rfl]
    unfold decodeValueFromBytes
    dsimp only [enumTy]
    rw [hLookup]
    rfl

/--
**Signed negative two's-complement & wrapping-range gap agreement (`#[repr(i8)] enum E { Neg = -1, Pos = 1 }`).**
When `l.variantDiscriminants = [255, 1]` and `validRange = ⟨255, 1⟩` (a wrapping `ScalarLayout`
range `start = 255 > end_ = 1` covering `{255, 0, 1}`):
1. two's-complement `-1_i8` (`255`) decodes to variant `0` (`E::Neg`, `some (.aggregate 0 [])`)
   and encoding `.aggregate 0 []` writes byte `255`;
2. `1_i8` (`1`) decodes to variant `1` (`E::Pos`, `some (.aggregate 1 [])`)
   and encoding `.aggregate 1 []` writes byte `1`;
3. the undeclared gap `0` lies *inside* the wrapping `ScalarLayout.validRange`
   (`wrappingRangeContains ⟨255, 1⟩ 0 = true`), yet `resolveEnumVariantIdxByTag [255, 1] 0 = none`
   rejects it (`decodeValueFromBytes ... = none`);
4. out-of-range `-128_i8` (`128`) is rejected (`decodeValueFromBytes ... = none`).
-/
theorem adt_multiple_enum_signed_negative_and_sparse_gap_agreement
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (memoryOrder vm0 vm1 : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants =
      .multiple (.initialized (.int 8 true) ⟨255, 1⟩) 0 [.arbitrary [] vm0, .arbitrary [] vm1])
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hSz : l.size.bytes = 1)
    (hDiscr : l.variantDiscriminants = [255, 1]) :
    let enumTy : Ty := { kind := .adt defPath args, layoutIdx := idx }
    wrappingRangeContains ⟨255, 1⟩ 0 = true ∧
    decodeValueFromBytes defaultCodecFuel layouts enumTy (encodeLittleEndianBytes 255 1 none) =
      some (.aggregate 0 []) ∧
    decodeValueFromBytes defaultCodecFuel layouts enumTy (encodeLittleEndianBytes 1 1 none) =
      some (.aggregate 1 []) ∧
    encodeValueToBytes defaultCodecFuel layouts enumTy (.aggregate 0 []) =
      some (encodeLittleEndianBytes 255 1 none) ∧
    encodeValueToBytes defaultCodecFuel layouts enumTy (.aggregate 1 []) =
      some (encodeLittleEndianBytes 1 1 none) ∧
    decodeValueFromBytes defaultCodecFuel layouts enumTy (encodeLittleEndianBytes 0 1 none) =
      none ∧
    decodeValueFromBytes defaultCodecFuel layouts enumTy (encodeLittleEndianBytes 128 1 none) =
      none := by
  intro enumTy
  rcases l with ⟨⟨sb⟩, lAlign, lRepr, lFields, lVariants, lUninhabited, lFieldLayouts, lVarDiscrs⟩
  dsimp only at hInhab hVar hFields hSz hDiscr
  subst hInhab hVar hFields hSz hDiscr
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [show defaultCodecFuel = 15 + 1 from rfl]
    first | unfold decodeValueFromBytes | unfold encodeValueToBytes
    dsimp only [enumTy]
    rw [hLookup]
    rfl

/--
**Positive round-trip theorem for `0..n-1` multi-variant fieldless `#[repr(Int)]` / `#[repr(u8)]` enums.**
When variant index `varIdx < scalarModulus l.size.bytes` lies in `validRange` and maps to a fieldless
variant `.arbitrary [] varMemOrder` in `variantShapes` (with default `l.variantDiscriminants = []`):
1. `encodeValueToBytes` on `.aggregate varIdx []` produces `some (encodeLittleEndianBytes varIdx l.size.bytes none)`.
2. `decodeValueFromBytes` on those encoded bytes recovers `some (.aggregate varIdx [])`.
-/
theorem adt_multiple_enum_encode_decode_roundtrip
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (bitsWidth varIdx : Nat) (signed : Bool) (validRange : WrappingRange)
    (variantShapes : List FieldsShape) (memoryOrder varMemOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants =
      .multiple (.initialized (.int bitsWidth signed) validRange) 0 variantShapes)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (hVarLt : varIdx < scalarModulus l.size.bytes)
    (hInRange : wrappingRangeContains validRange varIdx = true)
    (hGetVar : get? variantShapes varIdx = some (.arbitrary [] varMemOrder))
    (hNoDiscr : l.variantDiscriminants = [] := by rfl)
    (hAllFieldless : allVariantShapesFieldless variantShapes = true := by decide)
    (hDense : emptyDiscriminantTableDense (.initialized (.int bitsWidth signed) validRange)
      (length variantShapes) = true := by first | rfl | assumption) :
    let enumTy : Ty := { kind := .adt defPath args, layoutIdx := idx }
    let tagBytes := encodeLittleEndianBytes varIdx l.size.bytes none
    encodeValueToBytes defaultCodecFuel layouts enumTy (.aggregate varIdx []) = some tagBytes ∧
    decodeValueFromBytes defaultCodecFuel layouts enumTy tagBytes =
      some (.aggregate varIdx []) :=
  adt_multiple_enum_explicit_discriminant_roundtrip layouts defPath args idx l bitsWidth varIdx
    varIdx signed validRange variantShapes memoryOrder varMemOrder hLookup hInhab hVar hFields hNz
    hWidth hVarLt hInRange hGetVar
    (by
      unfold resolveEnumDiscriminantForVariant
      rw [hNoDiscr]; dsimp only
      unfold Nat.blt
      rw [Nat.ble_eq.mpr hVarLt, hInRange]; rfl)
    (by simp [resolveEnumVariantIdxByTag, hNoDiscr])
    hAllFieldless (by unfold enumDiscrsConsistent; rw [hNoDiscr]; exact hDense)

/--
**Positive `l.fieldLayouts` niche-enforcement theorem.**
Conversely, because `decodeFieldsByLayoutIdxs` invokes `decodeValueFromBytes` at `{ kind := .adt "" [], layoutIdx := fIdx }`
with **empty** type arguments `[]`, whenever a single-field `.adt defPath args` (with `args.length ≠ 1`,
in particular `args = []`) has `l.fields = .arbitrary [⟨0⟩] memoryOrder` and `l.fieldLayouts = [fIdx]`
where the field layout `fl` at `fIdx` enforces a `ScalarLayout.initialized (.int bitsWidth signed) validRange`
niche on the `.primitive` path (`fl.fields = .primitive`), `decodeValueFromBytes` on the outer ADT
enforces `validRange` on `encodeLittleEndianBytes bits l.size.bytes prov`.
-/
theorem adt_fieldLayout_path_inner_primitive_scalarLayout_decode_encode_eq
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx fIdx : LayoutIdx)
    (l fl : TypeLayout) (variantIdx innerVarIdx bitsWidth : Nat) (memoryOrder : List Nat)
    (signed : Bool) (validRange : WrappingRange)
    (hArgsNe1 : Nat.beq (length args) 1 = false)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hFieldLayouts : l.fieldLayouts = [fIdx])
    (hFLookup : LayoutTable.lookup layouts fIdx = some fl)
    (hFInhab : fl.isUninhabited = false)
    (hFVar : fl.variants = .single innerVarIdx)
    (hFFields : fl.fields = .primitive)
    (hFSz : fl.size.bytes = l.size.bytes)
    (hFRepr : fl.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (bits : Nat) (prov : Option (Nat × Nat))
    (hBits : bits < scalarModulus l.size.bytes) :
    decodeValueFromBytes defaultCodecFuel layouts
        { kind := .adt defPath args, layoutIdx := idx }
        (encodeLittleEndianBytes bits l.size.bytes prov) =
      match wrappingRangeContains validRange bits with
      | true => some (.aggregate variantIdx [.scalar ⟨bits, l.size.bytes⟩])
      | false => none := by
  have hPos : 0 < l.size.bytes := by
    cases h : l.size.bytes with
    | zero => rw [h] at hNz; nomatch hNz
    | succ k => exact Nat.succ_pos k
  let bs := encodeLittleEndianBytes bits l.size.bytes prov
  have hBsLen : length bs = l.size.bytes :=
    length_encodeLittleEndianBytes prov l.size.bytes bits
  have hBeqLen : Nat.beq (length bs) l.size.bytes = true := by
    rw [hBsLen]; exact Nat.beq_refl _
  have hFNz : Nat.beq fl.size.bytes 0 = false := hFSz.symm ▸ hNz
  have hFWidth : primitiveKindByteWidth (.int bitsWidth signed) = some fl.size.bytes :=
    hFSz.symm ▸ hWidth
  have hInnerDec :
      decodeValueFromBytes 15 layouts { kind := .adt "" [], layoutIdx := fIdx } bs =
        match wrappingRangeContains validRange bits with
        | true => some (.scalar ⟨bits, l.size.bytes⟩)
        | false => none := by
    rw [decodeValueFromBytes_adt_primitive_scalarLayout 14 layouts "" [] fIdx fl innerVarIdx
          (.initialized (.int bitsWidth signed) validRange)
          hFLookup hFInhab hFVar hFFields hFRepr hFNz hFWidth,
        decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange fl.size.bytes bs hFWidth,
        hFSz, hBeqLen]
    dsimp only
    rw [decodeScalarBytes_encodeLittleEndianBytes_of_lt l.size.bytes bits prov false hPos hBits]
    dsimp only
    cases wrappingRangeContains validRange bits <;> rfl
  rw [show defaultCodecFuel = 15 + 1 from rfl]
  unfold decodeValueFromBytes
  dsimp only
  rw [hLookup]
  dsimp only
  rw [hInhab, hBeqLen]
  dsimp only [Bool.not, Bool.or]
  rw [hVar, hFields, hFieldLayouts]
  dsimp only
  have hArgsBeq : Nat.beq (length args) (length ([{ bytes := 0 }] : List Size)) = false := hArgsNe1
  have hFlBeq : Nat.beq (length ([fIdx] : List Nat)) (length ([{ bytes := 0 }] : List Size)) = true := rfl
  rw [hArgsBeq, hFlBeq]
  dsimp only [decodeFieldsByLayoutIdxs]
  rw [hFLookup]
  dsimp only
  rw [hFSz, sliceAbstractBytes_zero_full bs l.size.bytes hBsLen]
  dsimp only
  rw [hInnerDec]
  cases wrappingRangeContains validRange bits <;> rfl

/--
**Divergence (`l.fieldLayouts` decoding path vs. outer `l.backendRepr` scalar niche).**
When a single-variant single-field `.adt defPath []` has `l.fields = .arbitrary [⟨0⟩] memoryOrder`
and `l.fieldLayouts = [fIdx]`, `decodeValueFromBytes` takes the `hasFieldLayouts` branch
(`decodeFieldsByLayoutIdxs`) and never inspects the outer layout's `l.backendRepr`. Consequently,
if the outer layout `l` records a `NonZero` niche `⟨1, scalarModulus 4 - 1⟩` in `l.backendRepr`
(as `#[rustc_layout_scalar_valid_range_start(1)]` does on the wrapper struct) while the inner
field layout `fl` at `fIdx` is an unconstrained 4-byte scalar layout `⟨0, scalarModulus 4 - 1⟩`,
`decodeValueFromBytes` accepts `zeroInitBytes 4` and the outer ADT satisfies `IsFromZeros` even
when `args = []`.
-/
theorem adt_fieldLayout_path_outer_niche_unenforced
    (layouts : LayoutTable) (defPath : DefPath) (idx fIdx : LayoutIdx)
    (l fl : TypeLayout) (variantIdx innerVarIdx : Nat) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hFieldLayouts : l.fieldLayouts = [fIdx])
    (hSz : l.size.bytes = 4)
    (_hOuterRepr :
      l.backendRepr = .scalar (.initialized (.int 32 false) ⟨1, scalarModulus 4 - 1⟩))
    (hFLookup : LayoutTable.lookup layouts fIdx = some fl)
    (hFInhab : fl.isUninhabited = false)
    (hFVar : fl.variants = .single innerVarIdx)
    (hFFields : fl.fields = .primitive)
    (hFSz : fl.size.bytes = 4)
    (hFRepr :
      fl.backendRepr = .scalar (.initialized (.int 32 false) ⟨0, scalarModulus 4 - 1⟩)) :
    wrappingRangeContains ⟨1, scalarModulus 4 - 1⟩ 0 = false ∧
    decodeValueFromBytes defaultCodecFuel layouts
        { kind := .adt defPath [], layoutIdx := idx } (zeroInitBytes 4) =
      some (.aggregate variantIdx [.scalar ⟨0, 4⟩]) ∧
    IsFromZeros layouts { kind := .adt defPath [], layoutIdx := idx } := by
  have hDec :
      decodeValueFromBytes defaultCodecFuel layouts
          { kind := .adt defPath [], layoutIdx := idx } (zeroInitBytes 4) =
        some (.aggregate variantIdx [.scalar ⟨0, 4⟩]) := by
    have hEq := adt_fieldLayout_path_inner_primitive_scalarLayout_decode_encode_eq
      layouts defPath [] idx fIdx l fl variantIdx innerVarIdx 32 memoryOrder false
      ⟨0, scalarModulus 4 - 1⟩ rfl hLookup hInhab hVar hFields hFieldLayouts
      hFLookup hFInhab hFVar hFFields (by omega) hFRepr (by rw [hSz]; rfl) (by rw [hSz])
      0 none (by rw [hSz]; decide)
    rw [hSz] at hEq
    exact hEq
  have hSize : rigidTyByteSize layouts { kind := .adt defPath [], layoutIdx := idx } = some 4 := by
    simp [rigidTyByteSize, hLookup, hSz]
  exact ⟨rfl, hDec, ⟨4, _, hSize, hDec⟩⟩

/--
Every inhabited single-variant `.primitive` ADT (`l.variants = .single variantIdx`,
`l.fields = .primitive`) satisfies `IsIntoBytes`: its encoder only accepts `.scalar sv`
with `sv.sizeBytes = l.size.bytes` and emits `l.size.bytes` initialized bytes via
`encodeScalarBytes`. The encoder does not check the recorded scalar niche, so
`IsIntoBytes` here is only about length and initialization. `.primitive` is the
layout shape of scalar fields decoded through `l.fieldLayouts` and of the
scalar-niche models of this section. Captured `NonZero<T>` and multi-variant enum
layouts are `.arbitrary` / `.multiple` instead; see the Section 6.4 note and
`adt_multiple_enum_fieldless_isIntoBytes`.
-/
theorem adt_primitive_isIntoBytes
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive) :
    IsIntoBytes layouts { kind := .adt defPath args, layoutIdx := idx } := by
  refine ⟨l.size.bytes, by simp [rigidTyByteSize, hLookup], ?_⟩
  intro v bs hEnc
  unfold defaultCodecFuel encodeValueToBytes at hEnc
  dsimp only at hEnc
  rw [hLookup] at hEnc
  dsimp only at hEnc
  rw [hInhab, hVar] at hEnc
  dsimp only at hEnc
  cases v with
  | scalar sv =>
    rw [hFields] at hEnc
    dsimp only at hEnc
    cases hEq : Nat.beq sv.sizeBytes l.size.bytes <;> rw [hEq] at hEnc
    · nomatch hEnc
    · have hSvSz : sv.sizeBytes = l.size.bytes := Nat.eq_of_beq_eq_true hEq
      have ⟨hLen, hInit⟩ := encodeScalarBytes_length_and_init sv none bs hEnc
      exact ⟨hSvSz ▸ hLen, hInit⟩
  | unit | ptr _ _ | aggregate _ _ | uninit =>
    rw [hFields] at hEnc
    nomatch hEnc

/--
`IsTryFromBytes` on the `l.fieldLayouts = [fIdx]` wrapper path when the inner field layout
`fl` at `fIdx` is a `.primitive` scalar-niche layout (`ScalarLayout.initialized (.int bitsWidth signed) validRange`):
every decoded value has the form `.aggregate variantIdx [.scalar sv]` with
`sv.sizeBytes = l.size.bytes`, `sv.bits < scalarModulus l.size.bytes`, and
`wrappingRangeContains validRange sv.bits = true`.
-/
theorem adt_fieldLayout_path_inner_primitive_isTryFromBytes
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx fIdx : LayoutIdx)
    (l fl : TypeLayout) (variantIdx innerVarIdx bitsWidth : Nat) (memoryOrder : List Nat)
    (signed : Bool) (validRange : WrappingRange)
    (hArgsNe1 : Nat.beq (length args) 1 = false)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hFieldLayouts : l.fieldLayouts = [fIdx])
    (hFLookup : LayoutTable.lookup layouts fIdx = some fl)
    (hFInhab : fl.isUninhabited = false)
    (hFVar : fl.variants = .single innerVarIdx)
    (hFFields : fl.fields = .primitive)
    (hFSz : fl.size.bytes = l.size.bytes)
    (hFRepr : fl.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes) :
    IsTryFromBytes layouts { kind := .adt defPath args, layoutIdx := idx }
      (fun v =>
        ∃ sv : ScalarVal,
          v = .aggregate variantIdx [.scalar sv] ∧
          sv.sizeBytes = l.size.bytes ∧
          sv.bits < scalarModulus l.size.bytes ∧
          wrappingRangeContains validRange sv.bits = true) := by
  refine ⟨l.size.bytes, by simp [rigidTyByteSize, hLookup], ?_⟩
  intro bs v hDec
  rw [show defaultCodecFuel = 15 + 1 from rfl] at hDec
  unfold decodeValueFromBytes at hDec
  dsimp only at hDec
  rw [hLookup] at hDec
  dsimp only at hDec
  rw [hInhab] at hDec
  cases hLen : Nat.beq (length bs) l.size.bytes <;> rw [hLen] at hDec
  · nomatch hDec
  · dsimp only [Bool.not, Bool.or] at hDec
    rw [hVar, hFields, hFieldLayouts] at hDec
    dsimp only at hDec
    have hArgsBeq : Nat.beq (length args) (length ([{ bytes := 0 }] : List Size)) = false := hArgsNe1
    have hFlBeq : Nat.beq (length ([fIdx] : List Nat)) (length ([{ bytes := 0 }] : List Size)) = true := rfl
    rw [hArgsBeq, hFlBeq] at hDec
    dsimp only [decodeFieldsByLayoutIdxs] at hDec
    rw [hFLookup] at hDec
    dsimp only at hDec
    have hBsLen : length bs = l.size.bytes := Nat.eq_of_beq_eq_true hLen
    rw [hFSz, sliceAbstractBytes_zero_full bs l.size.bytes hBsLen] at hDec
    dsimp only at hDec
    have hFNz : Nat.beq fl.size.bytes 0 = false := hFSz.symm ▸ hNz
    have hFWidth : primitiveKindByteWidth (.int bitsWidth signed) = some fl.size.bytes :=
      hFSz.symm ▸ hWidth
    rw [decodeValueFromBytes_adt_primitive_scalarLayout 14 layouts "" [] fIdx fl innerVarIdx
          (.initialized (.int bitsWidth signed) validRange)
          hFLookup hFInhab hFVar hFFields hFRepr hFNz hFWidth,
        decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange fl.size.bytes bs hFWidth,
        hFSz, hLen] at hDec
    dsimp only at hDec
    cases hSc : decodeScalarBytes bs false <;> rw [hSc] at hDec
    · nomatch hDec
    case some pair =>
      rcases pair with ⟨sv, prov⟩
      dsimp only at hDec
      cases hRange : wrappingRangeContains validRange sv.bits <;> rw [hRange] at hDec
      · nomatch hDec
      · dsimp only at hDec
        injection hDec with hV
        have ⟨hSvSz, hSvLt⟩ := decodeScalarBytes_bits_lt bs false sv prov hSc
        rw [hBsLen] at hSvSz hSvLt
        exact ⟨sv, hV.symm, hSvSz, hSvLt, hRange⟩

/--
On the `l.fieldLayouts = [fIdx]` wrapper path, if the inner `.primitive` field layout `fl`
excludes `0` from `validRange` (`wrappingRangeContains validRange 0 = false`, e.g. `NonZero*`),
then the outer ADT rejects all-zero bytes (`¬ IsFromZeros`).
-/
theorem adt_fieldLayout_path_inner_primitive_not_isFromZeros
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx fIdx : LayoutIdx)
    (l fl : TypeLayout) (variantIdx innerVarIdx bitsWidth : Nat) (memoryOrder : List Nat)
    (signed : Bool) (validRange : WrappingRange)
    (hArgsNe1 : Nat.beq (length args) 1 = false)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hFieldLayouts : l.fieldLayouts = [fIdx])
    (hFLookup : LayoutTable.lookup layouts fIdx = some fl)
    (hFInhab : fl.isUninhabited = false)
    (hFVar : fl.variants = .single innerVarIdx)
    (hFFields : fl.fields = .primitive)
    (hFSz : fl.size.bytes = l.size.bytes)
    (hFRepr : fl.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (hZeroInvalid : wrappingRangeContains validRange 0 = false) :
    ¬ IsFromZeros layouts { kind := .adt defPath args, layoutIdx := idx } := by
  rintro ⟨sz, v, hSz, hDec⟩
  simp [rigidTyByteSize, hLookup] at hSz
  subst hSz
  have hTry := adt_fieldLayout_path_inner_primitive_isTryFromBytes
    layouts defPath args idx fIdx l fl variantIdx innerVarIdx bitsWidth memoryOrder signed
    validRange hArgsNe1 hLookup hInhab hVar hFields hFieldLayouts hFLookup hFInhab hFVar
    hFFields hFSz hFRepr hNz hWidth
  rcases hTry with ⟨_, _, hPred⟩
  rcases hPred (zeroInitBytes l.size.bytes) v hDec with ⟨sv, _, _, _, hRange⟩
  rw [show defaultCodecFuel = 15 + 1 from rfl] at hDec
  unfold decodeValueFromBytes at hDec
  dsimp only at hDec
  rw [hLookup] at hDec
  dsimp only at hDec
  have hBeqLen : Nat.beq (length (zeroInitBytes l.size.bytes)) l.size.bytes = true := by
    rw [length_zeroInitBytes]; exact Nat.beq_refl _
  rw [hInhab, hBeqLen] at hDec
  dsimp only [Bool.not, Bool.or] at hDec
  rw [hVar, hFields, hFieldLayouts] at hDec
  dsimp only at hDec
  have hArgsBeq : Nat.beq (length args) (length ([{ bytes := 0 }] : List Size)) = false := hArgsNe1
  have hFlBeq : Nat.beq (length ([fIdx] : List Nat)) (length ([{ bytes := 0 }] : List Size)) = true := rfl
  rw [hArgsBeq, hFlBeq] at hDec
  dsimp only [decodeFieldsByLayoutIdxs] at hDec
  rw [hFLookup] at hDec
  dsimp only at hDec
  rw [hFSz, sliceAbstractBytes_zero_full (zeroInitBytes l.size.bytes) l.size.bytes
        (length_zeroInitBytes l.size.bytes)] at hDec
  dsimp only at hDec
  have hFNz : Nat.beq fl.size.bytes 0 = false := hFSz.symm ▸ hNz
  have hFWidth : primitiveKindByteWidth (.int bitsWidth signed) = some fl.size.bytes :=
    hFSz.symm ▸ hWidth
  rw [decodeValueFromBytes_adt_primitive_scalarLayout 14 layouts "" [] fIdx fl innerVarIdx
        (.initialized (.int bitsWidth signed) validRange)
        hFLookup hFInhab hFVar hFFields hFRepr hFNz hFWidth,
      decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange fl.size.bytes
        (zeroInitBytes l.size.bytes) hFWidth,
      hFSz, hBeqLen] at hDec
  dsimp only at hDec
  rw [decodeScalarBytes_zeroInitBytes l.size.bytes false hNz] at hDec
  dsimp only at hDec
  rw [hZeroInvalid] at hDec
  nomatch hDec

/--
**Divergence (layout certificates ignore backend scalar niches).**
`checkFromBytes` inspects only field kinds and field offsets, never
`l.backendRepr`. On a `NonZero<u32>`-shaped layout carried by the monomorphized
type `.adt defPath [.uint .u32]`, it therefore certifies `FromBytes` even though
the layout records the niche `⟨1, 2^32 - 1⟩`. This agrees with `Trusted`'s
decoder on the type-argument path
(`adt_generic_nonZero_typeArg_path_niche_unenforced`), but not with Rust, where
`NonZero<u32>` is not `FromBytes`. A `checkFromBytes` certificate thus
establishes `FromBytes` only relative to `Trusted`'s decoder.
-/
theorem checkFromBytes_generic_nonZero_ignores_niche
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hSz : l.size.bytes = 4)
    (_hRepr : l.backendRepr = .scalar (.initialized (.int 32 false) ⟨1, scalarModulus 4 - 1⟩)) :
    checkFromBytes layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } = true ∧
    IsFromBytes layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } := by
  have hCheck :
      checkFromBytes layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } = true := by
    rcases l with ⟨⟨sb⟩, lAlign, lRepr, lFields, lVariants, lUninhabited, lFieldLayouts⟩
    dsimp only at hInhab hVar hFields hSz
    subst hInhab hVar hFields hSz
    unfold checkFromBytes checkAdtContiguousLayout
    dsimp only
    rw [hLookup]
    rfl
  exact ⟨hCheck, checkFromBytes_sound layouts _ hCheck⟩

/--
`true` when `decodeScalarLayoutBytesNoForge sl` decodes every initialized
provenance-free image of `sl`'s byte width: the width is positive and, for an
initialized layout, the valid range starts at `0` and reaches the largest bit
pattern of that width, so neither a niche nor the `char` check applies.
-/
def scalarLayoutCoversWidth (sl : ScalarLayout) (ptrBytes : Nat := 8) : Bool :=
  match scalarLayoutByteWidth sl ptrBytes with
  | none => false
  | some w =>
    Nat.blt 0 w &&
      match sl with
      | .initialized _ vr => Nat.beq vr.start 0 && Nat.ble (scalarModulus w - 1) vr.end_
      | .union _ => true

/--
Decidable check that `l.backendRepr` imposes no scalar `validRange` niche: a
`.scalar (.initialized _ validRange)` backend must accept every bit pattern of
`l.size.bytes` bytes (`validRange.start = 0` and
`scalarModulus l.size.bytes - 1 ≤ validRange.end_`), and each half of a
`.scalarPair` backend must accept every bit pattern of its own width
(`scalarLayoutCoversWidth`). Checking only the start of each half would accept a
pair with a niche at the high end, such as a `NonMax` half, which Stage-1 decoding
enforces (`checkBackendReprFullRange_scalarPair_nonMax`).
-/
def checkBackendReprFullRange (l : TypeLayout) (ptrBytes : Nat := 8) : Bool :=
  match l.backendRepr with
  | .scalar (.initialized _ validRange) =>
    (validRange.start == 0) && Nat.ble (scalarModulus l.size.bytes - 1) validRange.end_
  | .scalarPair s0 s1 =>
    scalarLayoutCoversWidth s0 ptrBytes && scalarLayoutCoversWidth s1 ptrBytes
  | _ => true

/--
Whenever `checkBackendReprFullRange l = true` and
`l.backendRepr = .scalar (.initialized pk validRange)`,
every bit pattern `bits < scalarModulus l.size.bytes` lies inside `validRange`.
-/
theorem checkBackendReprFullRange_implies_wrappingRangeContains
    (l : TypeLayout) (pk : PrimitiveKind) (validRange : WrappingRange) (bits : Nat)
    (hFull : checkBackendReprFullRange l = true)
    (hRepr : l.backendRepr = .scalar (.initialized pk validRange))
    (hBits : bits < scalarModulus l.size.bytes) :
    wrappingRangeContains validRange bits = true := by
  unfold checkBackendReprFullRange at hFull
  rw [hRepr] at hFull
  dsimp only at hFull
  simp only [Bool.and_eq_true, beq_iff_eq] at hFull
  rcases hFull with ⟨hStart, hEndBle⟩
  have hEndLe : scalarModulus l.size.bytes - 1 ≤ validRange.end_ :=
    Nat.le_of_ble_eq_true hEndBle
  rcases validRange with ⟨start, end_⟩
  dsimp only at hStart hEndLe
  subst hStart
  exact (wrappingRangeContains_zero_max_iff end_ bits).mpr (by omega)

/--
Niche-aware decidable certificate checker for `FromBytes`: requires both
`checkFromBytes layouts ty = true` and (when `ty.kind = .adt _ _`)
`checkBackendReprFullRange l = true`, rejecting `NonZero<T>` and other
niche-carrying wrapper structs even when monomorphized with unconstrained type
arguments.
-/
def checkFromBytesNicheAware (layouts : LayoutTable) (ty : Ty) : Bool :=
  checkFromBytes layouts ty &&
    match ty.kind with
    | .adt _ _ =>
      match LayoutTable.lookup layouts ty.layoutIdx with
      | some l => checkBackendReprFullRange l (layoutPointerBytes layouts)
      | none => false
    | _ => true

theorem checkFromBytesNicheAware_implies_checkFromBytes
    (layouts : LayoutTable) (ty : Ty)
    (h : checkFromBytesNicheAware layouts ty = true) :
    checkFromBytes layouts ty = true := by
  unfold checkFromBytesNicheAware at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem checkFromBytesNicheAware_sound
    (layouts : LayoutTable) (ty : Ty)
    (h : checkFromBytesNicheAware layouts ty = true) :
    IsFromBytes layouts ty :=
  checkFromBytes_sound layouts ty (checkFromBytesNicheAware_implies_checkFromBytes layouts ty h)

/--
Unlike `checkFromBytes`, `checkFromBytesNicheAware` rejects the `NonZero<u32>`-shaped
layout carried by `.adt defPath [.uint .u32]` because `l.backendRepr` has
`validRange.start = 1 ≠ 0`.
-/
theorem checkFromBytesNicheAware_rejects_generic_nonZero
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hRepr : l.backendRepr = .scalar (.initialized (.int 32 false) ⟨1, scalarModulus 4 - 1⟩)) :
    checkFromBytesNicheAware layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } =
      false := by
  unfold checkFromBytesNicheAware checkBackendReprFullRange
  dsimp only
  rw [hLookup]
  dsimp only
  rw [hRepr]
  simp

/-! ## 7. Stage-1 Executed Decoder Bridges

Sections 2-6 model the `zerocopy` traits against the legacy layout-free decoder
`decodeValueFromBytes`. The decoder that `Trusted` executes for typed loads,
union reads, and transmutes (`evalByteCast`) is the Stage-1 decoder
`decodeTypedValueFromBytes`. It differs in ways that matter for bit validity:
- it rejects pointer provenance in integer, `bool`, and `char` images and in
  single-variant scalar wrappers, so its trait models (`IsTryFromBytesTyped`,
  `IsFromZerosTyped`, `IsFromBytesTyped`) quantify over provenance-free images;
  multi-variant enums still reach the legacy decoder, which accepts provenance
  in tag bytes (`adt_multiple_enum_stage1_accepts_tag_provenance`);
- it decodes an ADT by its `l.fieldLayouts` or, when those do not match the
  field offsets, by its backend scalars (`decodeScalarLayoutBytesNoForge`) or
  raw field spans, never by its type arguments, so it enforces backend scalar
  niches for every `args` (`adt_generic_nonZero_typeArg_stage1_niche_enforced`);
- `decodeScalarLayoutBytesNoForge` additionally rejects UTF-16 surrogates on
  `char`-shaped 4-byte layouts (`decodeScalarLayoutBytesNoForge_charLayout_iff`).
`checkFromBytesNicheAware` is sound for Stage-1 decoding together with the
layout-side companion `checkStage1Decodable`
(`checkFromBytesNicheAware_stage1_sound`), but not on its own
(`checkFromBytesNicheAware_ignores_fieldLayouts`).

`tests/mir/BitValidityStage1Tests.lean` instantiates these theorems on a
concrete layout table, which shows that their hypotheses are satisfiable.
-/


/-! ### 7.1 Stage-1 Trait Models and Provenance-Free Byte Images -/

/--
Stage-1 model of `zerocopy::TryFromBytes`: every value that the executed decoder
`decodeTypedValueFromBytes` produces at `ty` satisfies `validPred`.
-/
def IsTryFromBytesTyped
    (layouts : LayoutTable) (ty : Ty)
    (validPred : Value → Prop := fun _ => True) : Prop :=
  ∃ sz,
    rigidTyByteSize layouts ty = some sz ∧
    ∀ bs v,
      decodeTypedValueFromBytes defaultCodecFuel layouts ty bs = some v →
      validPred v

/-- Stage-1 model of `zerocopy::FromZeros`. -/
def IsFromZerosTyped (layouts : LayoutTable) (ty : Ty) : Prop :=
  ∃ sz v,
    rigidTyByteSize layouts ty = some sz ∧
    decodeTypedValueFromBytes defaultCodecFuel layouts ty (zeroInitBytes sz) = some v

/--
Stage-1 model of `zerocopy::FromBytes`: every initialized, provenance-free byte
image of the type's size decodes. The executed decoder rejects pointer
provenance in non-pointer bytes, so images that carry provenance are excluded.
-/
def IsFromBytesTyped (layouts : LayoutTable) (ty : Ty) : Prop :=
  ∃ sz,
    rigidTyByteSize layouts ty = some sz ∧
    ∀ bs,
      length bs = sz →
      allBytesInitialized bs = true →
      abstractBytesHaveProv bs = false →
      ∃ v, decodeTypedValueFromBytes defaultCodecFuel layouts ty bs = some v

@[simp]
theorem abstractBytesHaveProv_nil : abstractBytesHaveProv [] = false := rfl

@[simp]
theorem abstractBytesHaveProv_uninit_cons (rest : List AbstractByte) :
    abstractBytesHaveProv (.uninit :: rest) = abstractBytesHaveProv rest := rfl

@[simp]
theorem abstractBytesHaveProv_init_none_cons (b : UInt8) (rest : List AbstractByte) :
    abstractBytesHaveProv (.init b none :: rest) = abstractBytesHaveProv rest := rfl

@[simp]
theorem abstractBytesHaveProv_init_some_cons
    (b : UInt8) (pv : PtrByteFrag) (rest : List AbstractByte) :
    abstractBytesHaveProv (.init b (some pv) :: rest) = true := rfl

@[simp]
theorem abstractBytesHaveProv_zeroInitBytes :
    ∀ n : Nat, abstractBytesHaveProv (zeroInitBytes n) = false
  | 0 => rfl
  | k + 1 => abstractBytesHaveProv_zeroInitBytes k

@[simp]
theorem abstractBytesHaveProv_encodeLittleEndianBytes_none :
    ∀ n bits : Nat, abstractBytesHaveProv (encodeLittleEndianBytes bits n none) = false
  | 0, _ => rfl
  | k + 1, bits => abstractBytesHaveProv_encodeLittleEndianBytes_none k (bits / 256)

theorem abstractBytesHaveProv_append :
    ∀ xs ys : List AbstractByte,
      abstractBytesHaveProv (xs ++ ys) =
        (abstractBytesHaveProv xs || abstractBytesHaveProv ys)
  | [], _ => rfl
  | .uninit :: xs, ys => abstractBytesHaveProv_append xs ys
  | .init _ none :: xs, ys => abstractBytesHaveProv_append xs ys
  | .init _ (some _) :: _, _ => rfl

theorem abstractBytesHaveProv_take
    (n : Nat) {bs : List AbstractByte} (h : abstractBytesHaveProv bs = false) :
    abstractBytesHaveProv (bs.take n) = false := by
  have hSplit := abstractBytesHaveProv_append (bs.take n) (bs.drop n)
  rw [List.take_append_drop, h] at hSplit
  cases hT : abstractBytesHaveProv (bs.take n)
  · rfl
  · rw [hT] at hSplit; nomatch hSplit

theorem abstractBytesHaveProv_drop
    (n : Nat) {bs : List AbstractByte} (h : abstractBytesHaveProv bs = false) :
    abstractBytesHaveProv (bs.drop n) = false := by
  have hSplit := abstractBytesHaveProv_append (bs.take n) (bs.drop n)
  rw [List.take_append_drop, h] at hSplit
  cases hD : abstractBytesHaveProv (bs.drop n)
  · rfl
  · rw [hD, Bool.or_true] at hSplit; nomatch hSplit

theorem abstractBytesHaveProv_sliceAbstractBytes
    {bs slice : List AbstractByte} {off len : Nat}
    (h : abstractBytesHaveProv bs = false)
    (hSlice : sliceAbstractBytes bs off len = some slice) :
    abstractBytesHaveProv slice = false := by
  unfold sliceAbstractBytes at hSlice
  cases hBle : Nat.ble (Nat.add off len) (length bs) <;> rw [hBle] at hSlice
  · nomatch hSlice
  · injection hSlice with hEq
    subst hEq
    rw [takeAbstractBytes_eq_take, dropAbstractBytes_eq_drop]
    exact abstractBytesHaveProv_take len (abstractBytesHaveProv_drop off h)

theorem isFromBytesTyped_implies_isFromZerosTyped
    (layouts : LayoutTable) (ty : Ty) (h : IsFromBytesTyped layouts ty) :
    IsFromZerosTyped layouts ty := by
  rcases h with ⟨sz, hsz, hdec⟩
  rcases hdec (zeroInitBytes sz) (length_zeroInitBytes sz)
    (allBytesInitialized_zeroInitBytes sz) (abstractBytesHaveProv_zeroInitBytes sz)
    with ⟨v, hv⟩
  exact ⟨sz, v, hsz, hv⟩

theorem isFromBytesTyped_implies_isTryFromBytesTyped
    (layouts : LayoutTable) (ty : Ty) (h : IsFromBytesTyped layouts ty) :
    IsTryFromBytesTyped layouts ty := by
  rcases h with ⟨sz, hsz, _⟩
  exact ⟨sz, hsz, fun _ _ _ => trivial⟩

/-! ### 7.2 `decodeScalarLayoutBytesNoForge` on Provenance-Free Bytes -/

/-- An intact pointer image (`abstractBytesUniformProv`) carries provenance. -/
theorem abstractBytesHaveProv_of_abstractBytesUniformProv
    {bs : List AbstractByte} (h : abstractBytesUniformProv bs = true) :
    abstractBytesHaveProv bs = true := by
  cases bs with
  | nil => nomatch h
  | cons b rest =>
    cases b with
    | uninit => nomatch h
    | init d p =>
      cases p with
      | none => nomatch h
      | some pv => rfl

/-- A provenance-free byte image never yields coherent pointer provenance. -/
theorem abstractBytesCoherentPtrProv?_none_of_provFree
    {bs : List AbstractByte} (h : abstractBytesHaveProv bs = false) :
    abstractBytesCoherentPtrProv? bs = none := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    cases b with
    | uninit => rfl
    | init d p =>
      cases p with
      | none => rfl
      | some pv => nomatch h

/-- A provenance-free byte image is never an intact pointer image. -/
theorem abstractBytesUniformProv_eq_false_of_provFree
    {bs : List AbstractByte} (h : abstractBytesHaveProv bs = false) :
    abstractBytesUniformProv bs = false := by
  cases hU : abstractBytesUniformProv bs
  · rfl
  · rw [abstractBytesHaveProv_of_abstractBytesUniformProv hU] at h
    nomatch h

/--
Closed form of `decodeScalarLayoutBytesNoForge` at an initialized non-pointer
scalar layout on provenance-free bytes: the legacy length, initialization, and
`validRange` checks, followed by a Unicode-scalar check (`isValidCharCode`) on
4-byte images under the `char` valid range `0..=0x10FFFF`.
-/
theorem decodeScalarLayoutBytesNoForge_initialized_nonPtr_eq
    (pk : PrimitiveKind) (vr : WrappingRange) (sz : Nat) (bs : List AbstractByte)
    (hNonPtr : ∀ a, pk ≠ .pointer a)
    (hWidth : primitiveKindByteWidth pk = some sz)
    (hProv : abstractBytesHaveProv bs = false) :
    decodeScalarLayoutBytesNoForge (.initialized pk vr) bs =
      match Nat.beq (length bs) sz with
      | false => none
      | true =>
        match decodeScalarBytes bs false with
        | none => none
        | some (sv, _) =>
          match wrappingRangeContains vr sv.bits with
          | false => none
          | true =>
            match
              Bool.and (Nat.beq sv.sizeBytes 4)
                (Bool.and (Nat.beq vr.start 0) (Nat.beq vr.end_ 0x10FFFF))
            with
            | true =>
              match isValidCharCode sv.bits with
              | true => some (.scalar sv)
              | false => none
            | false => some (.scalar sv) := by
  cases pk with
  | pointer a => exact absurd rfl (hNonPtr a)
  | int b s =>
    unfold decodeScalarLayoutBytesNoForge
    simp only [scalarLayoutByteWidth, hWidth]
    cases Nat.beq (length bs) sz <;> simp only [hProv] <;> rfl
  | float b =>
    unfold decodeScalarLayoutBytesNoForge
    simp only [scalarLayoutByteWidth, hWidth]
    cases Nat.beq (length bs) sz <;> simp only [hProv] <;> rfl

/--
Off the `char` valid range, `decodeScalarLayoutBytesNoForge` at an initialized
non-pointer scalar layout agrees with the legacy `decodeScalarLayoutBytes` on
every provenance-free byte image.
-/
theorem decodeScalarLayoutBytesNoForge_initialized_nonPtr_eq_legacy
    (pk : PrimitiveKind) (vr : WrappingRange) (sz : Nat) (bs : List AbstractByte)
    (hNonPtr : ∀ a, pk ≠ .pointer a)
    (hWidth : primitiveKindByteWidth pk = some sz)
    (hProv : abstractBytesHaveProv bs = false)
    (hNotChar : Bool.and (Nat.beq vr.start 0) (Nat.beq vr.end_ 0x10FFFF) = false) :
    decodeScalarLayoutBytesNoForge (.initialized pk vr) bs =
      decodeScalarLayoutBytes (.initialized pk vr) bs := by
  rw [decodeScalarLayoutBytesNoForge_initialized_nonPtr_eq pk vr sz bs hNonPtr hWidth hProv]
  simp only [hNotChar, Bool.and_false]
  cases pk with
  | pointer a => exact absurd rfl (hNonPtr a)
  | int b s =>
    unfold decodeScalarLayoutBytes
    simp only [scalarLayoutByteWidth, hWidth]
    rfl
  | float b =>
    unfold decodeScalarLayoutBytes
    simp only [scalarLayoutByteWidth, hWidth]
    rfl

/--
`decodeScalarLayoutBytesNoForge` rejects every image that carries pointer
provenance at an initialized non-pointer scalar layout, unlike the legacy
`decodeScalarLayoutBytes`, which ignores provenance there.
-/
theorem decodeScalarLayoutBytesNoForge_initialized_nonPtr_of_haveProv
    (pk : PrimitiveKind) (vr : WrappingRange) (bs : List AbstractByte)
    (hNonPtr : ∀ a, pk ≠ .pointer a)
    (hProv : abstractBytesHaveProv bs = true) :
    decodeScalarLayoutBytesNoForge (.initialized pk vr) bs = none := by
  cases pk with
  | pointer a => exact absurd rfl (hNonPtr a)
  | int b s =>
    unfold decodeScalarLayoutBytesNoForge
    cases scalarLayoutByteWidth (.initialized (.int b s) vr) with
    | none => rfl
    | some sz => simp only [hProv]; split <;> rfl
  | float b =>
    unfold decodeScalarLayoutBytesNoForge
    cases scalarLayoutByteWidth (.initialized (.float b) vr) with
    | none => rfl
    | some sz => simp only [hProv]; split <;> rfl

/--
**Valid-range enforcement.** Every value that `decodeScalarLayoutBytesNoForge`
produces at an initialized non-pointer scalar layout from provenance-free bytes
is a scalar of the layout's width whose bit pattern lies in `vr`, and is a
Unicode scalar value when the layout is `char`-shaped.
-/
theorem decodeScalarLayoutBytesNoForge_initialized_nonPtr_some_imp
    (pk : PrimitiveKind) (vr : WrappingRange) (sz : Nat) (bs : List AbstractByte)
    (v : Value)
    (hNonPtr : ∀ a, pk ≠ .pointer a)
    (hWidth : primitiveKindByteWidth pk = some sz)
    (hProv : abstractBytesHaveProv bs = false)
    (hDec : decodeScalarLayoutBytesNoForge (.initialized pk vr) bs = some v) :
    ∃ sv : ScalarVal,
      v = .scalar sv ∧ length bs = sz ∧ sv.sizeBytes = sz ∧ sv.bits < scalarModulus sz ∧
      wrappingRangeContains vr sv.bits = true ∧
      (Bool.and (Nat.beq sz 4) (Bool.and (Nat.beq vr.start 0) (Nat.beq vr.end_ 0x10FFFF)) =
          true →
        isValidCharCode sv.bits = true) := by
  rw [decodeScalarLayoutBytesNoForge_initialized_nonPtr_eq pk vr sz bs hNonPtr hWidth hProv]
    at hDec
  cases hLen : Nat.beq (length bs) sz <;> rw [hLen] at hDec
  · nomatch hDec
  have hLenEq : length bs = sz := Nat.eq_of_beq_eq_true hLen
  dsimp only at hDec
  cases hSc : decodeScalarBytes bs false <;> rw [hSc] at hDec
  · nomatch hDec
  case some pair =>
    rcases pair with ⟨sv, prov⟩
    have ⟨hSvSz, hSvLt⟩ := decodeScalarBytes_bits_lt bs false sv prov hSc
    rw [hLenEq] at hSvSz hSvLt
    dsimp only at hDec
    cases hR : wrappingRangeContains vr sv.bits <;> rw [hR] at hDec
    · nomatch hDec
    dsimp only at hDec
    rw [hSvSz] at hDec
    cases hC : Bool.and (Nat.beq sz 4) (Bool.and (Nat.beq vr.start 0) (Nat.beq vr.end_ 0x10FFFF))
      <;> rw [hC] at hDec
    · dsimp only at hDec
      injection hDec with hV
      exact ⟨sv, hV.symm, hLenEq, hSvSz, hSvLt, hR, fun h => nomatch h⟩
    · dsimp only at hDec
      cases hCh : isValidCharCode sv.bits <;> rw [hCh] at hDec
      · nomatch hDec
      · dsimp only at hDec
        injection hDec with hV
        exact ⟨sv, hV.symm, hLenEq, hSvSz, hSvLt, hR, fun _ => hCh⟩

/--
**`char` surrogate rejection.** At the 4-byte `char`-shaped scalar layout
(`validRange = 0..=0x10FFFF`), `decodeScalarLayoutBytesNoForge` rejects every
provenance-free UTF-16 surrogate image `0xD800..=0xDFFF`, which the legacy
`decodeScalarLayoutBytes` accepts, and accepts every Unicode scalar value.
-/
theorem decodeScalarLayoutBytesNoForge_charLayout_iff
    (signed : Bool) (bits : Nat) (hBits : bits < scalarModulus 4) :
    (decodeScalarLayoutBytesNoForge (.initialized (.int 32 signed) ⟨0, 0x10FFFF⟩)
        (encodeLittleEndianBytes bits 4 none) =
      match Bool.and (Nat.ble bits 0x10FFFF) (isValidCharCode bits) with
      | true => some (.scalar ⟨bits, 4⟩)
      | false => none) ∧
    (0xD800 ≤ bits → bits ≤ 0xDFFF →
      decodeScalarLayoutBytesNoForge (.initialized (.int 32 signed) ⟨0, 0x10FFFF⟩)
          (encodeLittleEndianBytes bits 4 none) = none ∧
      decodeScalarLayoutBytes (.initialized (.int 32 signed) ⟨0, 0x10FFFF⟩)
          (encodeLittleEndianBytes bits 4 none) = some (.scalar ⟨bits, 4⟩)) := by
  have hDecS := decodeScalarBytes_encodeLittleEndianBytes_of_lt 4 bits none false
    (by decide) hBits
  have hLen : Nat.beq (length (encodeLittleEndianBytes bits 4 none)) 4 = true := by
    rw [length_encodeLittleEndianBytes]; rfl
  have hEq := decodeScalarLayoutBytesNoForge_initialized_nonPtr_eq (.int 32 signed)
    ⟨0, 0x10FFFF⟩ 4 (encodeLittleEndianBytes bits 4 none) (fun _ h => nomatch h) rfl
    (abstractBytesHaveProv_encodeLittleEndianBytes_none 4 bits)
  rw [hLen, hDecS] at hEq
  dsimp only at hEq
  have hRange : wrappingRangeContains ⟨0, 0x10FFFF⟩ bits = Nat.ble bits 0x10FFFF := by
    unfold wrappingRangeContains
    cases Nat.ble bits 0x10FFFF <;> rfl
  rw [hRange] at hEq
  have hFirst :
      decodeScalarLayoutBytesNoForge (.initialized (.int 32 signed) ⟨0, 0x10FFFF⟩)
          (encodeLittleEndianBytes bits 4 none) =
        match Bool.and (Nat.ble bits 0x10FFFF) (isValidCharCode bits) with
        | true => some (.scalar ⟨bits, 4⟩)
        | false => none := by
    rw [hEq]
    cases Nat.ble bits 0x10FFFF <;> cases isValidCharCode bits <;> rfl
  refine ⟨hFirst, fun hLo hHi => ⟨?_, ?_⟩⟩
  · rw [hFirst]
    have hInv : isValidCharCode bits = false := by
      unfold isValidCharCode
      have h1 : Nat.ble 55296 bits = true := Nat.ble_eq_true_of_le hLo
      have h2 : Nat.ble 57344 bits = false := by
        cases h : Nat.ble 57344 bits
        · rfl
        · have := Nat.le_of_ble_eq_true h; omega
      rw [h1, h2]; rfl
    rw [hInv, Bool.and_false]
  · have hLegacy := decodeScalarLayoutBytes_initialized_int_encode_eq 32 signed ⟨0, 0x10FFFF⟩
      4 bits none rfl rfl hBits
    rw [hLegacy, hRange]
    have hLe : Nat.ble bits 0x10FFFF = true := Nat.ble_eq_true_of_le (by omega)
    rw [hLe]

/-- The `char` check of `decodeScalarLayoutBytesNoForge` never fires on a full-width range. -/
theorem noForgeCharGuard_eq_false_of_end
    (vr : WrappingRange) (w szv : Nat) (hSz : szv = w)
    (hEnd : scalarModulus w - 1 ≤ vr.end_) :
    (Nat.beq szv 4 && (Nat.beq vr.start 0 && Nat.beq vr.end_ 0x10FFFF)) = false := by
  cases h4 : Nat.beq szv 4
  · rfl
  · have hW : w = 4 := hSz ▸ Nat.eq_of_beq_eq_true h4
    subst hW
    have hMod : scalarModulus 4 = 4294967296 := rfl
    have hEn : Nat.beq vr.end_ 0x10FFFF = false := by
      cases h : Nat.beq vr.end_ 0x10FFFF
      · rfl
      · have := Nat.eq_of_beq_eq_true h; omega
    rw [hEn]; simp

/--
A scalar layout that covers its width (`scalarLayoutCoversWidth`) decodes every
initialized provenance-free image of that width to a scalar, for every primitive
kind: pointer layouts yield the provenance-less address.
-/
theorem decodeScalarLayoutBytesNoForge_of_coversWidth
    (sl : ScalarLayout) (w : Nat) (bs : List AbstractByte) (ptrBytes : Nat := 8)
    (hCov : scalarLayoutCoversWidth sl ptrBytes = true)
    (hWidth : scalarLayoutByteWidth sl ptrBytes = some w)
    (hLen : length bs = w)
    (hInit : allBytesInitialized bs = true)
    (hProv : abstractBytesHaveProv bs = false) :
    ∃ sv, decodeScalarLayoutBytesNoForge sl bs .strictUcg630Ub ptrBytes = some (.scalar sv) := by
  unfold scalarLayoutCoversWidth at hCov
  rw [hWidth] at hCov
  simp only [Bool.and_eq_true, Nat.blt_eq] at hCov
  obtain ⟨hPos, hRest⟩ := hCov
  have hNz : Nat.beq (length bs) 0 = false := by
    rw [hLen]
    cases w with
    | zero => omega
    | succ k => rfl
  obtain ⟨sv, prov, hSc⟩ := decodeScalarBytes_of_allBytesInitialized bs false hNz hInit
  obtain ⟨bits, hBits⟩ := decodeLittleEndianBits_of_allBytesInitialized bs hInit
  have hSvBits : sv.bits = bits := by
    unfold decodeScalarBytes decodeLittleEndianBytes at hSc
    dsimp only at hSc
    rw [hNz, hBits] at hSc
    dsimp only at hSc
    injection hSc with hPair
    injection hPair with hSv _
    rw [← hSv]
  obtain ⟨hSvSz, hSvLt⟩ := decodeScalarBytes_bits_lt bs false sv prov hSc
  rw [hLen] at hSvSz hSvLt
  have hBeqLen : Nat.beq (length bs) w = true := by rw [hLen]; exact Nat.beq_refl w
  have hCoh : abstractBytesCoherentPtrProv? bs = none :=
    abstractBytesCoherentPtrProv?_none_of_provFree hProv
  refine ⟨sv, ?_⟩
  cases sl with
  | initialized pk vr =>
    dsimp only at hRest
    simp only [Bool.and_eq_true] at hRest
    obtain ⟨hStart, hEnd⟩ := hRest
    have hStart' : vr.start = 0 := Nat.eq_of_beq_eq_true hStart
    have hEnd' : scalarModulus w - 1 ≤ vr.end_ := Nat.le_of_ble_eq_true hEnd
    have hRange : wrappingRangeContains vr sv.bits = true := by
      rcases vr with ⟨st, en⟩
      dsimp only at hStart' hEnd'
      subst hStart'
      exact (wrappingRangeContains_zero_max_iff en sv.bits).mpr (by omega)
    have hChar := noForgeCharGuard_eq_false_of_end vr w sv.sizeBytes hSvSz hEnd'
    unfold decodeScalarLayoutBytesNoForge
    rw [hWidth]
    dsimp only
    rw [hBeqLen]
    cases pk with
    | pointer a =>
      dsimp only
      rw [hBits]
      dsimp only
      rw [hCoh]
      dsimp only
      rw [← hSvBits, hRange]
      have hEqSv : ({ bits := sv.bits, sizeBytes := w } : ScalarInt) = sv := by
        cases sv; simp_all
      rw [hEqSv]
    | int b s =>
      dsimp only
      rw [hProv]
      dsimp only
      rw [hSc]
      dsimp only
      rw [hRange]
      dsimp only
      rw [hChar]
    | float b =>
      dsimp only
      rw [hProv]
      dsimp only
      rw [hSc]
      dsimp only
      rw [hRange]
      dsimp only
      rw [hChar]
  | union pk =>
    unfold decodeScalarLayoutBytesNoForge
    rw [hWidth]
    dsimp only
    rw [hBeqLen]
    cases pk with
    | pointer a =>
      dsimp only
      rw [hBits]
      dsimp only
      rw [hCoh]
      dsimp only
      have hEqSv : ({ bits := bits, sizeBytes := w } : ScalarInt) = sv := by
        cases sv; simp_all
      rw [hEqSv]
    | int b s =>
      dsimp only
      rw [hProv]
      dsimp only
      rw [hSc]
    | float b =>
      dsimp only
      rw [hProv]
      dsimp only
      rw [hSc]

/-! ### 7.3 Stage-1 Base `FromBytes` Kinds -/

/-- Stage-1 decodes unsigned integers with the legacy decoder after rejecting provenance
(on non-32-bit targets for `usize`). -/
theorem decodeTypedValueFromBytes_uint_eq
    (fuel : Nat) (layouts : LayoutTable) (w : UintTy) (idx : LayoutIdx)
    (bs : List AbstractByte)
    (hNot32 : w = .usize → Nat.beq (layoutPointerBytes layouts) 4 = false) :
    decodeTypedValueFromBytes (fuel + 1) layouts { kind := .uint w, layoutIdx := idx } bs =
      match abstractBytesHaveProv bs with
      | true => none
      | false => decodeValueFromBytes (fuel + 1) layouts { kind := .uint w, layoutIdx := idx } bs := by
  cases w with
  | usize =>
    unfold decodeTypedValueFromBytes
    dsimp only
    cases abstractBytesHaveProv bs with
    | true => rfl
    | false => dsimp only; rw [hNot32 rfl]
  | u8 | u16 | u32 | u64 | u128 => rfl

/-- Stage-1 decodes signed integers with the legacy decoder after rejecting provenance
(on non-32-bit targets for `isize`). -/
theorem decodeTypedValueFromBytes_int_eq
    (fuel : Nat) (layouts : LayoutTable) (w : IntTy) (idx : LayoutIdx)
    (bs : List AbstractByte)
    (hNot32 : w = .isize → Nat.beq (layoutPointerBytes layouts) 4 = false) :
    decodeTypedValueFromBytes (fuel + 1) layouts { kind := .int w, layoutIdx := idx } bs =
      match abstractBytesHaveProv bs with
      | true => none
      | false => decodeValueFromBytes (fuel + 1) layouts { kind := .int w, layoutIdx := idx } bs := by
  cases w with
  | isize =>
    unfold decodeTypedValueFromBytes
    dsimp only
    cases abstractBytesHaveProv bs with
    | true => rfl
    | false => dsimp only; rw [hNot32 rfl]
  | i8 | i16 | i32 | i64 | i128 => rfl

/-- Stage-1 decodes `()` with the legacy decoder. -/
theorem decodeTypedValueFromBytes_unit_eq
    (fuel : Nat) (layouts : LayoutTable) (idx : LayoutIdx) (bs : List AbstractByte) :
    decodeTypedValueFromBytes (fuel + 1) layouts { kind := .tuple [], layoutIdx := idx } bs =
      decodeValueFromBytes (fuel + 1) layouts { kind := .tuple [], layoutIdx := idx } bs :=
  rfl

/-- Provenance-aware variant of `decodeArrayChunksWith_of_allBytesInitialized`. -/
theorem decodeArrayChunksWith_of_allBytesInitialized_provFree
    (decodeElem : List AbstractByte → Option Value) (elemSz : Nat)
    (hElem :
      ∀ chunk,
        length chunk = elemSz →
        allBytesInitialized chunk = true →
        abstractBytesHaveProv chunk = false →
        ∃ v, decodeElem chunk = some v) :
    ∀ (n : Nat) (bs : List AbstractByte),
      length bs = elemSz * n →
      allBytesInitialized bs = true →
      abstractBytesHaveProv bs = false →
      ∃ elems, decodeArrayChunksWith decodeElem elemSz n bs = some elems
  | 0, [], _, _, _ => ⟨[], rfl⟩
  | 0, _ :: _, hLen, _, _ => by simp [length] at hLen
  | k + 1, bs, hLen, hInit, hProv => by
    have hMul : elemSz * (k + 1) = elemSz * k + elemSz := Nat.mul_succ elemSz k
    have hLe : elemSz ≤ bs.length := by
      simp [length] at hLen; omega
    have hBle : Nat.ble elemSz (length bs) = true := Nat.ble_eq_true_of_le hLe
    have hChunkLen : length (bs.take elemSz) = elemSz := by
      simp [length, List.length_take]; omega
    have hRestLen : length (bs.drop elemSz) = elemSz * k := by
      simp [length, List.length_drop] at hLen ⊢
      omega
    rcases hElem (bs.take elemSz) hChunkLen (allBytesInitialized_take elemSz hInit)
      (abstractBytesHaveProv_take elemSz hProv) with ⟨v, hV⟩
    rcases decodeArrayChunksWith_of_allBytesInitialized_provFree decodeElem elemSz hElem
      k (bs.drop elemSz) hRestLen (allBytesInitialized_drop elemSz hInit)
      (abstractBytesHaveProv_drop elemSz hProv) with ⟨vs, hVs⟩
    refine ⟨v :: vs, ?_⟩
    unfold decodeArrayChunksWith
    simp [hBle, hV, hVs]

/-- Every unsigned integer type satisfies Stage-1 `FromBytes` (on non-32-bit targets for `usize`). -/
theorem uint_isFromBytesTyped (layouts : LayoutTable) (w : UintTy) (idx : LayoutIdx)
    (hNot32 : w = .usize → Nat.beq (layoutPointerBytes layouts) 4 = false) :
    IsFromBytesTyped layouts { kind := .uint w, layoutIdx := idx } := by
  obtain ⟨sz, hSz, hDec⟩ := uint_isFromBytes layouts w idx
  refine ⟨sz, hSz, fun bs hLen hInit hProv => ?_⟩
  rw [show defaultCodecFuel = 15 + 1 from rfl,
    decodeTypedValueFromBytes_uint_eq 15 layouts w idx bs hNot32, hProv]
  exact hDec bs hLen hInit

/-- Every signed integer type satisfies Stage-1 `FromBytes` (on non-32-bit targets for `isize`). -/
theorem int_isFromBytesTyped (layouts : LayoutTable) (w : IntTy) (idx : LayoutIdx)
    (hNot32 : w = .isize → Nat.beq (layoutPointerBytes layouts) 4 = false) :
    IsFromBytesTyped layouts { kind := .int w, layoutIdx := idx } := by
  obtain ⟨sz, hSz, hDec⟩ := int_isFromBytes layouts w idx
  refine ⟨sz, hSz, fun bs hLen hInit hProv => ?_⟩
  rw [show defaultCodecFuel = 15 + 1 from rfl,
    decodeTypedValueFromBytes_int_eq 15 layouts w idx bs hNot32, hProv]
  exact hDec bs hLen hInit

/-- `()` satisfies Stage-1 `FromBytes`. -/
theorem unit_isFromBytesTyped (layouts : LayoutTable) (idx : LayoutIdx) :
    IsFromBytesTyped layouts { kind := .tuple [], layoutIdx := idx } := by
  obtain ⟨sz, hSz, hDec⟩ := unit_isFromBytes layouts idx
  refine ⟨sz, hSz, fun bs hLen hInit _ => ?_⟩
  rw [show defaultCodecFuel = 15 + 1 from rfl, decodeTypedValueFromBytes_unit_eq]
  exact hDec bs hLen hInit

/--
Layout side condition for Stage-1 decoding of an array kind `k = [T; n]` (or
target-pointer-width integer `usize`/`isize`) at layout index `idx`. When `idx`
resolves to an array layout with element field layouts, Stage-1 decodes
`stride`-byte chunks, so the stride must equal the element kind's byte size; for
`usize`/`isize` (direct or array element), requires a 64-bit target layout table
(`layoutPointerBytes layouts = 8`) matching `rigidTyKindByteSize`.
-/
def arrayLayoutStage1Consistent (layouts : LayoutTable) (k : RigidTy) (idx : LayoutIdx) :
    Bool :=
  match k with
  | .uint .usize => Nat.beq (layoutPointerBytes layouts) 8
  | .int .isize => Nat.beq (layoutPointerBytes layouts) 8
  | .array elemKind _ =>
    let ptrOk : Bool :=
      match elemKind with
      | .uint .usize => Nat.beq (layoutPointerBytes layouts) 8
      | .int .isize => Nat.beq (layoutPointerBytes layouts) 8
      | _ => true
    Bool.and ptrOk
      (match LayoutTable.lookup layouts idx with
       | some { fields := .array stride _, fieldLayouts := _ :: _, .. } =>
         match rigidTyKindByteSize elemKind with
         | some elemSz => Nat.beq stride.bytes elemSz
         | none => false
       | _ => true)
  | _ => true

/-- Stage-1 decodes every initialized provenance-free integer image of the kind's size
(on non-32-bit targets for `usize`/`isize`). -/
theorem decodeTypedValueFromBytes_intKind_anyFuel
    (fuel : Nat) (layouts : LayoutTable) (k : RigidTy) (idx : LayoutIdx) (sz : Nat)
    (hK : (∃ w, k = .uint w) ∨ (∃ w, k = .int w))
    (hSz : rigidTyKindByteSize k = some sz)
    (hNot32 : (k = .uint .usize ∨ k = .int .isize) → Nat.beq (layoutPointerBytes layouts) 4 = false)
    (bs : List AbstractByte) (hLen : length bs = sz)
    (hInit : allBytesInitialized bs = true) (hProv : abstractBytesHaveProv bs = false) :
    ∃ v, decodeTypedValueFromBytes (fuel + 1) layouts { kind := k, layoutIdx := idx } bs =
      some v := by
  rcases hK with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · obtain ⟨sz', hSz', hNz⟩ := uintWidth_targetBytes w
    have hEq : sz' = sz := by
      have h : intCastTargetBytes (.uint w) = some sz := hSz
      rw [hSz'] at h; injection h
    subst hEq
    rw [decodeTypedValueFromBytes_uint_eq fuel layouts w idx bs (fun hw => hNot32 (Or.inl (by rw [hw]))),
      hProv]
    exact uint_decode_anyFuel fuel layouts w idx sz' hSz' hNz bs hLen hInit
  · obtain ⟨sz', hSz', hNz⟩ := intWidth_targetBytes w
    have hEq : sz' = sz := by
      have h : intCastTargetBytes (.int w) = some sz := hSz
      rw [hSz'] at h; injection h
    subst hEq
    rw [decodeTypedValueFromBytes_int_eq fuel layouts w idx bs (fun hw => hNot32 (Or.inr (by rw [hw]))),
      hProv]
    exact int_decode_anyFuel fuel layouts w idx sz' hSz' hNz bs hLen hInit

/--
Homogeneous integer arrays `[uN; n]` / `[iN; n]` satisfy Stage-1 `FromBytes`
whenever their layout entry is consistent with the element size
(`arrayLayoutStage1Consistent`).
-/
theorem array_intKind_isFromBytesTyped
    (layouts : LayoutTable) (elemKind : RigidTy) (n : Nat) (idx : LayoutIdx)
    (hK : (∃ w, elemKind = .uint w) ∨ (∃ w, elemKind = .int w))
    (hArr : arrayLayoutStage1Consistent layouts (.array elemKind n) idx = true) :
    IsFromBytesTyped layouts { kind := .array elemKind n, layoutIdx := idx } := by
  obtain ⟨elemSz, hElemSz⟩ : ∃ s, rigidTyKindByteSize elemKind = some s := by
    rcases hK with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨s, hs, _⟩ := uintWidth_targetBytes w; exact ⟨s, hs⟩
    · obtain ⟨s, hs, _⟩ := intWidth_targetBytes w; exact ⟨s, hs⟩
  have hPtr8 : (elemKind = .uint .usize ∨ elemKind = .int .isize) →
      layoutPointerBytes layouts = 8 := by
    intro hU
    unfold arrayLayoutStage1Consistent at hArr
    rcases hU with rfl | rfl <;> (
      dsimp only at hArr
      rw [Bool.and_eq_true] at hArr
      exact Nat.eq_of_beq_eq_true hArr.1)
  have hNot32 : (elemKind = .uint .usize ∨ elemKind = .int .isize) →
      Nat.beq (layoutPointerBytes layouts) 4 = false := fun hU => by
    rw [hPtr8 hU]; rfl
  have hKindSz : rigidTyKindByteSize (.array elemKind n) = some (elemSz * n) := by
    simp only [rigidTyKindByteSize, hElemSz]; rfl
  refine ⟨elemSz * n, by simp only [rigidTyByteSize, hKindSz], ?_⟩
  intro bs hLen hInit hProv
  have hNotFloat : ∀ fk, elemKind ≠ .float fk := by
    rcases hK with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> intro fk h <;> nomatch h
  have hNorm :
      normalizeCodecTy { kind := .array elemKind n, layoutIdx := idx } =
        { kind := .array elemKind n, layoutIdx := idx } := by
    cases elemKind <;> first | rfl | exact absurd rfl (hNotFloat _)
  rw [show defaultCodecFuel = 15 + 1 from rfl]
  unfold decodeTypedValueFromBytes
  simp only [hNorm]
  cases hn : Nat.beq n 0
  · simp only []
    have hFallback :
        ∃ elems,
          decodeArrayChunksWith
            (fun chunk => decodeTypedValueFromBytes 15 layouts { kind := elemKind, layoutIdx := unresolvedLayoutIdx layouts } chunk)
            elemSz n bs = some elems :=
      decodeArrayChunksWith_of_allBytesInitialized_provFree _ elemSz
        (fun chunk hl hi hp =>
          decodeTypedValueFromBytes_intKind_anyFuel 14 layouts elemKind (unresolvedLayoutIdx layouts) elemSz hK hElemSz hNot32
            chunk hl hi hp) n bs hLen hInit hProv
    have hBeqLen : Nat.beq (length bs) (Nat.mul elemSz n) = true := by
      rw [hLen]; exact Nat.beq_refl _
    cases hL : LayoutTable.lookup layouts idx with
    | none =>
      obtain ⟨elems, hElems⟩ := hFallback
      refine ⟨.aggregate 0 elems, ?_⟩
      rcases hK with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · cases w with
        | usize =>
          have h8 : elemSz = 8 := by
            change intCastTargetBytes (.uint .usize) = some elemSz at hElemSz
            injection hElemSz with hEq; exact hEq.symm
          simp only [hPtr8 (Or.inl rfl), ← h8, hBeqLen, hElems]
        | u8 | u16 | u32 | u64 | u128 =>
          have hEq : elemSz = _ := (Option.some.inj hElemSz).symm
          subst hEq
          simp only [decodeTypedKindByteSize, intCastTargetBytes, hBeqLen, hElems]
      · cases w with
        | isize =>
          have h8 : elemSz = 8 := by
            change intCastTargetBytes (.int .isize) = some elemSz at hElemSz
            injection hElemSz with hEq; exact hEq.symm
          simp only [hPtr8 (Or.inr rfl), ← h8, hBeqLen, hElems]
        | i8 | i16 | i32 | i64 | i128 =>
          have hEq : elemSz = _ := (Option.some.inj hElemSz).symm
          subst hEq
          simp only [decodeTypedKindByteSize, intCastTargetBytes, hBeqLen, hElems]
    | some l =>
      rcases l with ⟨lsize, lalign, lrepr, lfields, lvariants, luninh, lfls⟩
      cases lfields with
      | array stride count =>
        cases lfls with
        | nil =>
          obtain ⟨elems, hElems⟩ := hFallback
          refine ⟨.aggregate 0 elems, ?_⟩
          rcases hK with ⟨w, rfl⟩ | ⟨w, rfl⟩
          · cases w with
            | usize =>
              have h8 : elemSz = 8 := by
                change intCastTargetBytes (.uint .usize) = some elemSz at hElemSz
                injection hElemSz with hEq; exact hEq.symm
              simp only [hPtr8 (Or.inl rfl), ← h8, hBeqLen, hElems]
            | u8 | u16 | u32 | u64 | u128 =>
              have hEq : elemSz = _ := (Option.some.inj hElemSz).symm
              subst hEq
              simp only [decodeTypedKindByteSize, intCastTargetBytes, hBeqLen, hElems]
          · cases w with
            | isize =>
              have h8 : elemSz = 8 := by
                change intCastTargetBytes (.int .isize) = some elemSz at hElemSz
                injection hElemSz with hEq; exact hEq.symm
              simp only [hPtr8 (Or.inr rfl), ← h8, hBeqLen, hElems]
            | i8 | i16 | i32 | i64 | i128 =>
              have hEq : elemSz = _ := (Option.some.inj hElemSz).symm
              subst hEq
              simp only [decodeTypedKindByteSize, intCastTargetBytes, hBeqLen, hElems]
        | cons elemFlIdx rest =>
          have hStride : stride.bytes = elemSz := by
            unfold arrayLayoutStage1Consistent at hArr
            simp only [Bool.and_eq_true, hL, hElemSz] at hArr
            exact Nat.eq_of_beq_eq_true hArr.2
          obtain ⟨elems, hElems⟩ :=
            decodeArrayChunksWith_of_allBytesInitialized_provFree
              (decodeTypedValueFromBytes 15 layouts { kind := elemKind, layoutIdx := elemFlIdx })
              stride.bytes
              (fun chunk hl hi hp =>
                decodeTypedValueFromBytes_intKind_anyFuel 14 layouts elemKind elemFlIdx elemSz hK
                  hElemSz hNot32 chunk (hStride ▸ hl) hi hp) n bs (hStride ▸ hLen) hInit hProv
          have hBeqLen' : Nat.beq (length bs) (Nat.mul stride.bytes n) = true := by
            rw [hStride]; exact hBeqLen
          have hBeqLen2' : Nat.beq (length bs) (stride.bytes * n) = true := hBeqLen'
          exact ⟨.aggregate 0 elems, by simp [hBeqLen2', hElems]⟩
      | _ =>
        obtain ⟨elems, hElems⟩ := hFallback
        refine ⟨.aggregate 0 elems, ?_⟩
        rcases hK with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · cases w with
          | usize =>
            have h8 : elemSz = 8 := by
              change intCastTargetBytes (.uint .usize) = some elemSz at hElemSz
              injection hElemSz with hEq; exact hEq.symm
            simp only [hPtr8 (Or.inl rfl), ← h8, hBeqLen, hElems]
          | u8 | u16 | u32 | u64 | u128 =>
            have hEq : elemSz = _ := (Option.some.inj hElemSz).symm
            subst hEq
            simp only [decodeTypedKindByteSize, intCastTargetBytes, hBeqLen, hElems]
        · cases w with
          | isize =>
            have h8 : elemSz = 8 := by
              change intCastTargetBytes (.int .isize) = some elemSz at hElemSz
              injection hElemSz with hEq; exact hEq.symm
            simp only [hPtr8 (Or.inr rfl), ← h8, hBeqLen, hElems]
          | i8 | i16 | i32 | i64 | i128 =>
            have hEq : elemSz = _ := (Option.some.inj hElemSz).symm
            subst hEq
            simp only [decodeTypedKindByteSize, intCastTargetBytes, hBeqLen, hElems]
  · have hn0 : n = 0 := Nat.eq_of_beq_eq_true hn
    subst hn0
    have hNil : bs = [] := by
      cases bs with
      | nil => rfl
      | cons _ _ => simp [length] at hLen
    subst hNil
    exact ⟨.aggregate 0 [], by simp⟩

/--
Every `checkBaseFromBytesKind` type (`()`, integer scalars, and homogeneous
integer arrays with a consistent layout entry) satisfies Stage-1 `FromBytes`.
-/
theorem checkBaseFromBytesKind_isFromBytesTyped
    (layouts : LayoutTable) (k : RigidTy) (idx : LayoutIdx)
    (hBase : checkBaseFromBytesKind k = true)
    (hArr : arrayLayoutStage1Consistent layouts k idx = true) :
    IsFromBytesTyped layouts { kind := k, layoutIdx := idx } := by
  cases k with
  | uint w =>
    exact uint_isFromBytesTyped layouts w idx (fun hw => by
      subst hw
      have h8 : layoutPointerBytes layouts = 8 := Nat.eq_of_beq_eq_true hArr
      rw [h8]; rfl)
  | int w =>
    exact int_isFromBytesTyped layouts w idx (fun hw => by
      subst hw
      have h8 : layoutPointerBytes layouts = 8 := Nat.eq_of_beq_eq_true hArr
      rw [h8]; rfl)
  | tuple ks =>
    cases ks with
    | nil => exact unit_isFromBytesTyped layouts idx
    | cons _ _ => nomatch hBase
  | array elem n =>
    cases elem with
    | uint w => exact array_intKind_isFromBytesTyped layouts _ n idx (Or.inl ⟨w, rfl⟩) hArr
    | int w => exact array_intKind_isFromBytesTyped layouts _ n idx (Or.inr ⟨w, rfl⟩) hArr
    | _ => nomatch hBase
  | _ => nomatch hBase

/-! ### 7.4 Stage-1 Scalar-Niche ADTs for Every List of Type Arguments -/

/--
Stage-1 decoding of an inhabited single-variant `.primitive` ADT layout with a
`.scalar s0` backend and non-zero size: the bytes are decoded by
`decodeScalarLayoutBytesNoForge s0`, whatever the type arguments are.
-/
theorem decodeTypedValueFromBytes_adt_primitive_scalarLayout
    (fuel : Nat) (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy)
    (idx : LayoutIdx) (l : TypeLayout) (variantIdx : Nat) (s0 : ScalarLayout)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .primitive)
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hRepr : l.backendRepr = .scalar s0)
    (bs : List AbstractByte) :
    decodeTypedValueFromBytes (fuel + 1) layouts { kind := .adt defPath args, layoutIdx := idx }
        bs =
      match Nat.beq (length bs) l.size.bytes with
      | false => none
      | true => decodeScalarLayoutBytesNoForge s0 bs .strictUcg630Ub (layoutPointerBytes layouts) := by
  cases hLen : Nat.beq (length bs) l.size.bytes
  · simp only [decodeTypedValueFromBytes, hLookup, hInhab, hLen, Bool.not_false,
      Bool.or_true]
  · simp only [decodeTypedValueFromBytes, hLookup, hInhab, hLen, Bool.not_true,
      Bool.or_false, hVar, hFields, hNz, hRepr]

/--
Stage-1 decoding of a single-field scalar-wrapper newtype ADT
(`fields = .arbitrary [⟨0⟩]`, no `fieldLayouts`, `.scalar s0` backend of the
layout's width), for every list of type arguments: the field is decoded by
`decodeScalarLayoutBytesNoForge s0`. The legacy decoder instead decodes the field
at the type argument when `args` has one element
(`adt_generic_nonZero_typeArg_path_niche_unenforced`).
-/
theorem decodeTypedValueFromBytes_adt_newtype_scalarLayout
    (fuel : Nat) (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy)
    (idx : LayoutIdx) (l : TypeLayout) (variantIdx : Nat) (memoryOrder : List Nat)
    (s0 : ScalarLayout)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hRepr : l.backendRepr = .scalar s0)
    (hWidth : scalarLayoutByteWidth s0 (layoutPointerBytes layouts) = some l.size.bytes)
    (bs : List AbstractByte) :
    decodeTypedValueFromBytes (fuel + 1) layouts { kind := .adt defPath args, layoutIdx := idx }
        bs =
      match Nat.beq (length bs) l.size.bytes with
      | false => none
      | true =>
        match decodeScalarLayoutBytesNoForge s0 bs .strictUcg630Ub (layoutPointerBytes layouts) with
        | some v0 => some (.aggregate variantIdx [v0])
        | none => none := by
  cases hLen : Nat.beq (length bs) l.size.bytes
  · simp only [decodeTypedValueFromBytes, hLookup, hInhab, hLen, Bool.not_false,
      Bool.or_true]
  · have hSlice := sliceAbstractBytes_zero_full bs l.size.bytes (Nat.eq_of_beq_eq_true hLen)
    simp only [decodeTypedValueFromBytes, hLookup, hInhab, hLen, Bool.not_true,
      Bool.or_false, hVar, hFields, hNoFieldLayouts, hRepr, hWidth]
    have hB01 : (Trusted.Sequence.length ([] : List Nat)).beq
        (Trusted.Sequence.length [({ bytes := 0 } : Size)]) = false := rfl
    rw [hB01, hSlice]
    rfl

/--
Stage-1 decoding of a single-field wrapper ADT whose one field layout `fl` (at
`l.fieldLayouts = [fIdx]`) is an inhabited single-variant `.primitive` layout of
the wrapper's size with a `.scalar s0` backend: the field is decoded by
`decodeScalarLayoutBytesNoForge s0`, for every list of type arguments.
-/
theorem decodeTypedValueFromBytes_adt_fieldLayout_primitive
    (fuel : Nat) (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy)
    (idx fIdx : LayoutIdx) (l fl : TypeLayout) (variantIdx innerVarIdx : Nat)
    (memoryOrder : List Nat) (s0 : ScalarLayout)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hFieldLayouts : l.fieldLayouts = [fIdx])
    (hFLookup : LayoutTable.lookup layouts fIdx = some fl)
    (hFInhab : fl.isUninhabited = false)
    (hFVar : fl.variants = .single innerVarIdx)
    (hFFields : fl.fields = .primitive)
    (hFSz : fl.size.bytes = l.size.bytes)
    (hFNz : Nat.beq fl.size.bytes 0 = false)
    (hFRepr : fl.backendRepr = .scalar s0)
    (bs : List AbstractByte) :
    decodeTypedValueFromBytes (fuel + 2) layouts { kind := .adt defPath args, layoutIdx := idx }
        bs =
      match Nat.beq (length bs) l.size.bytes with
      | false => none
      | true =>
        match decodeScalarLayoutBytesNoForge s0 bs .strictUcg630Ub (layoutPointerBytes layouts) with
        | some v0 => some (.aggregate variantIdx [v0])
        | none => none := by
  cases hLen : Nat.beq (length bs) l.size.bytes
  · simp only [decodeTypedValueFromBytes, hLookup, hInhab, hLen, Bool.not_false,
      Bool.or_true]
  · have hLenEq : length bs = l.size.bytes := Nat.eq_of_beq_eq_true hLen
    have hSlice := sliceAbstractBytes_zero_full bs fl.size.bytes (hFSz ▸ hLenEq)
    have hFLen : Nat.beq (length bs) fl.size.bytes = true := by
      rw [hFSz]; exact hLen
    have hB11 : (Trusted.Sequence.length [fIdx]).beq
        (Trusted.Sequence.length [({ bytes := 0 } : Size)]) = true := rfl
    simp only [decodeTypedValueFromBytes, hLookup, hInhab, hLen, Bool.not_true, Bool.or_false,
      hVar, hFields, hFieldLayouts, hB11, decodeFieldsByLayoutIdxs, hFLookup, hSlice, hFInhab,
      hFLen, hFVar, hFFields, hFNz, hFRepr]
    cases decodeScalarLayoutBytesNoForge s0 bs .strictUcg630Ub (layoutPointerBytes layouts) <;> rfl

/--
Shared core of the Stage-1 scalar-wrapper theorems: if the executed decoder at
`ty` wraps `decodeScalarLayoutBytesNoForge` at an initialized integer layout of
width `sz` in `.aggregate variantIdx [_]`, then every decoded value is such a
wrapper around an in-range scalar of width `sz`.
-/
theorem isTryFromBytesTyped_of_scalarWrapper_decode
    (layouts : LayoutTable) (ty : Ty) (sz variantIdx bitsWidth : Nat) (signed : Bool)
    (validRange : WrappingRange)
    (hSize : rigidTyByteSize layouts ty = some sz)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some sz)
    (hDecEq : ∀ bs, decodeTypedValueFromBytes defaultCodecFuel layouts ty bs =
      match Nat.beq (length bs) sz with
      | false => none
      | true =>
        match
          decodeScalarLayoutBytesNoForge (.initialized (.int bitsWidth signed) validRange) bs
        with
        | some v0 => some (.aggregate variantIdx [v0])
        | none => none) :
    IsTryFromBytesTyped layouts ty
      (fun v =>
        ∃ sv : ScalarVal,
          v = .aggregate variantIdx [.scalar sv] ∧
          sv.sizeBytes = sz ∧
          sv.bits < scalarModulus sz ∧
          wrappingRangeContains validRange sv.bits = true) := by
  refine ⟨sz, hSize, fun bs v hDec => ?_⟩
  rw [hDecEq bs] at hDec
  cases hLen : Nat.beq (length bs) sz <;> rw [hLen] at hDec
  · dsimp only at hDec; nomatch hDec
  dsimp only at hDec
  cases hS : decodeScalarLayoutBytesNoForge (.initialized (.int bitsWidth signed) validRange) bs
    <;> rw [hS] at hDec
  · dsimp only at hDec; nomatch hDec
  case some v0 =>
    dsimp only at hDec
    injection hDec with hV
    cases hP : abstractBytesHaveProv bs
    · obtain ⟨sv, hv0, _, hSvSz, hSvLt, hR, _⟩ :=
        decodeScalarLayoutBytesNoForge_initialized_nonPtr_some_imp (.int bitsWidth signed)
          validRange sz bs v0 (fun _ h => nomatch h) hWidth hP hS
      exact ⟨sv, by rw [← hV, hv0], hSvSz, hSvLt, hR⟩
    · rw [decodeScalarLayoutBytesNoForge_initialized_nonPtr_of_haveProv (.int bitsWidth signed)
        validRange bs (fun _ h => nomatch h) hP] at hS
      nomatch hS

/--
Shared core of the Stage-1 scalar-wrapper theorems: such a wrapper decodes the
all-zero image exactly when `0` lies in the valid range.
-/
theorem isFromZerosTyped_iff_of_scalarWrapper_decode
    (layouts : LayoutTable) (ty : Ty) (sz variantIdx bitsWidth : Nat) (signed : Bool)
    (validRange : WrappingRange)
    (hSize : rigidTyByteSize layouts ty = some sz)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some sz)
    (hNz : Nat.beq sz 0 = false)
    (hDecEq : ∀ bs, decodeTypedValueFromBytes defaultCodecFuel layouts ty bs =
      match Nat.beq (length bs) sz with
      | false => none
      | true =>
        match
          decodeScalarLayoutBytesNoForge (.initialized (.int bitsWidth signed) validRange) bs
        with
        | some v0 => some (.aggregate variantIdx [v0])
        | none => none) :
    (decodeTypedValueFromBytes defaultCodecFuel layouts ty (zeroInitBytes sz) =
      match wrappingRangeContains validRange 0 with
      | true => some (.aggregate variantIdx [.scalar ⟨0, sz⟩])
      | false => none) ∧
    (IsFromZerosTyped layouts ty ↔ wrappingRangeContains validRange 0 = true) := by
  have hZero :
      decodeTypedValueFromBytes defaultCodecFuel layouts ty (zeroInitBytes sz) =
        match wrappingRangeContains validRange 0 with
        | true => some (.aggregate variantIdx [.scalar ⟨0, sz⟩])
        | false => none := by
    have hBeq : Nat.beq (length (zeroInitBytes sz)) sz = true := by
      rw [length_zeroInitBytes]; exact Nat.beq_refl sz
    rw [hDecEq, hBeq]
    dsimp only
    rw [decodeScalarLayoutBytesNoForge_initialized_nonPtr_eq (.int bitsWidth signed) validRange sz
      _ (fun _ h => nomatch h) hWidth (abstractBytesHaveProv_zeroInitBytes sz), hBeq]
    dsimp only
    rw [decodeScalarBytes_zeroInitBytes sz false hNz]
    dsimp only
    cases wrappingRangeContains validRange 0
    · rfl
    · have hValid : isValidCharCode 0 = true := rfl
      dsimp only
      rw [hValid]
      cases Bool.and (Nat.beq sz 4) (Bool.and (Nat.beq validRange.start 0)
        (Nat.beq validRange.end_ 0x10FFFF)) <;> rfl
  refine ⟨hZero, ⟨?_, ?_⟩⟩
  · rintro ⟨sz', v, hSz', hDec⟩
    rw [hSize] at hSz'
    injection hSz' with hEq
    subst hEq
    rw [hZero] at hDec
    cases hR : wrappingRangeContains validRange 0
    · rw [hR] at hDec; dsimp only at hDec; nomatch hDec
    · rfl
  · intro hR
    exact ⟨sz, _, hSize, by rw [hZero, hR]⟩

/--
**Stage-1 newtype niche enforcement for every list of type arguments.** At a
single-field scalar-wrapper newtype layout (no `fieldLayouts`) with an
initialized integer backend `validRange`, every value that Stage-1 decodes is
`.aggregate variantIdx [.scalar sv]` with `sv.bits` in `validRange`, and the type
is Stage-1 `FromZeros` exactly when `0` lies in `validRange`.
-/
theorem adt_newtype_scalarLayout_stage1
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx bitsWidth : Nat) (memoryOrder : List Nat) (signed : Bool)
    (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hRepr : l.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes) :
    IsTryFromBytesTyped layouts { kind := .adt defPath args, layoutIdx := idx }
      (fun v =>
        ∃ sv : ScalarVal,
          v = .aggregate variantIdx [.scalar sv] ∧
          sv.sizeBytes = l.size.bytes ∧
          sv.bits < scalarModulus l.size.bytes ∧
          wrappingRangeContains validRange sv.bits = true) ∧
    (IsFromZerosTyped layouts { kind := .adt defPath args, layoutIdx := idx } ↔
      wrappingRangeContains validRange 0 = true) := by
  have hSize : rigidTyByteSize layouts { kind := .adt defPath args, layoutIdx := idx } =
      some l.size.bytes := by
    simp [rigidTyByteSize, hLookup]
  have hDecEq := fun bs =>
    decodeTypedValueFromBytes_adt_newtype_scalarLayout 15 layouts defPath args idx l variantIdx
      memoryOrder _ hLookup hInhab hVar hFields hNoFieldLayouts hRepr hWidth bs
  exact ⟨isTryFromBytesTyped_of_scalarWrapper_decode layouts _ l.size.bytes variantIdx bitsWidth
      signed validRange hSize hWidth hDecEq,
    (isFromZerosTyped_iff_of_scalarWrapper_decode layouts _ l.size.bytes variantIdx bitsWidth
      signed validRange hSize hWidth hNz hDecEq).2⟩

/--
**Stage-1 closes the generic `NonZero<T>` gap.** On the `NonZero<u32>`-shaped
layout of `adt_generic_nonZero_typeArg_path_niche_unenforced`, without field
layouts and carried by the monomorphized type `.adt defPath [.uint .u32]`, the
legacy decoder accepts the all-zero image (`IsFromZeros`), but the executed
Stage-1 decoder rejects it, so the type is not Stage-1 `FromZeros`. This agrees
with `checkFromBytesNicheAware`, which rejects the type.
-/
theorem adt_generic_nonZero_typeArg_stage1_niche_enforced
    (layouts : LayoutTable) (defPath : DefPath) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hSz : l.size.bytes = 4)
    (hRepr : l.backendRepr = .scalar (.initialized (.int 32 false) ⟨1, scalarModulus 4 - 1⟩)) :
    decodeTypedValueFromBytes defaultCodecFuel layouts
        { kind := .adt defPath [.uint .u32], layoutIdx := idx } (zeroInitBytes 4) = none ∧
    ¬ IsFromZerosTyped layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } ∧
    IsFromZeros layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } ∧
    checkFromBytesNicheAware layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } =
      false := by
  have hWidth : primitiveKindByteWidth (.int 32 false) = some l.size.bytes := by rw [hSz]
  have hNz : Nat.beq l.size.bytes 0 = false := by rw [hSz]; rfl
  have hSize : rigidTyByteSize layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } =
      some l.size.bytes := by
    simp [rigidTyByteSize, hLookup]
  have hDecEq := fun bs =>
    decodeTypedValueFromBytes_adt_newtype_scalarLayout 15 layouts defPath [.uint .u32] idx l
      variantIdx memoryOrder _ hLookup hInhab hVar hFields hNoFieldLayouts hRepr hWidth bs
  have hCore := isFromZerosTyped_iff_of_scalarWrapper_decode layouts _ l.size.bytes variantIdx 32
    false ⟨1, scalarModulus 4 - 1⟩ hSize hWidth hNz hDecEq
  have hZeroInvalid : wrappingRangeContains ⟨1, scalarModulus 4 - 1⟩ 0 = false := rfl
  have hLegacy := adt_generic_nonZero_typeArg_path_niche_unenforced layouts defPath idx l
    variantIdx memoryOrder hLookup hInhab hVar hFields hSz hRepr
  refine ⟨?_, ?_, hLegacy.2.2,
    checkFromBytesNicheAware_rejects_generic_nonZero layouts defPath idx l hLookup hRepr⟩
  · have h := hCore.1
    rw [hZeroInvalid, hSz] at h
    exact h
  · intro hZ
    rw [hCore.2.mp hZ] at hZeroInvalid
    nomatch hZeroInvalid

/--
**Stage-1 niche enforcement on the `fieldLayouts` path for every list of type
arguments.** When a single-field wrapper's field layout `fl` (at
`l.fieldLayouts = [fIdx]`) is a `.primitive` integer layout of the wrapper's size
with `validRange`, every value that Stage-1 decodes is an in-range wrapper, and
the type is Stage-1 `FromZeros` exactly when `0` lies in `validRange`. Unlike
`adt_fieldLayout_path_inner_primitive_isTryFromBytes`, no condition on `args` is
needed.
-/
theorem adt_fieldLayout_inner_primitive_stage1
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx fIdx : LayoutIdx)
    (l fl : TypeLayout) (variantIdx innerVarIdx bitsWidth : Nat) (memoryOrder : List Nat)
    (signed : Bool) (validRange : WrappingRange)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hFieldLayouts : l.fieldLayouts = [fIdx])
    (hFLookup : LayoutTable.lookup layouts fIdx = some fl)
    (hFInhab : fl.isUninhabited = false)
    (hFVar : fl.variants = .single innerVarIdx)
    (hFFields : fl.fields = .primitive)
    (hFSz : fl.size.bytes = l.size.bytes)
    (hFRepr : fl.backendRepr = .scalar (.initialized (.int bitsWidth signed) validRange))
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes) :
    IsTryFromBytesTyped layouts { kind := .adt defPath args, layoutIdx := idx }
      (fun v =>
        ∃ sv : ScalarVal,
          v = .aggregate variantIdx [.scalar sv] ∧
          sv.sizeBytes = l.size.bytes ∧
          sv.bits < scalarModulus l.size.bytes ∧
          wrappingRangeContains validRange sv.bits = true) ∧
    (IsFromZerosTyped layouts { kind := .adt defPath args, layoutIdx := idx } ↔
      wrappingRangeContains validRange 0 = true) := by
  have hSize : rigidTyByteSize layouts { kind := .adt defPath args, layoutIdx := idx } =
      some l.size.bytes := by
    simp [rigidTyByteSize, hLookup]
  have hFNz : Nat.beq fl.size.bytes 0 = false := hFSz ▸ hNz
  have hDecEq := fun bs =>
    decodeTypedValueFromBytes_adt_fieldLayout_primitive 14 layouts defPath args idx fIdx l fl
      variantIdx innerVarIdx memoryOrder _ hLookup hInhab hVar hFields hFieldLayouts hFLookup
      hFInhab hFVar hFFields hFSz hFNz hFRepr bs
  exact ⟨isTryFromBytesTyped_of_scalarWrapper_decode layouts _ l.size.bytes variantIdx bitsWidth
      signed validRange hSize hWidth hDecEq,
    (isFromZerosTyped_iff_of_scalarWrapper_decode layouts _ l.size.bytes variantIdx bitsWidth
      signed validRange hSize hWidth hNz hDecEq).2⟩

/--
**Divergence (outer niche on the `fieldLayouts` path, Stage-1).** Like the legacy
decoder (`adt_fieldLayout_path_outer_niche_unenforced`), Stage-1 decodes a
wrapper with field layouts through those layouts and never reads the wrapper's
own `l.backendRepr`: with an unconstrained inner `.primitive` field layout, the
all-zero image decodes although the wrapper records a `NonZero` niche, now for
every list of type arguments. Stage-1 enforces a niche on this path only when
the field layout itself records it (`adt_fieldLayout_inner_primitive_stage1`).
-/
theorem adt_fieldLayout_path_outer_niche_unenforced_stage1
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx fIdx : LayoutIdx)
    (l fl : TypeLayout) (variantIdx innerVarIdx : Nat) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hFieldLayouts : l.fieldLayouts = [fIdx])
    (hSz : l.size.bytes = 4)
    (_hOuterRepr :
      l.backendRepr = .scalar (.initialized (.int 32 false) ⟨1, scalarModulus 4 - 1⟩))
    (hFLookup : LayoutTable.lookup layouts fIdx = some fl)
    (hFInhab : fl.isUninhabited = false)
    (hFVar : fl.variants = .single innerVarIdx)
    (hFFields : fl.fields = .primitive)
    (hFSz : fl.size.bytes = 4)
    (hFRepr :
      fl.backendRepr = .scalar (.initialized (.int 32 false) ⟨0, scalarModulus 4 - 1⟩)) :
    wrappingRangeContains ⟨1, scalarModulus 4 - 1⟩ 0 = false ∧
    decodeTypedValueFromBytes defaultCodecFuel layouts
        { kind := .adt defPath args, layoutIdx := idx } (zeroInitBytes 4) =
      some (.aggregate variantIdx [.scalar ⟨0, 4⟩]) ∧
    IsFromZerosTyped layouts { kind := .adt defPath args, layoutIdx := idx } := by
  have hSize : rigidTyByteSize layouts { kind := .adt defPath args, layoutIdx := idx } =
      some l.size.bytes := by
    simp [rigidTyByteSize, hLookup]
  have hWidth : primitiveKindByteWidth (.int 32 false) = some l.size.bytes := by rw [hSz]
  have hNz : Nat.beq l.size.bytes 0 = false := by rw [hSz]; rfl
  have hFNz : Nat.beq fl.size.bytes 0 = false := by rw [hFSz]; rfl
  have hDecEq := fun bs =>
    decodeTypedValueFromBytes_adt_fieldLayout_primitive 14 layouts defPath args idx fIdx l fl
      variantIdx innerVarIdx memoryOrder _ hLookup hInhab hVar hFields hFieldLayouts hFLookup
      hFInhab hFVar hFFields (by rw [hFSz, hSz]) hFNz hFRepr bs
  have hCore := isFromZerosTyped_iff_of_scalarWrapper_decode layouts _ l.size.bytes variantIdx 32
    false ⟨0, scalarModulus 4 - 1⟩ hSize hWidth hNz hDecEq
  have hZeroValid : wrappingRangeContains ⟨0, scalarModulus 4 - 1⟩ 0 = true := rfl
  refine ⟨rfl, ?_, hCore.2.mpr hZeroValid⟩
  have h := hCore.1
  rw [hZeroValid, hSz] at h
  exact h

/-! ### 7.5 Stage-1 Multi-Variant Fieldless Enums -/

/-- Stage-1 rejects every image whose length differs from the ADT layout's size. -/
theorem decodeTypedValueFromBytes_adt_size_mismatch
    (fuel : Nat) (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy)
    (idx : LayoutIdx) (l : TypeLayout) (bs : List AbstractByte)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hLen : Nat.beq (length bs) l.size.bytes = false) :
    decodeTypedValueFromBytes (fuel + 1) layouts { kind := .adt defPath args, layoutIdx := idx }
      bs = none := by
  simp only [decodeTypedValueFromBytes, hLookup, hLen, Bool.not_false, Bool.or_true]

/--
Stage-1 hands every inhabited multi-variant ADT layout (`VariantsShape.multiple`)
to the legacy decoder once the image has the layout's size and carries no pointer
provenance.
-/
theorem decodeTypedValueFromBytes_adt_multiple_eq_legacy
    (fuel : Nat) (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy)
    (idx : LayoutIdx) (l : TypeLayout) (tagLayout : ScalarLayout) (tagField : Nat)
    (variantShapes : List FieldsShape) (bs : List AbstractByte)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .multiple tagLayout tagField variantShapes)
    (hLen : length bs = l.size.bytes)
    (hProv : abstractBytesHaveProv bs = false) :
    decodeTypedValueFromBytes (fuel + 1) layouts { kind := .adt defPath args, layoutIdx := idx }
        bs =
      decodeValueFromBytes (fuel + 1) layouts { kind := .adt defPath args, layoutIdx := idx }
        bs := by
  have hBeq : Nat.beq (length bs) l.size.bytes = true := by rw [hLen]; exact Nat.beq_refl _
  unfold decodeTypedValueFromBytes
  dsimp only [normalizeCodecTy]
  simp only [hLookup, hInhab, hBeq, Bool.not_true, Bool.or_false, hVar, hProv]

private theorem length_stripAbstractBytesProv :
    ∀ bs : List AbstractByte, length (stripAbstractBytesProv bs) = length bs
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (length_stripAbstractBytesProv rest)

private theorem abstractBytesHaveProv_stripAbstractBytesProv :
    ∀ bs : List AbstractByte, abstractBytesHaveProv (stripAbstractBytesProv bs) = false
  | [] => rfl
  | .uninit :: rest => abstractBytesHaveProv_stripAbstractBytesProv rest
  | .init _ _ :: rest => abstractBytesHaveProv_stripAbstractBytesProv rest

private theorem takeAbstractBytes_stripAbstractBytesProv :
    ∀ (n : Nat) (bs : List AbstractByte),
      takeAbstractBytes n (stripAbstractBytesProv bs) =
        stripAbstractBytesProv (takeAbstractBytes n bs)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, b :: bs =>
    congrArg (stripAbstractByteProv b :: ·) (takeAbstractBytes_stripAbstractBytesProv k bs)

private theorem dropAbstractBytes_stripAbstractBytesProv :
    ∀ (n : Nat) (bs : List AbstractByte),
      dropAbstractBytes n (stripAbstractBytesProv bs) =
        stripAbstractBytesProv (dropAbstractBytes n bs)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: bs => dropAbstractBytes_stripAbstractBytesProv k bs

private theorem sliceAbstractBytes_stripAbstractBytesProv
    (bs : List AbstractByte) (off len : Nat) :
    sliceAbstractBytes (stripAbstractBytesProv bs) off len =
      Option.map stripAbstractBytesProv (sliceAbstractBytes bs off len) := by
  unfold sliceAbstractBytes
  rw [length_stripAbstractBytesProv]
  cases Nat.ble (Nat.add off len) (length bs) with
  | false => rfl
  | true =>
    simp only [Option.map, dropAbstractBytes_stripAbstractBytesProv,
      takeAbstractBytes_stripAbstractBytesProv]

private theorem decodeLittleEndianBits_stripAbstractBytesProv :
    ∀ bs : List AbstractByte,
      decodeLittleEndianBits (stripAbstractBytesProv bs) = decodeLittleEndianBits bs
  | [] => rfl
  | .uninit :: _ => rfl
  | .init b _ :: rest => by
    simp only [decodeLittleEndianBits]
    rw [decodeLittleEndianBits_stripAbstractBytesProv rest]

private theorem decodeLittleEndianBytes_stripAbstractBytesProv
    (bs : List AbstractByte) :
    decodeLittleEndianBytes (stripAbstractBytesProv bs) =
      Option.map (fun p => (p.1, none)) (decodeLittleEndianBytes bs) := by
  unfold decodeLittleEndianBytes
  rw [decodeLittleEndianBits_stripAbstractBytesProv,
    abstractBytesCoherentPtrProv?_none_of_provFree (abstractBytesHaveProv_stripAbstractBytesProv bs)]
  cases decodeLittleEndianBits bs with
  | none => rfl
  | some _ => rfl

private theorem decodeScalarBytes_stripAbstractBytesProv
    (bs : List AbstractByte) (signed : Bool) :
    decodeScalarBytes (stripAbstractBytesProv bs) signed =
      Option.map (fun p => (p.1, none)) (decodeScalarBytes bs signed) := by
  unfold decodeScalarBytes
  dsimp only
  rw [length_stripAbstractBytesProv, decodeLittleEndianBytes_stripAbstractBytesProv]
  cases Nat.beq (length bs) 0 with
  | true => rfl
  | false =>
    cases decodeLittleEndianBytes bs with
    | none => rfl
    | some p => rfl

private theorem decodeScalarLayoutBytes_stripAbstractBytesProv_scalar
    (sl : ScalarLayout) (bs : List AbstractByte) (sv : ScalarInt) (ptrBytes : Nat := 8)
    (h : decodeScalarLayoutBytes sl bs ptrBytes = some (.scalar sv)) :
    decodeScalarLayoutBytes sl (stripAbstractBytesProv bs) ptrBytes = some (.scalar sv) := by
  unfold decodeScalarLayoutBytes at h ⊢
  rw [length_stripAbstractBytesProv, decodeScalarBytes_stripAbstractBytesProv]
  cases hW : scalarLayoutByteWidth sl ptrBytes with
  | none => rw [hW] at h; nomatch h
  | some sz =>
    rw [hW] at h; dsimp only at h ⊢
    cases hL : Nat.beq (length bs) sz with
    | false => rw [hL] at h; nomatch h
    | true =>
      rw [hL] at h; dsimp only at h ⊢
      cases sl with
      | initialized pk vr =>
        cases hD : decodeScalarBytes bs false with
        | none => rw [hD] at h; nomatch h
        | some p =>
          rcases p with ⟨sv', prov⟩
          rw [hD] at h; dsimp only [Option.map] at h ⊢
          cases hR : wrappingRangeContains vr sv'.bits with
          | false => rw [hR] at h; nomatch h
          | true =>
            rw [hR] at h; dsimp only at h ⊢
            cases pk with
            | pointer _ =>
              rw [abstractBytesCoherentPtrProv?_none_of_provFree
                (abstractBytesHaveProv_stripAbstractBytesProv bs)]
              cases hC : abstractBytesCoherentPtrProv? bs with
              | none => rw [hC] at h; dsimp only at h; exact h
              | some frag =>
                rw [hC] at h; dsimp only at h
                cases hP : Nat.beq frag.ptrBytes sz with
                | true => rw [hP] at h; dsimp only at h; nomatch h
                | false => rw [hP] at h; dsimp only at h; exact h
            | int _ _ | float _ => exact h
      | union pk =>
        cases hD : decodeScalarBytes bs false with
        | none => rw [hD] at h; nomatch h
        | some p =>
          rcases p with ⟨sv', prov⟩
          rw [hD] at h; dsimp only [Option.map] at h ⊢
          cases pk with
          | pointer _ =>
            rw [abstractBytesCoherentPtrProv?_none_of_provFree
              (abstractBytesHaveProv_stripAbstractBytesProv bs)]
            cases hC : abstractBytesCoherentPtrProv? bs with
            | none => rw [hC] at h; dsimp only at h; exact h
            | some frag =>
              rw [hC] at h; dsimp only at h
              cases hP : Nat.beq frag.ptrBytes sz with
              | true => rw [hP] at h; dsimp only at h; nomatch h
              | false => rw [hP] at h; dsimp only at h; exact h
          | int _ _ | float _ => exact h

private theorem decodeFieldsBySpan_stripAbstractBytesProv
    (bs : List AbstractByte) (totalSize : Nat) :
    ∀ offsets : List Size,
      decodeFieldsBySpan (stripAbstractBytesProv bs) totalSize offsets =
        decodeFieldsBySpan bs totalSize offsets
  | [] => rfl
  | off :: offRest => by
    unfold decodeFieldsBySpan
    dsimp only
    cases offRest with
    | nil =>
      dsimp only
      cases Nat.ble off.bytes totalSize with
      | false => rfl
      | true =>
        dsimp only
        rw [sliceAbstractBytes_stripAbstractBytesProv]
        cases sliceAbstractBytes bs off.bytes (Nat.sub totalSize off.bytes) with
        | none => rfl
        | some fSlice =>
          dsimp only [Option.map]
          cases Nat.beq (Nat.sub totalSize off.bytes) 0 with
          | true => rfl
          | false =>
            dsimp only
            rw [decodeScalarBytes_stripAbstractBytesProv]
            cases decodeScalarBytes fSlice false with
            | none => rfl
            | some p => rfl
    | cons next rest =>
      dsimp only
      cases Nat.ble off.bytes next.bytes with
      | false => rfl
      | true =>
        dsimp only
        rw [sliceAbstractBytes_stripAbstractBytesProv]
        cases sliceAbstractBytes bs off.bytes (Nat.sub next.bytes off.bytes) with
        | none => rfl
        | some fSlice =>
          dsimp only [Option.map]
          cases Nat.beq (Nat.sub next.bytes off.bytes) 0 with
          | true =>
            dsimp only
            rw [decodeFieldsBySpan_stripAbstractBytesProv bs totalSize (next :: rest)]
          | false =>
            dsimp only
            rw [decodeScalarBytes_stripAbstractBytesProv]
            cases decodeScalarBytes fSlice false with
            | none => rfl
            | some p =>
              dsimp only [Option.map]
              rw [decodeFieldsBySpan_stripAbstractBytesProv bs totalSize (next :: rest)]

private theorem decodeValueFromBytes_adt_multiple_stripAbstractBytesProv
    (fuel : Nat) (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy)
    (idx : LayoutIdx) (l : TypeLayout) (tagLayout : ScalarLayout) (tagField : Nat)
    (variantShapes : List FieldsShape) (bs : List AbstractByte) (v : Value)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .multiple tagLayout tagField variantShapes)
    (hDec : decodeValueFromBytes (fuel + 1) layouts { kind := .adt defPath args, layoutIdx := idx }
        bs = some v) :
    decodeValueFromBytes (fuel + 1) layouts { kind := .adt defPath args, layoutIdx := idx }
        (stripAbstractBytesProv bs) = some v := by
  unfold decodeValueFromBytes at hDec ⊢
  simp only [hLookup, hInhab, length_stripAbstractBytesProv, hVar] at hDec ⊢
  cases hLen : Nat.beq (length bs) l.size.bytes with
  | false => simp only [hLen, Bool.not_false, Bool.or_true] at hDec; nomatch hDec
  | true =>
    simp only [hLen, Bool.not_true, Bool.or_false] at hDec ⊢
    cases hAF : allVariantShapesFieldless variantShapes with
    | false => simp only [hAF] at hDec; nomatch hDec
    | true =>
      simp only [hAF] at hDec ⊢
      cases tagLayout with
      | union _ => nomatch hDec
      | initialized pk vr =>
        dsimp only at hDec ⊢
        have hBody : ∀ (b : Bool) (wOpt : Option Nat),
            (match b, wOpt with
             | true, some tagSz =>
               match
                 match l.fields with
                 | .arbitrary outerOffsets _ =>
                   match get? outerOffsets tagField with
                   | some tagOff => sliceAbstractBytes bs tagOff.bytes tagSz
                   | none => none
                 | .primitive =>
                   match Bool.and (Nat.beq tagField 0) (Nat.beq tagSz l.size.bytes) with
                   | true =>
                     match l.backendRepr with
                     | .scalar _ => sliceAbstractBytes bs 0 tagSz
                     | _ => none
                   | false => none
                 | _ => none with
               | none => none
               | some tagSlice =>
                 match decodeScalarLayoutBytes (.initialized pk vr) tagSlice (layoutPointerBytes layouts) with
                 | some (.scalar tagSc) =>
                   match resolveEnumVariantIdxByTag l.variantDiscriminants tagSc.bits with
                   | some varIdx =>
                     match Nat.blt varIdx (length variantShapes) with
                     | true => some (.aggregate varIdx [])
                     | false => none
                   | none => none
                 | _ => none
             | _, _ => none) = some v →
            (match b, wOpt with
             | true, some tagSz =>
               match
                 match l.fields with
                 | .arbitrary outerOffsets _ =>
                   match get? outerOffsets tagField with
                   | some tagOff => sliceAbstractBytes (stripAbstractBytesProv bs) tagOff.bytes tagSz
                   | none => none
                 | .primitive =>
                   match Bool.and (Nat.beq tagField 0) (Nat.beq tagSz l.size.bytes) with
                   | true =>
                     match l.backendRepr with
                     | .scalar _ => sliceAbstractBytes (stripAbstractBytesProv bs) 0 tagSz
                     | _ => none
                   | false => none
                 | _ => none with
               | none => none
               | some tagSlice =>
                 match decodeScalarLayoutBytes (.initialized pk vr) tagSlice (layoutPointerBytes layouts) with
                 | some (.scalar tagSc) =>
                   match resolveEnumVariantIdxByTag l.variantDiscriminants tagSc.bits with
                   | some varIdx =>
                     match Nat.blt varIdx (length variantShapes) with
                     | true => some (.aggregate varIdx [])
                     | false => none
                   | none => none
                 | _ => none
             | _, _ => none) = some v := by
          intro b wOpt hIn
          cases b with
          | false => nomatch hIn
          | true =>
            cases wOpt with
            | none => nomatch hIn
            | some tagSz =>
              dsimp only at hIn ⊢
              have hFinish : ∀ (off : Nat),
                  (match sliceAbstractBytes bs off tagSz with
                   | none => none
                   | some tagSlice =>
                     match decodeScalarLayoutBytes (.initialized pk vr) tagSlice (layoutPointerBytes layouts) with
                     | some (.scalar tagSc) =>
                       match resolveEnumVariantIdxByTag l.variantDiscriminants tagSc.bits with
                       | some varIdx =>
                         match Nat.blt varIdx (length variantShapes) with
                         | true => some (.aggregate varIdx [])
                         | false => none
                       | none => none
                     | _ => none) = some v →
                  (match sliceAbstractBytes (stripAbstractBytesProv bs) off tagSz with
                   | none => none
                   | some tagSlice =>
                     match decodeScalarLayoutBytes (.initialized pk vr) tagSlice (layoutPointerBytes layouts) with
                     | some (.scalar tagSc) =>
                       match resolveEnumVariantIdxByTag l.variantDiscriminants tagSc.bits with
                       | some varIdx =>
                         match Nat.blt varIdx (length variantShapes) with
                         | true => some (.aggregate varIdx [])
                         | false => none
                       | none => none
                     | _ => none) = some v := by
                intro off hStep
                rw [sliceAbstractBytes_stripAbstractBytesProv]
                cases hSl : sliceAbstractBytes bs off tagSz with
                | none => simp only [hSl] at hStep; nomatch hStep
                | some tagSlice =>
                  simp only [hSl, Option.map] at hStep ⊢
                  cases hTag : decodeScalarLayoutBytes (.initialized pk vr) tagSlice (layoutPointerBytes layouts) with
                  | none => simp only [hTag] at hStep; nomatch hStep
                  | some tagVal =>
                    cases tagVal with
                    | scalar tagSc =>
                      simp only [hTag] at hStep ⊢
                      rw [decodeScalarLayoutBytes_stripAbstractBytesProv_scalar (.initialized pk vr)
                        tagSlice tagSc (layoutPointerBytes layouts) hTag]
                      exact hStep
                    | _ => simp only [hTag] at hStep; nomatch hStep
              cases hF : l.fields with
              | arbitrary outerOffsets memOrd =>
                simp only [hF] at hIn ⊢
                cases hOff : get? outerOffsets tagField with
                | none => simp only [hOff] at hIn; nomatch hIn
                | some tagOff =>
                  simp only [hOff] at hIn ⊢
                  exact hFinish tagOff.bytes hIn
              | primitive =>
                simp only [hF] at hIn ⊢
                cases hP : Bool.and (Nat.beq tagField 0) (Nat.beq tagSz l.size.bytes) with
                | false => simp only [hP] at hIn; nomatch hIn
                | true =>
                  simp only [hP] at hIn ⊢
                  cases hR : l.backendRepr with
                  | scalar s =>
                    simp only [hR] at hIn ⊢
                    exact hFinish 0 hIn
                  | scalarPair _ _ => simp only [hR] at hIn; nomatch hIn
                  | memory => simp only [hR] at hIn; nomatch hIn
              | array _ _ => simp only [hF] at hIn; nomatch hIn
              | union _ => simp only [hF] at hIn; nomatch hIn
        exact hBody _ _ hDec

/--
Stage-1 `TryFromBytes` and `FromZeros` coincide with their legacy models on
inhabited multi-variant ADT layouts.
-/
theorem adt_multiple_stage1_iff_legacy
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (tagLayout : ScalarLayout) (tagField : Nat)
    (variantShapes : List FieldsShape) (P : Value → Prop)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .multiple tagLayout tagField variantShapes) :
    (IsTryFromBytesTyped layouts { kind := .adt defPath args, layoutIdx := idx } P ↔
      IsTryFromBytes layouts { kind := .adt defPath args, layoutIdx := idx } P) ∧
    (IsFromZerosTyped layouts { kind := .adt defPath args, layoutIdx := idx } ↔
      IsFromZeros layouts { kind := .adt defPath args, layoutIdx := idx }) := by
  have hSize : rigidTyByteSize layouts { kind := .adt defPath args, layoutIdx := idx } =
      some l.size.bytes := by
    simp [rigidTyByteSize, hLookup]
  have hEq : ∀ bs, length bs = l.size.bytes → abstractBytesHaveProv bs = false →
      decodeTypedValueFromBytes defaultCodecFuel layouts
          { kind := .adt defPath args, layoutIdx := idx } bs =
        decodeValueFromBytes defaultCodecFuel layouts
          { kind := .adt defPath args, layoutIdx := idx } bs := fun bs hLen hProv =>
    decodeTypedValueFromBytes_adt_multiple_eq_legacy 15 layouts defPath args idx l tagLayout
      tagField variantShapes bs hLookup hInhab hVar hLen hProv
  have hLegacyLen : ∀ bs v,
      decodeValueFromBytes defaultCodecFuel layouts
          { kind := .adt defPath args, layoutIdx := idx } bs = some v →
        length bs = l.size.bytes := by
    intro bs v hDec
    cases hLen : Nat.beq (length bs) l.size.bytes
    · rw [show defaultCodecFuel = 15 + 1 from rfl] at hDec
      unfold decodeValueFromBytes at hDec
      simp only [hLookup, hLen, Bool.not_false, Bool.or_true] at hDec
      nomatch hDec
    · exact Nat.eq_of_beq_eq_true hLen
  have hTypedLen : ∀ bs v,
      decodeTypedValueFromBytes defaultCodecFuel layouts
          { kind := .adt defPath args, layoutIdx := idx } bs = some v →
        length bs = l.size.bytes := by
    intro bs v hDec
    cases hLen : Nat.beq (length bs) l.size.bytes
    · rw [show defaultCodecFuel = 15 + 1 from rfl,
        decodeTypedValueFromBytes_adt_size_mismatch 15 layouts defPath args idx l bs hLookup hLen]
        at hDec
      nomatch hDec
    · exact Nat.eq_of_beq_eq_true hLen
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨sz, hSz, hPred⟩
    refine ⟨sz, hSz, fun bs v hDec => hPred (stripAbstractBytesProv bs) v ?_⟩
    have hLen := hLegacyLen bs v hDec
    rw [hEq (stripAbstractBytesProv bs) (by rw [length_stripAbstractBytesProv, hLen])
      (abstractBytesHaveProv_stripAbstractBytesProv bs)]
    exact decodeValueFromBytes_adt_multiple_stripAbstractBytesProv 15 layouts defPath args idx l
      tagLayout tagField variantShapes bs v hLookup hInhab hVar hDec
  · rintro ⟨sz, hSz, hPred⟩
    refine ⟨sz, hSz, fun bs v hDec => hPred bs v ?_⟩
    have hLen := hTypedLen bs v hDec
    have hBeq : Nat.beq (length bs) l.size.bytes = true := by rw [hLen]; exact Nat.beq_refl _
    rw [show defaultCodecFuel = 15 + 1 from rfl] at hDec ⊢
    simp only [decodeTypedValueFromBytes, hLookup, hInhab, hBeq, Bool.not_true, Bool.or_false, hVar] at hDec
    cases hProv : abstractBytesHaveProv bs with
    | true => simp only [hProv] at hDec; nomatch hDec
    | false => simp only [hProv] at hDec; exact hDec
  · rintro ⟨sz, v, hSz, hDec⟩
    rw [hSize] at hSz
    injection hSz with hSzEq
    subst hSzEq
    exact ⟨_, v, hSize,
      by rw [← hEq _ (length_zeroInitBytes _) (abstractBytesHaveProv_zeroInitBytes _)]; exact hDec⟩
  · rintro ⟨sz, v, hSz, hDec⟩
    rw [hSize] at hSz
    injection hSz with hSzEq
    subst hSzEq
    exact ⟨_, v, hSize,
      by rw [hEq _ (length_zeroInitBytes _) (abstractBytesHaveProv_zeroInitBytes _)]; exact hDec⟩

/--
**Resolution (pointer provenance in scalar-tagged enum tags).** Under the default
`.strictUcg630Ub` policy, Stage-1 rejects pointer-provenance tag bytes on
non-pointer scalar-tagged multi-variant enums (consistent with integer and
single-variant scalar wrappers), while under `.stripProvenance` it strips
provenance and decodes `.aggregate varIdx []`.
-/
theorem adt_multiple_enum_stage1_rejects_tag_provenance
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (bitsWidth varIdx : Nat) (signed : Bool) (validRange : WrappingRange)
    (variantShapes : List FieldsShape) (memoryOrder varMemOrder : List Nat) (pv : Nat × Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants =
      .multiple (.initialized (.int bitsWidth signed) validRange) 0 variantShapes)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (hVarLt : varIdx < scalarModulus l.size.bytes)
    (hInRange : wrappingRangeContains validRange varIdx = true)
    (hGetVar : get? variantShapes varIdx = some (.arbitrary [] varMemOrder))
    (_hNoPtr : backendReprHasPointer l.backendRepr = false := by rfl)
    (hNoDiscr : l.variantDiscriminants = [] := by rfl)
    (hAllFieldless : allVariantShapesFieldless variantShapes = true := by decide)
    (hDense : emptyDiscriminantTableDense (.initialized (.int bitsWidth signed) validRange)
      (length variantShapes) = true := by first | rfl | assumption) :
    abstractBytesHaveProv (encodeLittleEndianBytes varIdx l.size.bytes (some pv)) = true ∧
    decodeTypedValueFromBytes defaultCodecFuel layouts
        { kind := .adt defPath args, layoutIdx := idx }
        (encodeLittleEndianBytes varIdx l.size.bytes (some pv)) = none ∧
    decodeTypedValueFromBytes defaultCodecFuel layouts
        { kind := .adt defPath args, layoutIdx := idx }
        (encodeLittleEndianBytes varIdx l.size.bytes (some pv)) .stripProvenance =
      some (.aggregate varIdx []) := by
  have hPos : 0 < l.size.bytes := by
    cases h : l.size.bytes with
    | zero => rw [h] at hNz; nomatch hNz
    | succ k => exact Nat.succ_pos k
  have hLen := length_encodeLittleEndianBytes (some pv) l.size.bytes varIdx
  have hBeqLen : Nat.beq (length (encodeLittleEndianBytes varIdx l.size.bytes (some pv)))
      l.size.bytes = true := by
    rw [hLen]; exact Nat.beq_refl _
  have hProvTrue :
      abstractBytesHaveProv (encodeLittleEndianBytes varIdx l.size.bytes (some pv)) = true := by
    obtain ⟨k, hk⟩ : ∃ k, l.size.bytes = k + 1 := ⟨l.size.bytes - 1, by omega⟩
    rw [hk]
  have hWidthP :
      scalarLayoutByteWidth (.initialized (.int bitsWidth signed) validRange) (layoutPointerBytes layouts) =
        some l.size.bytes := hWidth
  refine ⟨hProvTrue, ?_, ?_⟩
  · rw [show defaultCodecFuel = 15 + 1 from rfl]
    simp only [decodeTypedValueFromBytes, hLookup, hInhab, hBeqLen, Bool.not_true, Bool.or_false,
      hVar, hProvTrue]
  · rw [show defaultCodecFuel = 15 + 1 from rfl]
    simp only [decodeTypedValueFromBytes, hLookup, hInhab, hBeqLen, Bool.not_true, Bool.or_false,
      hVar]
    rw [decodeValueFromBytes_adt_multiple_enum_scalarLayout 15 layouts defPath args idx l
        (.int bitsWidth signed) validRange variantShapes memoryOrder
        hLookup hInhab hVar hFields hWidthP _ hNoDiscr hAllFieldless hDense,
      hBeqLen]
    dsimp only
    rw [decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange l.size.bytes _
      hWidth (layoutPointerBytes layouts), hBeqLen]
    dsimp only
    rw [decodeScalarBytes_encodeLittleEndianBytes_of_lt l.size.bytes varIdx (some pv) false hPos
      hVarLt]
    dsimp only
    rw [hInRange]
    dsimp only
    rw [blt_length_of_get?_some _ _ _ hGetVar]

/--
**Stage-1 positive characterization of multi-variant fieldless enums.** On an
inhabited `#[repr(Int)]` / `#[repr(u8)]` fieldless enum layout
(`l.variants = .multiple (.initialized (.int bitsWidth signed) validRange) 0 variantShapes`,
`l.fields = .arbitrary [⟨0⟩] memoryOrder`, where every in-range tag `< scalarModulus l.size.bytes`
indexes a fieldless variant `.arbitrary [] _`), for **every** list of type arguments `args`:
1. Every provenance-free `l.size.bytes`-byte image of `bits < scalarModulus l.size.bytes`
   decodes under Stage-1 `decodeTypedValueFromBytes` to `some (.aggregate bits [])` when
   `wrappingRangeContains validRange bits = true` and `none` otherwise;
2. Stage-1 `IsTryFromBytesTyped` enforces `tag < scalarModulus l.size.bytes` and
   `wrappingRangeContains validRange tag = true`;
3. Stage-1 `IsFromZerosTyped` holds iff `wrappingRangeContains validRange 0 = true`.
-/
theorem adt_multiple_fieldless_enum_stage1
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (bitsWidth : Nat) (signed : Bool) (validRange : WrappingRange)
    (variantShapes : List FieldsShape) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants =
      .multiple (.initialized (.int bitsWidth signed) validRange) 0 variantShapes)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (hFieldless :
      ∀ tag < scalarModulus l.size.bytes,
        wrappingRangeContains validRange tag = true →
        ∃ varMemOrder, get? variantShapes tag = some (.arbitrary [] varMemOrder))
    (hNoDiscr : l.variantDiscriminants = [] := by rfl)
    (hAllFieldless : allVariantShapesFieldless variantShapes = true := by decide)
    (hDense : emptyDiscriminantTableDense (.initialized (.int bitsWidth signed) validRange)
      (length variantShapes) = true := by first | rfl | assumption) :
    (∀ bits < scalarModulus l.size.bytes,
      decodeTypedValueFromBytes defaultCodecFuel layouts
          { kind := .adt defPath args, layoutIdx := idx }
          (encodeLittleEndianBytes bits l.size.bytes none) =
        match wrappingRangeContains validRange bits with
        | true => some (.aggregate bits [])
        | false => none) ∧
    IsTryFromBytesTyped layouts { kind := .adt defPath args, layoutIdx := idx }
      (fun v =>
        ∃ (tag : Nat) (vals : List Value) (varOffsets : List Size) (varMemOrder : List Nat),
          v = .aggregate tag vals ∧
          tag < scalarModulus l.size.bytes ∧
          wrappingRangeContains validRange tag = true ∧
          get? variantShapes tag = some (.arbitrary varOffsets varMemOrder)) ∧
    (IsFromZerosTyped layouts { kind := .adt defPath args, layoutIdx := idx } ↔
      wrappingRangeContains validRange 0 = true) := by
  have hIff := adt_multiple_stage1_iff_legacy layouts defPath args idx l
    (.initialized (.int bitsWidth signed) validRange) 0 variantShapes
    (fun v =>
      ∃ (tag : Nat) (vals : List Value) (varOffsets : List Size) (varMemOrder : List Nat),
        v = .aggregate tag vals ∧
        tag < scalarModulus l.size.bytes ∧
        wrappingRangeContains validRange tag = true ∧
        get? variantShapes tag = some (.arbitrary varOffsets varMemOrder))
    hLookup hInhab hVar
  refine ⟨?_, hIff.1.mpr (adt_multiple_enum_scalarLayout_isTryFromBytes layouts defPath args idx l
      bitsWidth signed validRange variantShapes memoryOrder hLookup hInhab hVar hFields hWidth hNoDiscr),
    ?_⟩
  · intro bits hBits
    have hLen := length_encodeLittleEndianBytes none l.size.bytes bits
    rw [show defaultCodecFuel = 15 + 1 from rfl,
      decodeTypedValueFromBytes_adt_multiple_eq_legacy 15 layouts defPath args idx l _ 0
        variantShapes _ hLookup hInhab hVar hLen
        (abstractBytesHaveProv_encodeLittleEndianBytes_none _ _)]
    exact adt_multiple_enum_scalarLayout_decode_encode_eq layouts defPath args idx l bitsWidth
      signed validRange variantShapes memoryOrder hLookup hInhab hVar hFields hNz hWidth hFieldless
      bits none hBits hNoDiscr hAllFieldless hDense
  · rw [hIff.2]
    have hZeroLt : 0 < scalarModulus l.size.bytes := by
      rw [Anneal.Scalars.scalarModulus_eq_two_pow]
      exact Nat.two_pow_pos _
    constructor
    · intro hFZ
      cases hZ : wrappingRangeContains validRange 0
      · exact absurd hFZ (adt_multiple_enum_scalarLayout_not_isFromZeros layouts defPath args idx l
          (.int bitsWidth signed) validRange variantShapes memoryOrder hLookup hInhab hVar hFields
          hNz hWidth hZ)
      · rfl
    · intro hZ
      obtain ⟨varMemOrder0, hVar0⟩ := hFieldless 0 hZeroLt hZ
      exact adt_multiple_enum_scalarLayout_isFromZeros_of_zeroInRange layouts defPath args idx l
        bitsWidth signed validRange variantShapes memoryOrder varMemOrder0 hLookup hInhab hVar
        hFields hNz hWidth hZ hVar0 hNoDiscr hAllFieldless hDense

/--
A full-range multi-variant fieldless enum (`validRange.start = 0`,
`scalarModulus l.size.bytes - 1 ≤ validRange.end_`, with every tag `< scalarModulus l.size.bytes`
indexing a fieldless variant `.arbitrary [] _`, such as a 256-variant `#[repr(u8)]` enum)
satisfies Stage-1 `IsFromBytesTyped`.
-/
theorem adt_multiple_fieldless_enum_fullRange_isFromBytesTyped
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (bitsWidth : Nat) (signed : Bool) (validRange : WrappingRange)
    (variantShapes : List FieldsShape) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants =
      .multiple (.initialized (.int bitsWidth signed) validRange) 0 variantShapes)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hNz : Nat.beq l.size.bytes 0 = false)
    (hWidth : primitiveKindByteWidth (.int bitsWidth signed) = some l.size.bytes)
    (hStart : validRange.start = 0)
    (hEnd : scalarModulus l.size.bytes - 1 ≤ validRange.end_)
    (hFieldless :
      ∀ tag < scalarModulus l.size.bytes,
        ∃ varMemOrder, get? variantShapes tag = some (.arbitrary [] varMemOrder))
    (hNoDiscr : l.variantDiscriminants = [] := by rfl)
    (hAllFieldless : allVariantShapesFieldless variantShapes = true := by decide)
    (hDense : emptyDiscriminantTableDense (.initialized (.int bitsWidth signed) validRange)
      (length variantShapes) = true := by first | rfl | assumption) :
    IsFromBytesTyped layouts { kind := .adt defPath args, layoutIdx := idx } := by
  refine ⟨l.size.bytes, by simp [rigidTyByteSize, hLookup], fun bs hLen hInit hProv => ?_⟩
  have hBeqLen : Nat.beq (length bs) l.size.bytes = true := by
    rw [hLen]; exact Nat.beq_refl _
  have hNzBs : Nat.beq (length bs) 0 = false := by rw [hLen]; exact hNz
  obtain ⟨sv, prov, hSc⟩ := decodeScalarBytes_of_allBytesInitialized bs false hNzBs hInit
  have ⟨_, hSvLt⟩ := decodeScalarBytes_bits_lt bs false sv prov hSc
  rw [hLen] at hSvLt
  have hInRange : wrappingRangeContains validRange sv.bits = true := by
    rcases validRange with ⟨st, en⟩
    dsimp only at hStart hEnd
    subst hStart
    exact (wrappingRangeContains_zero_max_iff en sv.bits).mpr (by omega)
  obtain ⟨varMemOrder, hGet⟩ := hFieldless sv.bits hSvLt
  refine ⟨.aggregate sv.bits [], ?_⟩
  rw [show defaultCodecFuel = 15 + 1 from rfl,
    decodeTypedValueFromBytes_adt_multiple_eq_legacy 15 layouts defPath args idx l _ 0
      variantShapes bs hLookup hInhab hVar hLen hProv,
    decodeValueFromBytes_adt_multiple_enum_scalarLayout 15 layouts defPath args idx l
      (.int bitsWidth signed) validRange variantShapes memoryOrder
      hLookup hInhab hVar hFields hWidth bs hNoDiscr hAllFieldless hDense,
    hBeqLen]
  dsimp only
  rw [decodeScalarLayoutBytes_initialized_int_eq bitsWidth signed validRange l.size.bytes bs
    hWidth, hBeqLen]
  dsimp only
  rw [hSc]
  dsimp only
  rw [hInRange]
  dsimp only
  rw [blt_length_of_get?_some _ _ _ hGet]

/-! ### 7.6 Stage-1 Soundness of `checkFromBytesNicheAware` -/


/--
`true` when Stage-1 decodes every initialized provenance-free image of an
inhabited single-variant `.primitive` layout `fl`: `fl` is zero-sized, or has a
`.scalar` backend of exactly its size covering that width, or has another
backend (raw integer decoding).
-/
def checkStage1PrimitiveFieldLayout (fl : TypeLayout) (ptrBytes : Nat := 8) : Bool :=
  match fl.isUninhabited, fl.variants, fl.fields with
  | false, .single _, .primitive =>
    match Nat.beq fl.size.bytes 0 with
    | true => true
    | false =>
      match fl.backendRepr with
      | .scalar s0 =>
        match scalarLayoutByteWidth s0 ptrBytes with
        | some w => Nat.beq w fl.size.bytes && scalarLayoutCoversWidth s0 ptrBytes
        | none => false
      | _ => true
  | _, _, _ => false

/--
`true` when each field layout index of `fIdxs` resolves to a layout accepted by
`checkFl` that fits inside `size` bytes at its offset.
-/
def checkStage1FieldLayoutsWith (checkFl : TypeLayout → Bool) (layouts : LayoutTable)
    (size : Nat) : List Size → List Nat → Bool
  | [], [] => true
  | off :: offs, fIdx :: fIdxs =>
    match LayoutTable.lookup layouts fIdx with
    | none => false
    | some fl =>
      Nat.ble (off.bytes + fl.size.bytes) size &&
        (checkFl fl && checkStage1FieldLayoutsWith checkFl layouts size offs fIdxs)
  | _, _ => false

/--
`true` when each field layout index of `fIdxs` resolves to a primitive layout
accepted by `checkStage1PrimitiveFieldLayout` that fits inside `size` bytes at
its offset.
-/
def checkStage1FieldLayouts (layouts : LayoutTable) (size : Nat) :
    List Size → List Nat → Bool :=
  checkStage1FieldLayoutsWith (fun fl => checkStage1PrimitiveFieldLayout fl (layoutPointerBytes layouts)) layouts size

/-- `true` when the field offsets are non-decreasing and none exceeds `size`. -/
def checkSpansSorted (size : Nat) : List Size → Bool
  | [] => true
  | [off] => Nat.ble off.bytes size
  | off :: next :: rest => Nat.ble off.bytes next.bytes && checkSpansSorted size (next :: rest)

/-- `true` when the scalar layout `s` has positive width and fits at `off` within `size` bytes. -/
def scalarFitsAt (s : ScalarLayout) (off : Size) (size : Nat) (ptrBytes : Nat := 8) : Bool :=
  match scalarLayoutByteWidth s ptrBytes with
  | some w => Nat.blt 0 w && Nat.ble (off.bytes + w) size
  | none => false

/--
Fuel-bounded recursive Stage-1 decodability checker for an inhabited
single-variant `TypeLayout` `l` under `decodeTypedValueFromBytes fuel layouts`:
supports `.primitive` leaves, `.array stride count` layouts (zero-length or
recursively decodable via `elemFlIdx :: _` or positive-stride raw chunks), and
nested `.arbitrary` structs (both via `l.fieldLayouts` and via full-range
backend scalars / sorted raw spans).
-/
def checkStage1LayoutAux : Nat → LayoutTable → TypeLayout → Bool
  | 0, _, _ => false
  | fuel + 1, layouts, l =>
    match l.isUninhabited, l.variants with
    | false, .single _ =>
      match l.fields with
      | .primitive => checkStage1PrimitiveFieldLayout l (layoutPointerBytes layouts)
      | .array stride count =>
        match Nat.beq count 0 with
        | true => Nat.beq l.size.bytes 0
        | false =>
          Nat.beq l.size.bytes (stride.bytes * count) &&
            match l.fieldLayouts with
            | elemFlIdx :: _ =>
              match LayoutTable.lookup layouts elemFlIdx with
              | some elemFl =>
                Nat.beq elemFl.size.bytes stride.bytes &&
                  checkStage1LayoutAux fuel layouts elemFl
              | none => false
            | [] => Nat.blt 0 stride.bytes
      | .arbitrary [] _ => true
      | .arbitrary (o :: os) _ =>
        match Nat.beq (length l.fieldLayouts) (length (o :: os)) with
        | true =>
          checkStage1FieldLayoutsWith (checkStage1LayoutAux fuel layouts) layouts
            l.size.bytes (o :: os) l.fieldLayouts
        | false =>
          checkBackendReprFullRange l (layoutPointerBytes layouts) &&
            match o :: os, l.backendRepr with
            | [off0], .scalar s0 => scalarFitsAt s0 off0 l.size.bytes (layoutPointerBytes layouts)
            | [off0, off1], .scalarPair s0 s1 =>
              scalarFitsAt s0 off0 l.size.bytes (layoutPointerBytes layouts) &&
                scalarFitsAt s1 off1 l.size.bytes (layoutPointerBytes layouts)
            | _, _ => checkSpansSorted l.size.bytes (o :: os)
      | .union _ => false
    | _, _ => false

/--
Layout-side companion of `checkFromBytesNicheAware` for Stage-1 ADT decoding at
`defaultCodecFuel` (`16 = 15 + 1`). `checkFromBytesNicheAware` inspects the type
arguments, field offsets, and outer backend valid ranges, while Stage-1 decodes
an ADT recursively through its `l.fieldLayouts` (primitives, arrays, or nested
structs checked by `checkStage1LayoutAux 15`) or, when `l.fieldLayouts` does not
match `offsets`, through its backend scalars (`scalarFitsAt`) or sorted spans
(`checkSpansSorted`).
-/
def checkAdtStage1Decodable (layouts : LayoutTable) (l : TypeLayout) : Bool :=
  match l.fields with
  | .arbitrary [] _ => true
  | .arbitrary (o :: os) _ =>
    match Nat.beq (length l.fieldLayouts) (length (o :: os)) with
    | true =>
      checkStage1FieldLayoutsWith (checkStage1LayoutAux 15 layouts) layouts
        l.size.bytes (o :: os) l.fieldLayouts
    | false =>
      match o :: os, l.backendRepr with
      | [off0], .scalar s0 => scalarFitsAt s0 off0 l.size.bytes (layoutPointerBytes layouts)
      | [off0, off1], .scalarPair s0 s1 =>
        scalarFitsAt s0 off0 l.size.bytes (layoutPointerBytes layouts) &&
          scalarFitsAt s1 off1 l.size.bytes (layoutPointerBytes layouts)
      | _, _ => checkSpansSorted l.size.bytes (o :: os)
  | .array stride count =>
    match Nat.beq count 0 with
    | true => Nat.beq l.size.bytes 0
    | false =>
      Nat.beq l.size.bytes (stride.bytes * count) &&
        match l.fieldLayouts with
        | elemFlIdx :: _ =>
          match LayoutTable.lookup layouts elemFlIdx with
          | some elemFl =>
            Nat.beq elemFl.size.bytes stride.bytes &&
              checkStage1LayoutAux 15 layouts elemFl
          | none => false
        | [] => Nat.blt 0 stride.bytes
  | .primitive => checkStage1PrimitiveFieldLayout l (layoutPointerBytes layouts)
  | .union _ => false

/-- Stage-1 companion of `checkFromBytesNicheAware` for every type. -/
def checkStage1Decodable (layouts : LayoutTable) (ty : Ty) : Bool :=
  match ty.kind with
  | .adt _ _ =>
    match LayoutTable.lookup layouts ty.layoutIdx with
    | some l => checkAdtStage1Decodable layouts l
    | none => false
  | k => arrayLayoutStage1Consistent layouts k ty.layoutIdx

/-- `sliceAbstractBytes` of an in-bounds window is the corresponding `drop`/`take`. -/
theorem sliceAbstractBytes_eq_of_le
    (bs : List AbstractByte) (off len : Nat) (h : off + len ≤ length bs) :
    sliceAbstractBytes bs off len = some ((bs.drop off).take len) := by
  have h' : Nat.ble (Nat.add off len) (length bs) = true := Nat.ble_eq_true_of_le h
  unfold sliceAbstractBytes
  rw [h', takeAbstractBytes_eq_take, dropAbstractBytes_eq_drop]

theorem length_drop_take_of_le
    (bs : List AbstractByte) (off len : Nat) (h : off + len ≤ length bs) :
    length ((bs.drop off).take len) = len := by
  change ((bs.drop off).take len).length = len
  rw [List.length_take, List.length_drop]
  change off + len ≤ bs.length at h
  omega

theorem checkSpansSorted_head_le (size : Nat) :
    ∀ (off : Size) (rest : List Size),
      checkSpansSorted size (off :: rest) = true → off.bytes ≤ size
  | off, [], h => Nat.le_of_ble_eq_true h
  | off, next :: rest, h => by
    simp only [checkSpansSorted, Bool.and_eq_true] at h
    have h1 := checkSpansSorted_head_le size next rest h.2
    have h2 := Nat.le_of_ble_eq_true h.1
    omega

/--
`decodeFieldsBySpan` decodes every initialized image of `size` bytes when the
offsets are sorted within `size` (`checkSpansSorted`).
-/
theorem decodeFieldsBySpan_of_checkSpansSorted
    (bs : List AbstractByte) (size : Nat) (hLen : length bs = size)
    (hInit : allBytesInitialized bs = true) :
    ∀ offs : List Size, checkSpansSorted size offs = true →
      ∃ vals, decodeFieldsBySpan bs size offs = some vals
  | [], _ => ⟨[], rfl⟩
  | [off], h => by
    have hLe : off.bytes ≤ size := Nat.le_of_ble_eq_true h
    have hIn : off.bytes + (size - off.bytes) ≤ length bs := by omega
    have hSliceLen := length_drop_take_of_le bs _ _ hIn
    have hSliceInit := allBytesInitialized_take (size - off.bytes)
      (allBytesInitialized_drop off.bytes hInit)
    unfold decodeFieldsBySpan
    dsimp only
    rw [show Nat.sub size off.bytes = size - off.bytes from rfl]
    simp only [Nat.ble_eq_true_of_le hLe, sliceAbstractBytes_eq_of_le bs _ _ hIn]
    cases hZ : Nat.beq (size - off.bytes) 0
    · obtain ⟨sv, prov, hSc⟩ := decodeScalarBytes_of_allBytesInitialized _ false
        (by rw [hSliceLen]; exact hZ) hSliceInit
      simp only [hSc]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | off :: next :: rest, h => by
    simp only [checkSpansSorted, Bool.and_eq_true] at h
    have hLe : off.bytes ≤ next.bytes := Nat.le_of_ble_eq_true h.1
    have hNextLe : next.bytes ≤ size := checkSpansSorted_head_le size next rest h.2
    have hIn : off.bytes + (next.bytes - off.bytes) ≤ length bs := by omega
    have hSliceLen := length_drop_take_of_le bs _ _ hIn
    have hSliceInit := allBytesInitialized_take (next.bytes - off.bytes)
      (allBytesInitialized_drop off.bytes hInit)
    obtain ⟨vs, hVs⟩ := decodeFieldsBySpan_of_checkSpansSorted bs size hLen hInit
      (next :: rest) h.2
    unfold decodeFieldsBySpan
    dsimp only
    rw [show Nat.sub next.bytes off.bytes = next.bytes - off.bytes from rfl]
    simp only [Nat.ble_eq_true_of_le hLe, sliceAbstractBytes_eq_of_le bs _ _ hIn]
    rw [hVs]
    cases hZ : Nat.beq (next.bytes - off.bytes) 0
    · obtain ⟨sv, prov, hSc⟩ := decodeScalarBytes_of_allBytesInitialized _ false
        (by rw [hSliceLen]; exact hZ) hSliceInit
      simp only [hSc]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/--
Stage-1 decodes every initialized provenance-free image of a field layout
accepted by `checkStage1PrimitiveFieldLayout`.
-/
theorem decodeTypedValueFromBytes_of_checkStage1PrimitiveFieldLayout
    (fuel : Nat) (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy)
    (fIdx : LayoutIdx) (fl : TypeLayout) (bs : List AbstractByte)
    (hFLookup : LayoutTable.lookup layouts fIdx = some fl)
    (hCheck : checkStage1PrimitiveFieldLayout fl (layoutPointerBytes layouts) = true)
    (hLen : length bs = fl.size.bytes)
    (hInit : allBytesInitialized bs = true)
    (hProv : abstractBytesHaveProv bs = false) :
    ∃ v, decodeTypedValueFromBytes (fuel + 1) layouts
      { kind := .adt defPath args, layoutIdx := fIdx } bs = some v := by
  rcases fl with ⟨⟨sz⟩, falign, frepr, ffields, fvariants, funinh, ffls⟩
  have hBeqLen : Nat.beq (length bs) sz = true := by
    rw [hLen]; exact Nat.beq_refl _
  cases funinh <;> cases fvariants <;> cases ffields <;>
    simp only [checkStage1PrimitiveFieldLayout, Bool.false_eq_true] at hCheck
  case false.single.primitive vi =>
    cases hZ : Nat.beq sz 0
    · rw [hZ] at hCheck
      cases frepr with
      | scalar s0 =>
        dsimp only at hCheck
        cases hW : scalarLayoutByteWidth s0 (layoutPointerBytes layouts) <;> rw [hW] at hCheck
        · nomatch hCheck
        case some w =>
          simp only [Bool.and_eq_true] at hCheck
          have hWEq : w = sz := Nat.eq_of_beq_eq_true hCheck.1
          subst hWEq
          obtain ⟨sv, hSv⟩ := decodeScalarLayoutBytesNoForge_of_coversWidth s0 w bs
            (layoutPointerBytes layouts) hCheck.2 hW hLen hInit hProv
          refine ⟨.scalar sv, ?_⟩
          simp only [decodeTypedValueFromBytes, hFLookup, hBeqLen, Bool.not_true, Bool.or_false,
            hZ, hSv]
      | scalarPair s0 s1 =>
        have hNz : Nat.beq (length bs) 0 = false := by rw [hLen]; exact hZ
        obtain ⟨sv, prov, hSc⟩ := decodeScalarBytes_of_allBytesInitialized bs false hNz hInit
        refine ⟨.scalar sv, ?_⟩
        simp only [decodeTypedValueFromBytes, hFLookup, hBeqLen, Bool.not_true, Bool.or_false,
          hZ, hProv, hSc]
      | memory =>
        have hNz : Nat.beq (length bs) 0 = false := by rw [hLen]; exact hZ
        obtain ⟨sv, prov, hSc⟩ := decodeScalarBytes_of_allBytesInitialized bs false hNz hInit
        refine ⟨.scalar sv, ?_⟩
        simp only [decodeTypedValueFromBytes, hFLookup, hBeqLen, Bool.not_true, Bool.or_false,
          hZ, hProv, hSc]
    · refine ⟨.unit, ?_⟩
      simp only [decodeTypedValueFromBytes, hFLookup, hBeqLen, Bool.not_true, Bool.or_false, hZ]

/--
`decodeFieldsByLayoutIdxs` succeeds on every initialized provenance-free image
whose field layouts pass `checkStage1FieldLayoutsWith checkFl`.
-/
theorem decodeFieldsByLayoutIdxs_of_checkStage1FieldLayoutsWith
    (checkFl : TypeLayout → Bool)
    (decodeByLayout : Nat → List AbstractByte → Option Value)
    (layouts : LayoutTable) (bs : List AbstractByte)
    (hFlSound :
      ∀ (fIdx : LayoutIdx) (fl : TypeLayout) (fSlice : List AbstractByte),
        LayoutTable.lookup layouts fIdx = some fl →
        checkFl fl = true →
        length fSlice = fl.size.bytes →
        allBytesInitialized fSlice = true →
        abstractBytesHaveProv fSlice = false →
        ∃ v, decodeByLayout fIdx fSlice = some v)
    (hInit : allBytesInitialized bs = true) (hProv : abstractBytesHaveProv bs = false) :
    ∀ (offs : List Size) (fIdxs : List Nat),
      checkStage1FieldLayoutsWith checkFl layouts (length bs) offs fIdxs = true →
      ∃ vals, decodeFieldsByLayoutIdxs decodeByLayout layouts bs offs fIdxs = some vals
  | [], [], _ => ⟨[], rfl⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | off :: offs, fIdx :: fIdxs, h => by
    unfold checkStage1FieldLayoutsWith at h
    cases hFL : LayoutTable.lookup layouts fIdx <;> rw [hFL] at h
    · nomatch h
    case some fl =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hFit, hOk, hRest⟩ := h
      have hIn : off.bytes + fl.size.bytes ≤ length bs := Nat.le_of_ble_eq_true hFit
      obtain ⟨v, hV⟩ :=
        hFlSound fIdx fl ((bs.drop off.bytes).take fl.size.bytes) hFL hOk
          (length_drop_take_of_le bs _ _ hIn)
          (allBytesInitialized_take _ (allBytesInitialized_drop _ hInit))
          (abstractBytesHaveProv_take _ (abstractBytesHaveProv_drop _ hProv))
      obtain ⟨vs, hVs⟩ := decodeFieldsByLayoutIdxs_of_checkStage1FieldLayoutsWith checkFl
        decodeByLayout layouts bs hFlSound hInit hProv offs fIdxs hRest
      refine ⟨v :: vs, ?_⟩
      unfold decodeFieldsByLayoutIdxs
      rw [hFL]
      dsimp only
      rw [sliceAbstractBytes_eq_of_le bs _ _ hIn]
      dsimp only
      rw [hV]
      dsimp only
      rw [hVs]

/--
`decodeFieldsByLayoutIdxs` succeeds on every initialized provenance-free image
whose field layouts pass `checkStage1FieldLayouts`.
-/
theorem decodeFieldsByLayoutIdxs_of_checkStage1FieldLayouts
    (fuel : Nat) (layouts : LayoutTable) (bs : List AbstractByte)
    (hInit : allBytesInitialized bs = true) (hProv : abstractBytesHaveProv bs = false)
    (offs : List Size) (fIdxs : List Nat)
    (h : checkStage1FieldLayouts layouts (length bs) offs fIdxs = true) :
    ∃ vals,
      decodeFieldsByLayoutIdxs
        (fun fIdx fSlice =>
          decodeTypedValueFromBytes (fuel + 1) layouts
            { kind := .adt "" [], layoutIdx := fIdx } fSlice)
        layouts bs offs fIdxs = some vals :=
  decodeFieldsByLayoutIdxs_of_checkStage1FieldLayoutsWith
    (fun fl => checkStage1PrimitiveFieldLayout fl (layoutPointerBytes layouts))
    (fun fIdx fSlice =>
      decodeTypedValueFromBytes (fuel + 1) layouts { kind := .adt "" [], layoutIdx := fIdx } fSlice)
    layouts bs
    (fun fIdx fl fSlice hFL hPrim hLen hSInit hSProv =>
      decodeTypedValueFromBytes_of_checkStage1PrimitiveFieldLayout fuel layouts "" [] fIdx fl
        fSlice hFL hPrim hLen hSInit hSProv)
    hInit hProv offs fIdxs h

theorem scalarModulus_le_of_le {w sz : Nat} (h : w ≤ sz) :
    scalarModulus w ≤ scalarModulus sz := by
  rw [Anneal.Scalars.scalarModulus_eq_two_pow, Anneal.Scalars.scalarModulus_eq_two_pow]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 h)

/--
A lone `.scalar` backend that fits inside the layout covers its own width once
`checkBackendReprFullRange` holds: the layout-wide range check implies the
narrower range check.
-/
theorem scalarLayoutCoversWidth_of_scalar_fullRange
    (l : TypeLayout) (s0 : ScalarLayout) (w : Nat) (ptrBytes : Nat := 8)
    (hRepr : l.backendRepr = .scalar s0)
    (hFull : checkBackendReprFullRange l ptrBytes = true)
    (hWidth : scalarLayoutByteWidth s0 ptrBytes = some w) (hPos : 0 < w) (hLe : w ≤ l.size.bytes) :
    scalarLayoutCoversWidth s0 ptrBytes = true := by
  unfold checkBackendReprFullRange at hFull
  rw [hRepr] at hFull
  unfold scalarLayoutCoversWidth
  rw [hWidth]
  have hBlt : Nat.blt 0 w = true := Nat.blt_eq.mpr hPos
  cases s0 with
  | initialized pk vr =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hFull
    obtain ⟨hStart, hEnd⟩ := hFull
    have hEnd' := Nat.le_of_ble_eq_true hEnd
    have hMono := scalarModulus_le_of_le hLe
    have hBle : Nat.ble (scalarModulus w - 1) vr.end_ = true := Nat.ble_eq_true_of_le (by omega)
    simp only [hBlt, hStart, Nat.beq_refl, hBle, Bool.and_self]
  | union pk => simp only [hBlt, Bool.and_self]

/--
Stage-1 `decodeTypedValueFromBytes fuel` succeeds on every initialized
provenance-free image of any layout accepted by `checkStage1LayoutAux fuel`,
including nested structs and fixed-size array field layouts.
-/
theorem decodeTypedValueFromBytes_of_checkStage1LayoutAux :
    ∀ (fuel : Nat) (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy)
      (idx : LayoutIdx) (l : TypeLayout) (bs : List AbstractByte),
      LayoutTable.lookup layouts idx = some l →
      checkStage1LayoutAux fuel layouts l = true →
      length bs = l.size.bytes →
      allBytesInitialized bs = true →
      abstractBytesHaveProv bs = false →
      ∃ v, decodeTypedValueFromBytes fuel layouts
        { kind := .adt defPath args, layoutIdx := idx } bs = some v
  | 0, _, _, _, _, _, _, _, hCheck, _, _, _ => nomatch hCheck
  | fuel + 1, layouts, defPath, args, idx, l, bs, hLookup, hCheck, hLen, hInit, hProv => by
    have hBeqLen : Nat.beq (length bs) l.size.bytes = true := by
      rw [hLen]; exact Nat.beq_refl _
    unfold checkStage1LayoutAux at hCheck
    cases hInhab : l.isUninhabited <;> rw [hInhab] at hCheck
    · cases hVar : l.variants <;> rw [hVar] at hCheck
      · nomatch hCheck
      case single variantIdx =>
        dsimp only at hCheck
        cases hF : l.fields <;> rw [hF] at hCheck
        · -- .primitive
          exact decodeTypedValueFromBytes_of_checkStage1PrimitiveFieldLayout fuel layouts defPath
            args idx l bs hLookup hCheck hLen hInit hProv
        · -- .union
          nomatch hCheck
        case array stride count =>
          dsimp only at hCheck
          cases hC0 : Nat.beq count 0 <;> rw [hC0] at hCheck
          · simp only [Bool.and_eq_true] at hCheck
            obtain ⟨hSzMul, hArrRest⟩ := hCheck
            have hLenMul : length bs = stride.bytes * count := by
              rw [hLen]; exact Nat.eq_of_beq_eq_true hSzMul
            cases hFLs : l.fieldLayouts <;> rw [hFLs] at hArrRest
            · have hStridePos : 0 < stride.bytes := Nat.blt_eq.mp hArrRest
              obtain ⟨vals, hVals⟩ :=
                decodeArrayChunksWith_of_allBytesInitialized_provFree
                  (fun chunk =>
                    match decodeScalarBytes chunk false with
                    | .some (sv, _) => .some (.scalar sv)
                    | .none => .none)
                  stride.bytes
                  (fun chunk hl hi _ => by
                    have hNzChunk : Nat.beq (length chunk) 0 = false := by
                      rw [hl]
                      cases hSb : stride.bytes with
                      | zero => omega
                      | succ _ => rfl
                    obtain ⟨sv, prov, hSc⟩ :=
                      decodeScalarBytes_of_allBytesInitialized chunk false hNzChunk hi
                    exact ⟨.scalar sv, by rw [hSc]⟩)
                  count bs hLenMul hInit hProv
              refine ⟨.aggregate variantIdx vals, ?_⟩
              unfold decodeTypedValueFromBytes
              simp only [hLookup, hInhab, hBeqLen, Bool.not_true, Bool.or_false, hVar, hF, hC0,
                hFLs, hProv]
              unfold decodeValueFromBytes
              simp only [hLookup, hInhab, hBeqLen, Bool.not_true, Bool.or_false, hVar, hF]
              change
                (match
                    decodeArrayChunksWith
                      (fun chunk =>
                        match decodeScalarBytes chunk false with
                        | some (sv, _) => some (.scalar sv)
                        | none => none)
                      stride.bytes count bs with
                  | some vals => some (.aggregate variantIdx vals)
                  | none => none : Option Value) = _
              rw [hVals]
            case cons elemFlIdx flRest =>
              dsimp only at hArrRest
              cases hEL : LayoutTable.lookup layouts elemFlIdx <;> rw [hEL] at hArrRest
              · nomatch hArrRest
              case some elemFl =>
                simp only [Bool.and_eq_true] at hArrRest
                obtain ⟨hESzBeq, hECheck⟩ := hArrRest
                have hESz : elemFl.size.bytes = stride.bytes := Nat.eq_of_beq_eq_true hESzBeq
                obtain ⟨vals, hVals⟩ :=
                  decodeArrayChunksWith_of_allBytesInitialized_provFree
                    (decodeTypedValueFromBytes fuel layouts
                      { kind := .adt "" [], layoutIdx := elemFlIdx })
                    stride.bytes
                    (fun chunk hl hi hp =>
                      decodeTypedValueFromBytes_of_checkStage1LayoutAux fuel layouts "" []
                        elemFlIdx elemFl chunk hEL hECheck (by rw [hESz]; exact hl) hi hp)
                    count bs hLenMul hInit hProv
                refine ⟨.aggregate variantIdx vals, ?_⟩
                unfold decodeTypedValueFromBytes
                simp only [hLookup, hInhab, hBeqLen, Bool.not_true, Bool.or_false, hVar, hF, hC0,
                  hFLs, hVals]
          · have hSz0 : l.size.bytes = 0 := Nat.eq_of_beq_eq_true hCheck
            have hBsNil : bs = [] := by
              cases bs with
              | nil => rfl
              | cons _ _ => simp [length, hSz0] at hLen
            subst hBsNil
            refine ⟨.aggregate variantIdx [], ?_⟩
            unfold decodeTypedValueFromBytes
            simp only [hLookup, hInhab, hBeqLen, Bool.not_true, Bool.or_false, hVar, hF, hC0]
        case arbitrary offsets memOrder =>
          cases offsets with
          | nil =>
            refine ⟨.aggregate variantIdx [], ?_⟩
            simp only [decodeTypedValueFromBytes, hLookup, hInhab, hBeqLen, Bool.not_true,
              Bool.or_false, hVar, hF]
          | cons o os =>
            dsimp only at hCheck
            cases hFL : Nat.beq (length l.fieldLayouts) (length (o :: os)) <;> rw [hFL] at hCheck
            · simp only [Bool.and_eq_true] at hCheck
              obtain ⟨hFull, hStage1⟩ := hCheck
              rcases os with _ | ⟨o1, _ | ⟨o2, os''⟩⟩
              · cases hR : l.backendRepr with
                | scalar s0 =>
                  rw [hR] at hStage1
                  dsimp only at hStage1
                  unfold scalarFitsAt at hStage1
                  cases hW : scalarLayoutByteWidth s0 (layoutPointerBytes layouts) <;> rw [hW] at hStage1
                  · nomatch hStage1
                  case some w =>
                    simp only [Bool.and_eq_true, Nat.blt_eq] at hStage1
                    obtain ⟨hPos, hFit⟩ := hStage1
                    have hIn : o.bytes + w ≤ length bs := by
                      have := Nat.le_of_ble_eq_true hFit; omega
                    have hCov := scalarLayoutCoversWidth_of_scalar_fullRange l s0 w
                      (layoutPointerBytes layouts) hR hFull hW hPos
                      (Nat.le_trans (Nat.le_add_left w o.bytes) (Nat.le_of_ble_eq_true hFit))
                    obtain ⟨sv, hSv⟩ := decodeScalarLayoutBytesNoForge_of_coversWidth s0 w
                      ((bs.drop o.bytes).take w) (layoutPointerBytes layouts) hCov hW
                      (length_drop_take_of_le bs _ _ hIn)
                      (allBytesInitialized_take _ (allBytesInitialized_drop _ hInit))
                      (abstractBytesHaveProv_take _ (abstractBytesHaveProv_drop _ hProv))
                    refine ⟨.aggregate variantIdx [.scalar sv], ?_⟩
                    simp only [decodeTypedValueFromBytes, hLookup, hInhab, hBeqLen, Bool.not_true,
                      Bool.or_false, hVar, hF, hFL, hR, hW, sliceAbstractBytes_eq_of_le bs _ _ hIn,
                      hSv]
                | scalarPair s0 s1 =>
                  rw [hR] at hStage1
                  obtain ⟨vals, hVals⟩ :=
                    decodeFieldsBySpan_of_checkSpansSorted bs l.size.bytes hLen hInit _ hStage1
                  exact ⟨.aggregate variantIdx vals, by
                    simp only [decodeTypedValueFromBytes, hLookup, hInhab, hBeqLen, Bool.not_true,
                      Bool.or_false, hVar, hF, hFL, hR, hProv, hVals]⟩
                | memory =>
                  rw [hR] at hStage1
                  obtain ⟨vals, hVals⟩ :=
                    decodeFieldsBySpan_of_checkSpansSorted bs l.size.bytes hLen hInit _ hStage1
                  exact ⟨.aggregate variantIdx vals, by
                    simp only [decodeTypedValueFromBytes, hLookup, hInhab, hBeqLen, Bool.not_true,
                      Bool.or_false, hVar, hF, hFL, hR, hProv, hVals]⟩
              · cases hR : l.backendRepr with
                | scalar s0 =>
                  rw [hR] at hStage1
                  obtain ⟨vals, hVals⟩ :=
                    decodeFieldsBySpan_of_checkSpansSorted bs l.size.bytes hLen hInit _ hStage1
                  exact ⟨.aggregate variantIdx vals, by
                    simp only [decodeTypedValueFromBytes, hLookup, hInhab, hBeqLen, Bool.not_true,
                      Bool.or_false, hVar, hF, hFL, hR, hProv, hVals]⟩
                | scalarPair s0 s1 =>
                  rw [hR] at hStage1
                  dsimp only at hStage1
                  unfold scalarFitsAt at hStage1
                  cases hW0 : scalarLayoutByteWidth s0 (layoutPointerBytes layouts) <;> rw [hW0] at hStage1
                  · simp only [Bool.false_and, Bool.false_eq_true] at hStage1
                  case some w0 =>
                  cases hW1 : scalarLayoutByteWidth s1 (layoutPointerBytes layouts) <;> rw [hW1] at hStage1
                  · simp only [Bool.and_false, Bool.false_eq_true] at hStage1
                  case some w1 =>
                  simp only [Bool.and_eq_true, Nat.blt_eq] at hStage1
                  obtain ⟨⟨_, hFit0⟩, ⟨_, hFit1⟩⟩ := hStage1
                  have hIn0 : o.bytes + w0 ≤ length bs := by
                    have := Nat.le_of_ble_eq_true hFit0; omega
                  have hIn1 : o1.bytes + w1 ≤ length bs := by
                    have := Nat.le_of_ble_eq_true hFit1; omega
                  unfold checkBackendReprFullRange at hFull
                  rw [hR] at hFull
                  simp only [Bool.and_eq_true] at hFull
                  obtain ⟨sv0, hSv0⟩ := decodeScalarLayoutBytesNoForge_of_coversWidth s0 w0
                    ((bs.drop o.bytes).take w0) (layoutPointerBytes layouts) hFull.1 hW0
                    (length_drop_take_of_le bs _ _ hIn0)
                    (allBytesInitialized_take _ (allBytesInitialized_drop _ hInit))
                    (abstractBytesHaveProv_take _ (abstractBytesHaveProv_drop _ hProv))
                  obtain ⟨sv1, hSv1⟩ := decodeScalarLayoutBytesNoForge_of_coversWidth s1 w1
                    ((bs.drop o1.bytes).take w1) (layoutPointerBytes layouts) hFull.2 hW1
                    (length_drop_take_of_le bs _ _ hIn1)
                    (allBytesInitialized_take _ (allBytesInitialized_drop _ hInit))
                    (abstractBytesHaveProv_take _ (abstractBytesHaveProv_drop _ hProv))
                  refine ⟨.aggregate variantIdx [.scalar sv0, .scalar sv1], ?_⟩
                  simp only [decodeTypedValueFromBytes, hLookup, hInhab, hBeqLen, Bool.not_true,
                    Bool.or_false, hVar, hF, hFL, hR, hW0, hW1,
                    sliceAbstractBytes_eq_of_le bs _ _ hIn0,
                    sliceAbstractBytes_eq_of_le bs _ _ hIn1, hSv0, hSv1]
                | memory =>
                  rw [hR] at hStage1
                  obtain ⟨vals, hVals⟩ :=
                    decodeFieldsBySpan_of_checkSpansSorted bs l.size.bytes hLen hInit _ hStage1
                  exact ⟨.aggregate variantIdx vals, by
                    simp only [decodeTypedValueFromBytes, hLookup, hInhab, hBeqLen, Bool.not_true,
                      Bool.or_false, hVar, hF, hFL, hR, hProv, hVals]⟩
              · have hSorted : checkSpansSorted l.size.bytes (o :: o1 :: o2 :: os'') = true := by
                  cases hR : l.backendRepr <;> rw [hR] at hStage1 <;> exact hStage1
                obtain ⟨vals, hVals⟩ :=
                  decodeFieldsBySpan_of_checkSpansSorted bs l.size.bytes hLen hInit _ hSorted
                exact ⟨.aggregate variantIdx vals, by
                  simp only [decodeTypedValueFromBytes, hLookup, hInhab, hBeqLen, Bool.not_true,
                    Bool.or_false, hVar, hF, hFL, hProv, hVals]⟩
            · rw [← hLen] at hCheck
              obtain ⟨vals, hVals⟩ :=
                decodeFieldsByLayoutIdxs_of_checkStage1FieldLayoutsWith
                  (checkStage1LayoutAux fuel layouts)
                  (fun fIdx fSlice =>
                    decodeTypedValueFromBytes fuel layouts
                      { kind := .adt "" [], layoutIdx := fIdx } fSlice)
                  layouts bs
                  (fun fIdx fl fSlice hFLookup hFCheck hSLen hSInit hSProv =>
                    decodeTypedValueFromBytes_of_checkStage1LayoutAux fuel layouts "" [] fIdx fl
                      fSlice hFLookup hFCheck hSLen hSInit hSProv)
                  hInit hProv (o :: os) l.fieldLayouts hCheck
              refine ⟨.aggregate variantIdx vals, ?_⟩
              unfold decodeTypedValueFromBytes
              simp only [hLookup, hInhab, hBeqLen, Bool.not_true, Bool.or_false, hVar, hF, hFL]
              rw [hVals]
      · nomatch hCheck
    · nomatch hCheck

/--
**Stage-1 `FromBytes` for single-variant ADT layouts.** An inhabited
single-variant ADT layout whose backend passes `checkBackendReprFullRange` and
whose decoding shape passes `checkAdtStage1Decodable` decodes every initialized
provenance-free image of its size under Stage-1, for every list of type
arguments (including structs with nested struct or fixed-size array fields in
`l.fieldLayouts`).
-/
theorem adt_isFromBytesTyped_of_checkAdtStage1Decodable
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFull : checkBackendReprFullRange l (layoutPointerBytes layouts) = true)
    (hStage1 : checkAdtStage1Decodable layouts l = true) :
    IsFromBytesTyped layouts { kind := .adt defPath args, layoutIdx := idx } := by
  have hAux : checkStage1LayoutAux defaultCodecFuel layouts l = true := by
    rw [show defaultCodecFuel = 15 + 1 from rfl]
    unfold checkStage1LayoutAux
    rw [hInhab, hVar]
    dsimp only
    unfold checkAdtStage1Decodable at hStage1
    cases hF : l.fields <;> rw [hF] at hStage1
    · exact hStage1
    · nomatch hStage1
    · exact hStage1
    case arbitrary offsets memOrder =>
      cases offsets with
      | nil => rfl
      | cons o os =>
        dsimp only at hStage1 ⊢
        cases hFL : Nat.beq (length l.fieldLayouts) (length (o :: os)) <;>
          rw [hFL] at hStage1
        · dsimp only at hStage1 ⊢
          rw [hFull, hStage1]
          rfl
        · exact hStage1
  refine ⟨l.size.bytes, by simp [rigidTyByteSize, hLookup], fun bs hLen hInit hProv => ?_⟩
  exact decodeTypedValueFromBytes_of_checkStage1LayoutAux defaultCodecFuel layouts defPath args
    idx l bs hLookup hAux hLen hInit hProv

/--
**Stage-1 soundness of `checkFromBytesNicheAware`.** A type accepted by
`checkFromBytesNicheAware` whose layout also passes the Stage-1 companion
`checkStage1Decodable` is Stage-1 `FromBytes` and `FromZeros`: every initialized
provenance-free image of its size decodes under `decodeTypedValueFromBytes`.
-/
theorem checkFromBytesNicheAware_stage1_sound
    (layouts : LayoutTable) (ty : Ty)
    (hCheck : checkFromBytesNicheAware layouts ty = true)
    (hStage1 : checkStage1Decodable layouts ty = true) :
    IsFromBytesTyped layouts ty ∧ IsFromZerosTyped layouts ty := by
  have hFB : IsFromBytesTyped layouts ty := by
    rcases ty with ⟨kind, idx⟩
    unfold checkFromBytesNicheAware at hCheck
    simp only [Bool.and_eq_true] at hCheck
    obtain ⟨hCFB, hNiche⟩ := hCheck
    unfold checkFromBytes at hCFB
    split at hCFB
    case isTrue hBase =>
      have hArr : arrayLayoutStage1Consistent layouts kind idx = true := by
        unfold checkStage1Decodable at hStage1
        cases kind with
        | adt d a => nomatch hBase
        | _ => exact hStage1
      exact checkBaseFromBytesKind_isFromBytesTyped layouts kind idx hBase hArr
    case isFalse =>
      cases kind with
      | adt defPath fks =>
        cases fks with
        | nil => nomatch hCFB
        | cons fk rest =>
          dsimp only at hCFB hNiche
          unfold checkAdtContiguousLayout at hCFB
          dsimp only at hCFB
          unfold checkStage1Decodable at hStage1
          dsimp only at hStage1
          cases hL : LayoutTable.lookup layouts idx <;> rw [hL] at hCFB hNiche hStage1
          · nomatch hCFB
          case some l =>
            dsimp only at hCFB hNiche hStage1
            cases hU : l.isUninhabited <;> rw [hU] at hCFB
            · cases hV : l.variants with
              | single vi =>
                exact adt_isFromBytesTyped_of_checkAdtStage1Decodable layouts defPath
                  (fk :: rest) idx l vi hL hU hV hNiche hStage1
              | empty =>
                rw [hV] at hCFB
                cases hF : l.fields <;> rw [hF] at hCFB <;> nomatch hCFB
              | multiple t tf vs =>
                rw [hV] at hCFB
                cases hF : l.fields <;> rw [hF] at hCFB <;> nomatch hCFB
            · nomatch hCFB
      | _ => nomatch hCFB
  exact ⟨hFB, isFromBytesTyped_implies_isFromZerosTyped layouts ty hFB⟩

/--
**Why `checkBackendReprFullRange` checks both ends of a `.scalarPair`.** Without
field layouts, Stage-1 decodes a two-field layout through its `.scalarPair`
backend and enforces both valid ranges. A pair whose second scalar is a
`NonMax`-style `u8` (`0..=254`) passes a start-only range check, yet Stage-1
rejects the provenance-free image `[0, 255]`, so the type is not Stage-1
`FromBytes`; `checkBackendReprFullRange` rejects this backend.
-/
theorem checkBackendReprFullRange_scalarPair_nonMax
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy) (idx : LayoutIdx)
    (l : TypeLayout) (variantIdx : Nat) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩, ⟨1⟩] memoryOrder)
    (hNoFieldLayouts : l.fieldLayouts = [])
    (hSz : l.size.bytes = 2)
    (hRepr : l.backendRepr =
      .scalarPair (.initialized (.int 8 false) ⟨0, 255⟩)
        (.initialized (.int 8 false) ⟨0, 254⟩)) :
    checkBackendReprFullRange l = false ∧
    decodeTypedValueFromBytes defaultCodecFuel layouts
        { kind := .adt defPath args, layoutIdx := idx }
        [.init (UInt8.ofNat 0) none, .init (UInt8.ofNat 255) none] = none ∧
    ¬ IsFromBytesTyped layouts { kind := .adt defPath args, layoutIdx := idx } := by
  have hCheck : checkBackendReprFullRange l = false := by
    unfold checkBackendReprFullRange
    rw [hRepr]
    rfl
  have hDec :
      decodeTypedValueFromBytes defaultCodecFuel layouts
          { kind := .adt defPath args, layoutIdx := idx }
          [.init (UInt8.ofNat 0) none, .init (UInt8.ofNat 255) none] = none := by
    have hB02 : (Trusted.Sequence.length ([] : List Nat)).beq
        (Trusted.Sequence.length [({ bytes := 0 } : Size), ({ bytes := 1 } : Size)]) = false := rfl
    rw [show defaultCodecFuel = 15 + 1 from rfl]
    simp only [decodeTypedValueFromBytes, hLookup, hInhab, hVar, hFields, hNoFieldLayouts, hB02,
      hRepr, hSz]
    rfl
  refine ⟨hCheck, hDec, ?_⟩
  rintro ⟨sz, hSize, hAll⟩
  have hSize' : sz = 2 := by
    simp [rigidTyByteSize, hLookup, hSz] at hSize
    omega
  subst hSize'
  obtain ⟨v, hV⟩ := hAll [.init (UInt8.ofNat 0) none, .init (UInt8.ofNat 255) none] rfl rfl rfl
  rw [hDec] at hV
  nomatch hV

/--
**Divergence (`checkFromBytesNicheAware` ignores field layouts).** Stage-1
decodes a wrapper through its `l.fieldLayouts`, which `checkFromBytesNicheAware`
never inspects. A `u32`-carrying single-field struct whose own backend is full
range passes `checkFromBytesNicheAware`, but when its field layout records the
`NonZero` niche, Stage-1 rejects the all-zero image, so the type is neither
Stage-1 `FromZeros` nor Stage-1 `FromBytes`. `checkStage1Decodable` rejects such
a field layout.
-/
theorem checkFromBytesNicheAware_ignores_fieldLayouts
    (layouts : LayoutTable) (defPath : DefPath) (idx fIdx : LayoutIdx)
    (l fl : TypeLayout) (variantIdx innerVarIdx : Nat) (memoryOrder : List Nat)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single variantIdx)
    (hFields : l.fields = .arbitrary [⟨0⟩] memoryOrder)
    (hFieldLayouts : l.fieldLayouts = [fIdx])
    (hSz : l.size.bytes = 4)
    (hRepr : l.backendRepr = .scalar (.initialized (.int 32 false) ⟨0, scalarModulus 4 - 1⟩))
    (hFLookup : LayoutTable.lookup layouts fIdx = some fl)
    (hFInhab : fl.isUninhabited = false)
    (hFVar : fl.variants = .single innerVarIdx)
    (hFFields : fl.fields = .primitive)
    (hFSz : fl.size.bytes = 4)
    (hFRepr :
      fl.backendRepr = .scalar (.initialized (.int 32 false) ⟨1, scalarModulus 4 - 1⟩)) :
    checkFromBytesNicheAware layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } =
      true ∧
    checkStage1Decodable layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } = false ∧
    ¬ IsFromZerosTyped layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } ∧
    ¬ IsFromBytesTyped layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } := by
  have hCFB : checkFromBytes layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } =
      true := by
    rcases l with ⟨⟨sb⟩, lAlign, lRepr, lFields, lVariants, lUninhabited, lFieldLayouts⟩
    dsimp only at hInhab hVar hFields hSz
    subst hInhab hVar hFields hSz
    unfold checkFromBytes checkAdtContiguousLayout
    dsimp only
    rw [hLookup]
    rfl
  have hFullR : checkBackendReprFullRange l (layoutPointerBytes layouts) = true := by
    unfold checkBackendReprFullRange
    rw [hRepr, hSz]
    simp
  have hCheck :
      checkFromBytesNicheAware layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } =
        true := by
    unfold checkFromBytesNicheAware
    rw [hCFB]
    dsimp only
    rw [hLookup]
    exact hFullR
  have hStage1 :
      checkStage1Decodable layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } =
        false := by
    unfold checkStage1Decodable checkAdtStage1Decodable
    dsimp only
    rw [hLookup]
    dsimp only
    rw [hFields, hFieldLayouts]
    dsimp only
    have hB11 : (Trusted.Sequence.length [fIdx]).beq
        (Trusted.Sequence.length [({ bytes := 0 } : Size)]) = true := rfl
    rw [hB11]
    dsimp only
    unfold checkStage1FieldLayoutsWith checkStage1LayoutAux checkStage1PrimitiveFieldLayout
    rw [hFLookup]
    dsimp only
    rw [hFInhab, hFVar, hFFields, hFSz, hFRepr, hSz]
    rfl
  have hNz : Nat.beq l.size.bytes 0 = false := by rw [hSz]; rfl
  have hWidth : primitiveKindByteWidth (.int 32 false) = some l.size.bytes := by rw [hSz]
  have hCore := adt_fieldLayout_inner_primitive_stage1 layouts defPath [.uint .u32] idx fIdx l fl
    variantIdx innerVarIdx 32 memoryOrder false ⟨1, scalarModulus 4 - 1⟩ hLookup hInhab hVar
    hFields hFieldLayouts hFLookup hFInhab hFVar hFFields (by rw [hFSz, hSz]) hFRepr hNz hWidth
  have hNotZ :
      ¬ IsFromZerosTyped layouts { kind := .adt defPath [.uint .u32], layoutIdx := idx } :=
    fun hZ => by
      have h := hCore.2.mp hZ
      have hZeroInvalid : wrappingRangeContains ⟨1, scalarModulus 4 - 1⟩ 0 = false := rfl
      rw [h] at hZeroInvalid
      nomatch hZeroInvalid
  exact ⟨hCheck, hStage1, hNotZ,
    fun hFB => hNotZ (isFromBytesTyped_implies_isFromZerosTyped layouts _ hFB)⟩

/--
**Composite `fieldLayouts` certification (`[u8; 4]` + `u32` struct).** When
`rustc-capture` populates `l.fieldLayouts` for a contiguous struct such as
`#[repr(C)] struct Packet { header: [u8; 4], tag: u32 }` (where `header`'s field
layout is `.array ⟨1⟩ 4` pointing to a `u8` `.primitive` layout), both
`checkFromBytesNicheAware` and the recursive `checkStage1Decodable` evaluate to
`true` and certify `IsFromBytesTyped` and `IsFromZerosTyped`. The wrapper's own
backend may be any representation that `checkBackendReprFullRange` accepts, such
as the `.memory` backend that `rustc` gives a struct with an array field.
-/
theorem checkFromBytesNicheAware_composite_fieldLayouts_stage1_sound
    (layouts : LayoutTable) (defPath : DefPath)
    (idx arrFlIdx u8FlIdx u32FlIdx : LayoutIdx)
    (l arrFl u8Fl u32Fl : TypeLayout)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single 0)
    (hFields : l.fields = .arbitrary [⟨0⟩, ⟨4⟩] [0, 1])
    (hFieldLayouts : l.fieldLayouts = [arrFlIdx, u32FlIdx])
    (hSz : l.size.bytes = 8)
    (hFull : checkBackendReprFullRange l (layoutPointerBytes layouts) = true)
    (hArrLookup : LayoutTable.lookup layouts arrFlIdx = some arrFl)
    (hArrInhab : arrFl.isUninhabited = false)
    (hArrVar : arrFl.variants = .single 0)
    (hArrFields : arrFl.fields = .array ⟨1⟩ 4)
    (hArrFL : arrFl.fieldLayouts = [u8FlIdx])
    (hArrSz : arrFl.size.bytes = 4)
    (hU8Lookup : LayoutTable.lookup layouts u8FlIdx = some u8Fl)
    (hU8Inhab : u8Fl.isUninhabited = false)
    (hU8Var : u8Fl.variants = .single 0)
    (hU8Fields : u8Fl.fields = .primitive)
    (hU8Sz : u8Fl.size.bytes = 1)
    (hU8Repr : u8Fl.backendRepr = .scalar (.initialized (.int 8 false) ⟨0, 255⟩))
    (hU32Lookup : LayoutTable.lookup layouts u32FlIdx = some u32Fl)
    (hU32Inhab : u32Fl.isUninhabited = false)
    (hU32Var : u32Fl.variants = .single 0)
    (hU32Fields : u32Fl.fields = .primitive)
    (hU32Sz : u32Fl.size.bytes = 4)
    (hU32Repr :
      u32Fl.backendRepr = .scalar (.initialized (.int 32 false) ⟨0, scalarModulus 4 - 1⟩)) :
    let packetTy : Ty :=
      { kind := .adt defPath [.array (.uint .u8) 4, .uint .u32], layoutIdx := idx }
    checkFromBytesNicheAware layouts packetTy = true ∧
    checkStage1Decodable layouts packetTy = true ∧
    IsFromBytesTyped layouts packetTy ∧
    IsFromZerosTyped layouts packetTy := by
  intro packetTy
  have hCFB : checkFromBytes layouts packetTy = true := by
    rcases l with ⟨⟨sb⟩, lAlign, lRepr, lFields, lVariants, lUninhabited, lFieldLayouts⟩
    dsimp only at hInhab hVar hFields hSz
    subst hInhab hVar hFields hSz
    unfold checkFromBytes checkAdtContiguousLayout
    rw [hLookup]
    rfl
  have hCheck : checkFromBytesNicheAware layouts packetTy = true := by
    unfold checkFromBytesNicheAware
    rw [hCFB]
    simp only [packetTy, hLookup, Bool.true_and, hFull]
  have hStage1 : checkStage1Decodable layouts packetTy = true := by
    unfold checkStage1Decodable checkAdtStage1Decodable
    rw [hLookup]
    dsimp only
    rw [hFields, hFieldLayouts, hSz]
    dsimp only
    have hB22 : (Trusted.Sequence.length [arrFlIdx, u32FlIdx]).beq
        (Trusted.Sequence.length [({ bytes := 0 } : Size), ({ bytes := 4 } : Size)]) = true := rfl
    rw [hB22]
    dsimp only
    unfold checkStage1FieldLayoutsWith
    rw [hArrLookup]
    dsimp only
    rw [hArrSz]
    rw [show checkStage1LayoutAux 15 layouts arrFl = true by
      unfold checkStage1LayoutAux
      rw [hArrInhab, hArrVar, hArrFields, hArrFL, hArrSz]
      dsimp only
      rw [hU8Lookup]
      dsimp only
      rw [hU8Sz]
      rw [show checkStage1LayoutAux 14 layouts u8Fl = true by
        unfold checkStage1LayoutAux
        rw [hU8Inhab, hU8Var, hU8Fields]
        unfold checkStage1PrimitiveFieldLayout
        rw [hU8Inhab, hU8Var, hU8Fields, hU8Sz, hU8Repr]
        rfl]
      rfl]
    unfold checkStage1FieldLayoutsWith
    rw [hU32Lookup]
    dsimp only
    rw [hU32Sz]
    rw [show checkStage1LayoutAux 15 layouts u32Fl = true by
      unfold checkStage1LayoutAux
      rw [hU32Inhab, hU32Var, hU32Fields]
      unfold checkStage1PrimitiveFieldLayout
      rw [hU32Inhab, hU32Var, hU32Fields, hU32Sz, hU32Repr]
      rfl]
    rfl
  have hSound := checkFromBytesNicheAware_stage1_sound layouts packetTy hCheck hStage1
  exact ⟨hCheck, hStage1, hSound.1, hSound.2⟩

/--
**Nested struct `fieldLayouts` certification.** `adt_isFromBytesTyped_of_checkAdtStage1Decodable`
also certifies nested structs whose outer `l.fieldLayouts` points to an inner
`.arbitrary` struct layout `innerFl` with its own `innerFl.fieldLayouts`.
-/
theorem adt_nested_struct_fieldLayouts_isFromBytesTyped
    (layouts : LayoutTable) (defPath : DefPath) (args : List RigidTy)
    (idx innerFlIdx u16FlIdx : LayoutIdx)
    (l innerFl u16Fl : TypeLayout)
    (hLookup : LayoutTable.lookup layouts idx = some l)
    (hInhab : l.isUninhabited = false)
    (hVar : l.variants = .single 0)
    (hFields : l.fields = .arbitrary [⟨0⟩] [0])
    (hFieldLayouts : l.fieldLayouts = [innerFlIdx])
    (hSz : l.size.bytes = 4)
    (hFull : checkBackendReprFullRange l (layoutPointerBytes layouts) = true)
    (hInLookup : LayoutTable.lookup layouts innerFlIdx = some innerFl)
    (hInInhab : innerFl.isUninhabited = false)
    (hInVar : innerFl.variants = .single 0)
    (hInFields : innerFl.fields = .arbitrary [⟨0⟩, ⟨2⟩] [0, 1])
    (hInFL : innerFl.fieldLayouts = [u16FlIdx, u16FlIdx])
    (hInSz : innerFl.size.bytes = 4)
    (hU16Lookup : LayoutTable.lookup layouts u16FlIdx = some u16Fl)
    (hU16Inhab : u16Fl.isUninhabited = false)
    (hU16Var : u16Fl.variants = .single 0)
    (hU16Fields : u16Fl.fields = .primitive)
    (hU16Sz : u16Fl.size.bytes = 2)
    (hU16Repr : u16Fl.backendRepr = .scalar (.initialized (.int 16 false) ⟨0, 65535⟩)) :
    checkAdtStage1Decodable layouts l = true ∧
    IsFromBytesTyped layouts { kind := .adt defPath args, layoutIdx := idx } := by
  have hU16Ok : checkStage1LayoutAux 14 layouts u16Fl = true := by
    unfold checkStage1LayoutAux
    rw [hU16Inhab, hU16Var, hU16Fields]
    unfold checkStage1PrimitiveFieldLayout
    rw [hU16Inhab, hU16Var, hU16Fields, hU16Sz, hU16Repr]
    rfl
  have hStage1 : checkAdtStage1Decodable layouts l = true := by
    unfold checkAdtStage1Decodable
    rw [hFields, hFieldLayouts, hSz]
    dsimp only
    have hB11 : (Trusted.Sequence.length [innerFlIdx]).beq
        (Trusted.Sequence.length [({ bytes := 0 } : Size)]) = true := rfl
    rw [hB11]
    dsimp only
    unfold checkStage1FieldLayoutsWith
    rw [hInLookup]
    dsimp only
    rw [hInSz]
    rw [show checkStage1LayoutAux 15 layouts innerFl = true by
      unfold checkStage1LayoutAux
      rw [hInInhab, hInVar, hInFields, hInFL, hInSz]
      dsimp only
      have hB22 : (Trusted.Sequence.length [u16FlIdx, u16FlIdx]).beq
          (Trusted.Sequence.length [({ bytes := 0 } : Size), ({ bytes := 2 } : Size)]) = true := rfl
      rw [hB22]
      dsimp only
      unfold checkStage1FieldLayoutsWith
      rw [hU16Lookup]
      dsimp only
      rw [hU16Sz, hU16Ok]
      unfold checkStage1FieldLayoutsWith
      rw [hU16Lookup]
      dsimp only
      rw [hU16Sz, hU16Ok]
      rfl]
    rfl
  exact ⟨hStage1,
    adt_isFromBytesTyped_of_checkAdtStage1Decodable layouts defPath args idx l 0 hLookup hInhab
      hVar hFull hStage1⟩

end Anneal.BitValidity
