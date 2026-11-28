module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDiskBridge.RowsBase
import Mathlib.Data.Nat.Bitwise

/-! # The packed census's twelve 16-bit rows

The two multipliers repeat a short bit mask at strides 16 and 15. Sampling the
diagonal picks bit `v` from copy `v`. Adding 4095 to a 12-bit field produces
a carry into bit 12 precisely when some bit was set. All carries stay in
their own 16-bit field.
-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-- The low `width` bits of row `v`, whose first bit is at position `16*v`. -/
def field (width a v : Nat) := (a >>> (16*v)) % 2^width

theorem field_testBit {width a v j : Nat} (hj : j < width) :
    (field width a v).testBit j = a.testBit (16*v+j) := by
  simp only [field, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and, Nat.testBit_shiftRight]

theorem row_eq_field (a v : Nat) : row a v = field 12 a v := by
  exact Nat.and_two_pow_sub_one_eq_mod _ 12

theorem row_testBit {a v j : Nat} (hj : j < 12) :
    (row a v).testBit j = a.testBit (16*v+j) := by
  rw [row_eq_field, field_testBit hj]

private abbrev packed (width n : Nat) (f : Nat → Nat) :=
  Lanes.packWith width n (fun i => f i.val)

private theorem bit_packed {width n i b : Nat} {f : Nat → Nat}
    (hf : ∀ j < n, f j < 2^width) (hb : b < width) :
    (packed width n f).testBit (width*i+b) =
      if i < n then (f i).testBit b else false :=
  Lanes.testBit_packWith _ (fun j => hf _ j.isLt) i b hb

theorem broadcast_eq_pack (s : Nat) : s * ONES = Lanes.pack 12 (fun _ => s) := by
  rw [show ONES = packed 16 12 (fun _ => 1) by decide, Lanes.mul_packWith]
  simp only [Nat.mul_one]

theorem bit_ONES {i b : Nat} (hb : b < 16) :
    ONES.testBit (16*i+b) = (decide (i < 12) && decide (b = 0)) := by
  rw [show ONES = packed 16 12 (fun _ => 1) by decide, bit_packed (fun _ _ => by decide) hb]
  have one : (1:Nat).testBit b = decide (b = 0) := Bool.eq_iff_iff.mpr (by
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq])
  by_cases h : i < 12 <;> simp only [h, ite_true, decide_true, Bool.true_and,
    ite_false, decide_false, Bool.false_and, one]

private theorem eq_by_rows {a b : Nat}
    (h : ∀ i j, j < 16 → a.testBit (16*i+j) = b.testBit (16*i+j)) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hk := h (k/16) (k%16) (Nat.mod_lt _ (by decide))
  simpa only [Nat.div_add_mod] using hk

private def collect (x : Nat) : Nat := ((x*C15) >>> 165) &&& 4095

/-- Each of the 4096 possible masks scatters one bit into each row and is
recovered by the gather multiplier. Check the two six-bit halves to keep
the depth of the kernel computation bounded. -/
private def scatterGatherSpec (s : Nat) : Prop :=
  spread s = Lanes.pack 12 (fun i => (s.testBit i.val).toNat) ∧ collect (spread s) = s

private theorem scatter_gather {s : Nat} (hs : s < 4096) : scatterGatherSpec s := by
  have check : ∀ a b : Fin 64, scatterGatherSpec (a.val+64*b.val) := by
    unfold scatterGatherSpec
    decide +kernel
  exact Nat.mod_add_div s 64 ▸ check ⟨s%64,Nat.mod_lt _ (by decide)⟩ ⟨s/64,by omega⟩

theorem spread_eq_pack {s : Nat} (hs : s < 4096) :
    spread s = Lanes.pack 12 (fun i => (s.testBit i.val).toNat) := (scatter_gather hs).1

/-- Bit `i` is placed at the start of row `i`; the other fifteen bits are clear. -/
theorem spread_testBit {s i b : Nat} (hs : s < 4096) (hb : b < 16) :
    (spread s).testBit (16*i+b) = (decide (i < 12) && decide (b = 0) && s.testBit i) := by
  have small (j : Fin 12) : (s.testBit j.val).toNat < 2^16 := by cases s.testBit j.val <;> decide
  rw [spread_eq_pack hs, Lanes.testBit_pack _ small _ _ hb]
  by_cases hi : i < 12 <;> simp only [hi,dite_true,dite_false,decide_true,decide_false,
    Bool.false_and,Bool.true_and,Nat.testBit_bool_toNat]

private def flags (f : Nat → Bool) := packed 1 12 (fun i => (f i).toNat)

private theorem flag_bits (f : Nat → Bool) (i : Nat) :
    (flags f).testBit i = (decide (i < 12) && f i) := by
  have h : ∀ j < 12, (f j).toNat < 2^1 := fun j _ => by cases f j <;> decide
  have hb := bit_packed (i := i) h (by decide : 0 < 1)
  by_cases hi : i < 12 <;>
    simpa only [flags, Nat.one_mul, Nat.add_zero, Nat.testBit_bool_toNat, decide_true, Bool.true_and,
      hi, ite_true, ite_false, decide_false, Bool.false_and] using hb

private theorem flags_lt (f : Nat → Bool) : flags f < 4096 :=
  Nat.lt_pow_two_of_testBit (n := 12) _ (fun i h => by simp only [flag_bits, Nat.not_lt.mpr h,
    decide_false, Bool.false_and])

private theorem collect_spread {s : Nat} (hs : s < 4096) : collect (spread s) = s :=
  (scatter_gather hs).2

private theorem collect_sample (x : Nat) (v : Nat) (hv : v < 12) :
    (collect (x &&& ONES)).testBit v = x.testBit (16*v) := by
  let f i := x.testBit (16*i)
  have hex : x &&& ONES = spread (flags f) := by
    apply eq_by_rows
    intro i b hb
    rw [Nat.testBit_and, bit_ONES hb, spread_testBit (flags_lt f) hb, flag_bits]
    by_cases hi : i < 12 <;> by_cases hb0 : b = 0 <;> simp [hi, hb0, f]
  rw [hex, collect_spread (flags_lt f), flag_bits]
  simp only [hv, decide_true, Bool.true_and, f]

private theorem pack_mask (a s : Nat) (hs : s < 2^16) :
    a &&& (s*ONES) = packed 16 12 (fun i => field 16 a i &&& s) := by
  apply eq_by_rows
  intro i j hj
  rw [Nat.testBit_and, broadcast_eq_pack, bit_packed (fun _ _ => hs) hj,
    bit_packed (fun _ _ => Nat.lt_of_le_of_lt Nat.and_le_right hs) hj]
  by_cases hi : i < 12 <;> simp only [hi, ite_true, ite_false, Bool.and_false,
    Nat.testBit_and, field_testBit hj]

/-- Masking with the same low bits in all twelve rows extracts twelve independent fields. -/
theorem mask_fields (a width : Nat) (hw : width ≤ 16) :
    a &&& ((2^width-1)*ONES) = Lanes.pack 12 (fun i => field width a i) := by
  have hpow : 2^width ≤ 2^16 := Nat.pow_le_pow_of_le (by decide) hw
  rw [pack_mask a _ (by have := Nat.two_pow_pos width; omega)]
  congr 1
  funext i
  change ((a >>> (16*i)) % 2^16) &&& (2^width-1) = (a >>> (16*i)) % 2^width
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]

private theorem collect_carries (f : Nat → Nat) (d b v : Nat) (hv : v < 12)
    (hb : b < 16) (h : ∀ i < 12, f i + d < 2^16) :
    (collect (((packed 16 12 f + d*ONES) >>> b) &&& ONES)).testBit v = (f v + d).testBit b := by
  rw [collect_sample _ _ hv, Nat.testBit_shiftRight, broadcast_eq_pack, Lanes.pack_add, Nat.add_comm b,
    bit_packed h hb]
  simp only [hv, ite_true]

theorem low_carry {x n : Nat} (hx : x < 2^(n+1)) :
    x.testBit n = true ↔ 2^n ≤ x :=
  ⟨fun h => Nat.ge_two_pow_of_testBit h, fun h => Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hx⟩

private def mixed (a s b t v : Nat) : Nat :=
  (field 16 a v &&& s) ||| (field 16 b v &&& t)

private theorem mixed_lt {a s b t v : Nat} (hs : s < 4096) (ht : t < 4096) :
    mixed a s b t v < 2^12 :=
  Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right hs) (Nat.lt_of_le_of_lt Nat.and_le_right ht)

private theorem mixed_ne_zero {a s b t v : Nat} (hs : s < 4096) (ht : t < 4096) :
    mixed a s b t v ≠ 0 ↔ ∃ j < 12, (a.testBit (16*v+j) ∧ s.testBit j) ∨
      (b.testBit (16*v+j) ∧ t.testBit j) := by
  have bits {j : Nat} (hj : j < 12) :
      (mixed a s b t v).testBit j = true ↔ (a.testBit (16*v+j) ∧ s.testBit j) ∨
        (b.testBit (16*v+j) ∧ t.testBit j) := by
    simp only [mixed, Nat.testBit_or, Nat.testBit_and, field_testBit (by omega : j < 16),
      Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
    have hlow : j < 12 := by
      by_contra! high
      have hpow := Nat.pow_le_pow_of_le (by decide : 1 < 2) high
      have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mixed_lt (a := a) (b := b) (v := v) hs ht) hpow)
      exact Bool.false_ne_true (hf.symm.trans hj)
    exact ⟨j, hlow, (bits hlow).mp hj⟩
  · rintro ⟨j, hj, h⟩ he
    have hit := (bits hj).mpr h
    simp [he] at hit

/-- A bit survives the packed neighborhood calculation precisely when its signed row meets
one of the indicated source masks. -/
theorem neighbors_testBit {a s b t v : Nat} (hs : s < 4096) (ht : t < 4096) (hv : v < 12) :
    (neighbors a s b t).testBit v = true ↔
      ∃ j < 12, (a.testBit (16*v+j) ∧ s.testBit j) ∨
        (b.testBit (16*v+j) ∧ t.testBit j) := by
  have h : a &&& (s*ONES) ||| (b &&& (t*ONES)) = packed 16 12 (mixed a s b t) := by
    rw [pack_mask a s (by omega), pack_mask b t (by omega), Lanes.pack_or]
    · rfl
    · exact fun _ => Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    · exact fun _ => Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  change (collect ((((a &&& (s*ONES) ||| (b &&& (t*ONES))) + FFF) >>> 12) &&& ONES)).testBit v = true ↔ _
  rw [h, show FFF = 4095 * ONES by decide,
    collect_carries _ _ _ _ hv (by decide) (fun i _ => by have := mixed_lt (v := i) (a := a) (b := b) hs ht; omega),
    low_carry (by have := mixed_lt (v := v) (a := a) (b := b) hs ht; omega), ← mixed_ne_zero hs ht]
  omega

/-- The fullness test returns exactly the vertices whose low degree nibble reaches the cap. -/
theorem full_testBit {word cap v : Nat} (hd : cap ≤ 16) (hv : v < 12) :
    (full word cap).testBit v = true ↔ cap ≤ field 4 word v := by
  change (collect ((((word &&& F4) + (16-cap)*ONES) >>> 4) &&& ONES)).testBit v = true ↔ _
  have h : word &&& F4 = Lanes.pack 12 (fun i => field 4 word i) := by
    rw [show F4 = (2^4-1)*ONES by decide, mask_fields _ _ (by decide)]
  rw [h, collect_carries _ _ _ _ hv (by decide)
      (fun i _ => by have := Nat.mod_lt (word >>> (16*i)) (by decide : 0 < 2^4); unfold field; omega),
    low_carry (by have := Nat.mod_lt (word >>> (16*v)) (by decide : 0 < 2^4); unfold field; omega)]
  omega

end LinePackings.Census.PackedDisk
