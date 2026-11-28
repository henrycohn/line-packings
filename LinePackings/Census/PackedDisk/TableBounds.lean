module

public import LinePackings.Census.PackedDisk.Table

/-! # Bounds on packed catalogue indices

The last block may be partial. Its unused high fields and all subsequent
blocks read as zero. The vertex-count field of a nonempty map therefore puts
its index in the actual catalogue.
-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

structure TableEnds (tab : List Nat) (size : Nat) : Prop where
  blocks : tab.length ≤ size / 256 + 1
  last : (nthN tab (size / 256)) >>> (1760 * (size % 256)) = 0

private theorem nthN_of_length_le (xs : List Nat) (i : Nat) (h : xs.length ≤ i) : nthN xs i = 0 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i (Nat.le_of_succ_le_succ h)

theorem TableEnds.entry_eq_zero {tab : List Nat} {size : Nat} (h : TableEnds tab size)
    {i : Nat} (hi : size ≤ i) : entry tab i = 0 := by
  have hb : Nat.shiftRight i 8 = i / 256 := Nat.shiftRight_eq_div_pow i 8
  have hj : Nat.land i 255 = i % 256 := Nat.and_two_pow_sub_one_eq_mod i 8
  rw [entry, hb, hj]
  change (nthN tab (i / 256) >>> (1760 * (i % 256))) &&& ((1 <<< 1760) - 1) = 0
  by_cases he : i / 256 = size / 256
  · rw [he]
    have hm : size % 256 ≤ i % 256 := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_left 1760 hm)
    rw [hd, Nat.shiftRight_add, h.last]
    simp
  · have hi' : tab.length ≤ i / 256 := by have := h.blocks; omega
    rw [nthN_of_length_le tab _ hi']
    simp

end LinePackings.Census.PackedDisk
