module

public import LinePackings.Census.PackedDiskBridge.RowsBase
public import LinePackings.Census.PackedDisk.Kernel

/-! # Reading the packed common-neighbor test row by row

A row has twelve data bits and four padding bits. Adding `4095` sets bit
twelve exactly when the row was nonzero. Two applications of `clear` remove
the two least significant set bits. Thus the three flags in `e11z2` cannot
all be set when the two signs each supply a single neighbor.
-/

@[expose] public section

namespace LinePackings.Census.PackedDisk
namespace Lanes

private theorem ones_eq : ONES = pack 12 (fun _ => 1) := by decide
private theorem low_eq : FFF = pack 12 (fun _ => 4095) := by decide
private theorem high_eq : HI = pack 12 (fun _ => 32768) := by decide

theorem row_testBit (w i j : ℕ) :
    (row w i).testBit j = ((w.testBit (16*i+j)) && decide (j < 12)) := by
  change ((w >>> (16*i)) &&& (2^12-1)).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]

theorem row_lt (w i : ℕ) : row w i < 2^12 :=
  Nat.and_lt_two_pow _ (by decide : 4095 < 2^12)

/-- A matrix with no set padding bits and no rows beyond the twelfth is the
word encoding its rows. -/
theorem pack_rows (w : ℕ) (h : ∀ i j, j < 16 → w.testBit (16*i+j) = true → i < 12 ∧ j < 12) :
    pack 12 (fun i => row w i) = w := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← Nat.div_add_mod k 16, testBit_pack _ (fun i => Nat.lt_trans (row_lt w i) (by decide)) _ _
    (Nat.mod_lt _ (by decide))]
  cases hb : w.testBit (16*(k/16)+k%16) with
  | false => split <;> simp only [row_testBit, hb, Bool.false_and]
  | true =>
    obtain ⟨hi, hj⟩ := h _ _ (Nat.mod_lt _ (by decide)) hb
    simp only [hi, dite_eq_left, row_testBit, hb, hj, decide_true, Bool.and_self]

private def clear (r : ℕ) : ℕ := r &&& ((r ||| 32768)-1)
private def clearRows (w : ℕ) : ℕ := w &&& ((w ||| HI)-ONES)

private theorem clear_lt {r : ℕ} (hr : r < 2^12) : clear r < 2^12 :=
  Nat.lt_of_le_of_lt Nat.and_le_left hr

private theorem clearRows_pack (f : Fin 12 → ℕ) (hf : ∀ i, f i < 2^12) :
    clearRows (pack 12 f) = pack 12 (fun i => clear (f i)) := by
  have small i : f i < 2^16 := Nat.lt_trans (hf i) (by decide)
  have high i : f i ||| 32768 < 2^16 := Nat.or_lt_two_pow (small i) (by decide)
  have pos i : 1 ≤ f i ||| 32768 :=
    Nat.le_trans (by decide : 1 ≤ 32768) Nat.right_le_or
  rw [clearRows, high_eq, ones_eq, pack_or _ _ small (fun _ => by decide),
    pack_sub _ _ pos, pack_and _ _ small (fun i => Nat.lt_of_le_of_lt (Nat.sub_le ..) (high i))]
  rfl

private theorem ones_bit {k : ℕ} (h : ONES.testBit k = true) :
    ∃ i : Fin 12, k = 16*i.val := by
  rw [ones_eq, ← Nat.div_add_mod k 16, testBit_pack _ (fun _ => by decide) _ _
    (Nat.mod_lt _ (by decide))] at h
  split at h
  next hi =>
    have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨⟨k/16,hi⟩, by dsimp; omega⟩
  next => contradiction

private theorem flag_zero (f : Fin 12 → ℕ) (hf : ∀ i, f i < 2^12)
    {i : Fin 12} (h : f i = 0) :
    (((pack 12 f + FFF) >>> 12).testBit (16*i.val)) = false := by
  rw [Nat.testBit_shiftRight, Nat.add_comm 12, low_eq, pack_add,
    testBit_pack _ (fun i => by have := hf i; omega) _ _ (by decide), dite_eq_left i.isLt, h]
  rfl

/-- A nonempty mask with at most one possible set bit is the corresponding
power of two. -/
theorem eq_singleton_of_unique_bit {r : ℕ} (hr : r < 2^12) (hne : r ≠ 0)
    (hu : ∀ j k, r.testBit j = true → r.testBit k = true → j = k) :
    ∃ k : Fin 12, r = 2^k.val := by
  have htop := Nat.testBit_log2 hne
  refine ⟨⟨r.log2, (Nat.log2_lt hne).mpr hr⟩, Nat.eq_of_testBit_eq (fun j => ?_)⟩
  rw [Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => decide_eq_true (hu _ _ htop h), fun h => of_decide_eq_true h ▸ htop⟩

/-- Each row with common neighbors of both signs is the union of two
singletons. The actual parallel test must return zero. -/
theorem e11z2_zero_of_singletons (P M x y : ℕ) (p m : Fin 12 → ℕ)
    (hp : ∀ i, p i < 2^12) (hm : ∀ i, m i < 2^12)
    (hs : ∀ i, p i ≠ 0 → m i ≠ 0 →
      (∃ a : Fin 12, p i = 2^a.val) ∧ (∃ b : Fin 12, m i = 2^b.val)) :
    e11z2 P M x y (pack 12 p) (pack 12 m) = 0 := by
  let union := fun i => p i ||| m i
  have hu i : union i < 2^12 := Nat.or_lt_two_pow (hp i) (hm i)
  have hor : pack 12 p ||| pack 12 m = pack 12 union :=
    pack_or _ _ (fun i => Nat.lt_trans (hp i) (by decide)) (fun i => Nat.lt_trans (hm i) (by decide))
  change (((((pack 12 p + FFF) >>> 12) &&& ((pack 12 m + FFF) >>> 12)) &&&
    ((clearRows (clearRows (pack 12 p ||| pack 12 m)) + FFF) >>> 12)) &&& ONES) &&& _ = 0
  rw [hor, clearRows_pack _ hu, clearRows_pack _ (fun i => clear_lt (hu i))]
  by_contra hne
  have h := Nat.testBit_log2 hne
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hpp,hmm⟩,hcc⟩,hbit⟩,_⟩ := h
  obtain ⟨i, hi⟩ := ones_bit hbit
  rw [hi] at hpp hmm hcc
  have hp' : p i ≠ 0 := fun hz => Bool.noConfusion ((flag_zero p hp hz).symm.trans hpp)
  have hm' : m i ≠ 0 := fun hz => Bool.noConfusion ((flag_zero m hm hz).symm.trans hmm)
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hs i hp' hm'
  have two : ∀ a b : Fin 12, clear (clear (2^a.val ||| 2^b.val)) = 0 := by decide +kernel
  have hz : clear (clear (union i)) = 0 := by simpa only [union, ha, hb] using two a b
  have hf := flag_zero (fun j => clear (clear (union j))) (fun j => clear_lt (clear_lt (hu j))) hz
  exact Bool.noConfusion (hf.symm.trans hcc)

/-- Repeating twelve-bit mask `a` in every row and taking the bitwise
intersection reads the same mask at every vertex. -/
theorem mask_rows (a : ℕ) (ha : a < 2^12) (f : Fin 12 → ℕ) (hf : ∀ i, f i < 2^12) :
    (a*ONES) &&& pack 12 f = pack 12 (fun i => a &&& f i) := by
  rw [ones_eq, mul_pack]
  simp only [Nat.mul_one]
  exact pack_and _ _ (fun _ => Nat.lt_trans ha (by decide)) (fun i => Nat.lt_trans (hf i) (by decide))

end Lanes
end LinePackings.Census.PackedDisk
