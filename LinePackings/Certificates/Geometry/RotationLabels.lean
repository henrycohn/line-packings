module

public import LinePackings.Census.PackedDisk.Statement
public import LinePackings.Census.Peeling
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! # The signed vertex labels in a packed census isomorphism

An accepted image sum has one summand per active vertex and one set bit per
target vertex. A binary carry would lower the number of set bits, so the
image contains each target vertex exactly once.
-/

@[expose] public section
namespace LinePackings.Census.PackedDisk

/-- The five-bit signed image of a disk vertex. -/
def labelAt (LT v : ℕ) : ℕ := (LT >>> (5*v)) &&& 31

/-- The copy used to read a projective vertex's image. -/
def baseVertex (K i : ℕ) : ℕ := if i < K then i else i + K

private theorem bitLength_add_pow (x e : ℕ) :
    (x + 2^e).bitIndices.length ≤ x.bitIndices.length + (if x.testBit e then 0 else 1) := by
  induction x using Nat.binaryRec generalizing e with
  | zero => simp
  | bit b x ih =>
    cases e with
    | zero =>
      rw [pow_zero, Nat.testBit_bit_zero]
      cases b with
      | false =>
        rw [show Nat.bit false x + 1 = Nat.bit true x by rfl,
          Nat.bitIndices_bit_false, Nat.bitIndices_bit_true]
        simp
      | true =>
        have h := ih 0
        rw [pow_zero] at h
        rw [show Nat.bit true x + 1 = Nat.bit false (x+1) by
          change 2*x+1+1 = 2*(x+1); omega,
          Nat.bitIndices_bit_false, Nat.bitIndices_bit_true]
        simp only [List.length_map, List.length_cons, ↓reduceIte, Nat.add_zero]
        split at h <;> omega
    | succ e =>
      rw [Nat.testBit_bit_succ, show Nat.bit b x + 2^(e+1) = Nat.bit b (x+2^e) by
        cases b <;> simp only [Nat.bit_false, Nat.bit_true, Nat.pow_succ] <;> omega]
      cases b <;> simp only [Nat.bitIndices_bit_false, Nat.bitIndices_bit_true, List.length_map,
        List.length_cons] <;> have := ih e <;> omega

private def bitSum (l : List ℕ) : ℕ := (l.map (fun i => 2^i)).sum

private theorem bitSum_cons (i : ℕ) (l : List ℕ) : bitSum (i::l) = bitSum l + 2^i := by
  simp [bitSum, Nat.add_comm]

private theorem bitLength_sum_le (l : List ℕ) : (bitSum l).bitIndices.length ≤ l.length := by
  induction l with
  | nil => simp [bitSum]
  | cons i l ih =>
    rw [bitSum_cons, List.length_cons]
    have h := bitLength_add_pow (bitSum l) i
    split at h <;> omega

/-- With equality in the bit-count bound, no summand induced a carry. -/
private theorem perm_bitIndices_of_length {l : List ℕ} (h : (bitSum l).bitIndices.length = l.length) :
    l.Perm (bitSum l).bitIndices := by
  induction l with
  | nil => simp [bitSum]
  | cons i l ih =>
    rw [bitSum_cons, List.length_cons] at h
    have hle := bitLength_sum_le l
    have hcarry := bitLength_add_pow (bitSum l) i
    have hb : (bitSum l).testBit i = false := by
      cases he : (bitSum l).testBit i with
      | false => rfl
      | true => simp only [he, ↓reduceIte, Nat.add_zero] at hcarry; omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcarry
    have hp := ih (by omega)
    rw [bitSum_cons]
    apply (hp.cons i).trans
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨?_,Nat.bitIndices_nodup⟩)
      Nat.bitIndices_nodup).mpr
    · intro j
      have hmask : (bitSum l) &&& 2^i = 0 := by simp only [Nat.and_two_pow, hb, Bool.toNat_false, zero_mul]
      simp only [List.mem_cons, Nat.mem_bitIndices, add_two_pow_testBit _ _ hmask,
        Bool.or_eq_true, decide_eq_true_eq]
      tauto
    · simpa only [Nat.mem_bitIndices, hb] using Bool.false_ne_true

private theorem imgSum_eq_bitSum (K LT used : ℕ) :
    imgSum K LT used = bitSum ((List.range used).map (fun i => labelAt LT (baseVertex K i) / 2)) := by
  induction used with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    change imgSum K LT n + _ = _
    rw [ih]
    simp only [bitSum, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    congr 1
    change 1 <<< (labelAt LT (Bool.rec n (n+K) (Nat.ble K n)) >>> 1) = _
    rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow _ 1]
    simp only [pow_one]
    by_cases hn : n < K
    · have hb : K.ble n = false := Bool.eq_false_iff.mpr (fun h => hn.not_ge (Nat.le_of_ble_eq_true h))
      rw [hb, baseVertex, ite_eq_left hn]
    · rw [Nat.ble_eq_true_of_le (Nat.le_of_not_gt hn), baseVertex, ite_eq_right hn]

/-- All the unsigned images occur exactly once. -/
theorem labelImages_perm {K LT used : ℕ} (h : imgSum K LT used = (1 <<< used) - 1) :
    ((List.range used).map (fun i => labelAt LT (baseVertex K i) / 2)).Perm (List.range used) := by
  let images := (List.range used).map (fun i => labelAt LT (baseVertex K i) / 2)
  have hs : bitSum images = 2^used - 1 := (imgSum_eq_bitSum K LT used).symm.trans
    (h.trans (by rw [Nat.one_shiftLeft]))
  have hp : (bitSum images).bitIndices.Perm (List.range used) := by
    apply (List.perm_ext_iff_of_nodup Nat.bitIndices_nodup List.nodup_range).mpr
    intro j
    simp only [hs, Nat.mem_bitIndices, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, List.mem_range]
  exact (perm_bitIndices_of_length (l := images) (hp.length_eq.trans (by simp [images]))).trans hp

private theorem labelAt_shift (w k i : ℕ) :
    labelAt (w >>> (5*k)) i = labelAt w (k+i) := by
  simp only [labelAt, Nat.mul_add, Nat.shiftRight_add]

private theorem labelAt_mask (w k i : ℕ) (hi : i < k) :
    labelAt (w &&& ((1 <<< (5*k))-1)) i = labelAt w i := by
  apply Nat.eq_of_testBit_eq
  intro j
  have bits31 : (31 : ℕ).testBit j = decide (j<5) := Nat.testBit_two_pow_sub_one 5 j
  simp only [labelAt, Nat.one_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, bits31,
    Nat.testBit_two_pow_sub_one]
  by_cases hj : j < 5
  · simp only [hj, show 5*i+j < 5*k by omega, decide_true, Bool.and_true]
  · simp only [hj, decide_false, Bool.and_false]

/-- One at the low bit of each of the first `k` five-bit fields. -/
private def flipBits : ℕ → ℕ
  | 0 => 0
  | k+1 => 32*flipBits k+1

private theorem flipBits_eq (k : ℕ) : ((1 <<< (5*k))-1)/31 = flipBits k := by
  have h : 2^(5*k) = 31*flipBits k+1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, ih, flipBits]
      omega
  rw [Nat.one_shiftLeft,h]
  omega

private theorem labelAt_flipBits (k i : ℕ) (hi : i < k) : labelAt (flipBits k) i = 1 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      change (32*flipBits k+1) &&& (2^5-1) = 1
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    | succ i =>
      rw [show i+1 = 1+i by omega, ← labelAt_shift, flipBits, Nat.shiftRight_eq_div_pow]
      exact (congrArg (fun n => labelAt n i) (show (32*flipBits k+1) / 2^(5*1) = flipBits k by omega)).trans
        (ih i (by omega))

/-- The two boundary copies receive opposite signs and the same underlying label. -/
theorem labelAt_boundary_copy {K LT : ℕ}
    (h : (LT >>> (5*K)) &&& ((1 <<< (5*K))-1) =
      (LT &&& ((1 <<< (5*K))-1)) ^^^ (((1 <<< (5*K))-1)/31)) {i : ℕ} (hi : i < K) :
    labelAt LT (K+i) = labelAt LT i ^^^ 1 := by
  have he := congrArg (fun w => labelAt w i) h
  have distribute (x y : ℕ) : labelAt (x ^^^ y) i = labelAt x i ^^^ labelAt y i := by
    simp only [labelAt, Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
  rw [labelAt_mask _ _ _ hi, labelAt_shift, distribute, labelAt_mask _ _ _ hi,
    flipBits_eq, labelAt_flipBits K i hi] at he
  exact he

private theorem read_sign (x : ℕ) :
    x = 2*(x/2) + (x.testBit 0).toNat := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
    simp only [Nat.testBit_zero, h, Nat.zero_ne_one, decide_false, decide_true,
      Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem flip_sign (x : ℕ) :
    x ^^^ 1 = 2*(x/2) + (!(x.testBit 0)).toNat := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr h)]
    simp only [Nat.testBit_zero, h, Nat.zero_ne_one, decide_false, Bool.not_false, Bool.toNat_true]
    omega
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr h)]
    simp only [Nat.testBit_zero, h, decide_true, Bool.not_true, Bool.toNat_false]
    omega

/-- The signed lookup on disk vertices is exactly a permutation and a single
switch per line, extended by the identity on the unused projective labels. -/
theorem exists_signed_label_perm {K LT used N : ℕ} (hK : K ≤ used) (hN : used ≤ N)
    (hsum : imgSum K LT used = (1 <<< used)-1)
    (hflip : (LT >>> (5*K)) &&& ((1 <<< (5*K))-1) =
      (LT &&& ((1 <<< (5*K))-1)) ^^^ (((1 <<< (5*K))-1)/31)) :
    ∃ p : Equiv.Perm (Fin N), ∃ switch : Fin N → Bool,
      (∀ i : Fin N, (p i).val < used ↔ i.val < used) ∧
      (∀ i : Fin N, used ≤ i.val → p i = i) ∧
      ∀ v, v < K+used → ∃ hq : quotient K v < N,
        labelAt LT v = 2*(p ⟨quotient K v, hq⟩).val +
          ((sheet K v).xor (switch ⟨quotient K v, hq⟩)).toNat := by
  let image (i : ℕ) := labelAt LT (baseVertex K i) / 2
  have hp := labelImages_perm hsum
  have within {i : ℕ} (hi : i < used) : image i < used :=
    List.mem_range.mp (hp.mem_iff.mp (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have inj {i j : ℕ} (hi : i < used) (hj : j < used) (he : image i = image j) : i = j :=
    List.inj_on_of_nodup_map (hp.nodup_iff.mpr List.nodup_range)
      (List.mem_range.mpr hi) (List.mem_range.mpr hj) he
  let f (i : Fin N) : Fin N := if hi : i.val < used then ⟨image i.val, (within hi).trans_le hN⟩ else i
  have hf {i : Fin N} (hi : i.val < used) : (f i).val = image i.val := congrArg Fin.val (dite_eq_left hi)
  have fixed {i : Fin N} (hi : ¬ i.val < used) : f i = i := dite_eq_right hi
  have finj : Function.Injective f := by
    intro i j h
    have he := congrArg Fin.val h
    by_cases hi : i.val < used <;> by_cases hj : j.val < used
    · exact Fin.ext (inj hi hj ((hf hi).symm.trans (he.trans (hf hj))))
    · rw [hf hi, fixed hj] at he
      exact (hj (he ▸ within hi)).elim
    · rw [fixed hi, hf hj] at he
      exact (hi (he ▸ within hj)).elim
    · rwa [fixed hi, fixed hj] at h
  let switch (i : Fin N) := (labelAt LT (baseVertex K i.val)).testBit 0
  refine ⟨Equiv.ofBijective f finj.bijective_of_finite, switch, ?_, ?_, ?_⟩
  · intro i
    change (f i).val < used ↔ i.val < used
    by_cases hi : i.val < used
    · exact iff_of_true ((hf hi) ▸ within hi) hi
    · rw [fixed hi]
  · intro i hi
    exact fixed (i := i) (Nat.not_lt.mpr hi)
  · intro v hv
    have hv' : quotient K v < used := by unfold quotient; split <;> omega
    refine ⟨hv'.trans_le hN,?_⟩
    change labelAt LT v = 2*(f ⟨quotient K v,_⟩).val + _
    rw [hf hv']
    dsimp only [switch,image]
    by_cases hfirst : v < K
    · simp only [quotient, hfirst, ite_true, baseVertex, sheet, Nat.not_le.mpr hfirst, false_and,
        decide_false, Bool.false_xor]
      exact read_sign _
    · by_cases hsecond : v < 2*K
      · have hl : v-K < K := by omega
        simp only [quotient, hfirst, ite_false, baseVertex, hl, ite_true, sheet, Nat.le_of_not_gt hfirst,
          hsecond, and_self, decide_true, Bool.true_xor]
        exact (congrArg (labelAt LT) (show v = K+(v-K) by omega)).trans
          ((labelAt_boundary_copy hflip hl).trans (flip_sign _))
      · have hl : ¬ v-K < K := by omega
        simp only [quotient, hfirst, ite_false, baseVertex, hl, sheet, hsecond, and_false, decide_false,
          Bool.false_xor, Nat.sub_add_cancel (Nat.le_of_not_gt hfirst)]
        exact read_sign _

end LinePackings.Census.PackedDisk
