module

public import LinePackings.Geometry.Frames.Trace
public import LinePackings.Coherence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coherence bounds and their equality cases

The coordinate trace bound and the entrywise coherence bound give the Welch
inequality. Equality requires both a tight frame and equal absolute values
of every off-diagonal Gram entry.
-/

public section

namespace LinePackings

/-- An entrywise upper bound which separates the unit diagonal from the
off-diagonal coherence bound. -/
theorem inner_sq_le_coherence_majorant {d N : ℕ} (X : Configuration d N)
    (hX : ∀ i, ‖X i‖ = 1) (i j : Fin N) :
    (inner ℝ (X i) (X j)) ^ 2 ≤
      coherence X ^ 2 + if i = j then 1 - coherence X ^ 2 else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [real_inner_self_eq_norm_sq, hX i, one_pow, ite_true]
    exact le_of_eq (by ring)
  · simp only [hij, ite_false, add_zero]
    have h := (sq_le_sq₀ (abs_nonneg (inner ℝ (X i) (X j))) (coherence_nonneg X)).mpr
      (abs_inner_le_coherence X hij)
    simpa only [sq_abs] using h

/-- The sum of the entrywise coherence majorant, including the empty case. -/
theorem sum_coherence_majorant (N : ℕ) (c : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, (c ^ 2 + if i = j then 1 - c ^ 2 else 0)) =
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * c ^ 2 := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp
  ring

/-- The upper half of the trace bound, obtained from the coherence. -/
theorem frame_potential_le_coherence {d N : ℕ} (X : Configuration d N)
    (hX : ∀ i, ‖X i‖ = 1) :
    (∑ i, ∑ j, (inner ℝ (X i) (X j)) ^ 2) ≤
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * coherence X ^ 2 := by
  rw [← sum_coherence_majorant N (coherence X)]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    inner_sq_le_coherence_majorant X hX i j))

/-- Equality in the coherence upper estimate is equivalent to
equiangularity; the conclusion is vacuous for fewer than two vectors. -/
theorem frame_potential_eq_coherence_iff {d N : ℕ} (X : Configuration d N)
    (hX : ∀ i, ‖X i‖ = 1) :
    (∑ i, ∑ j, (inner ℝ (X i) (X j)) ^ 2) =
        (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * coherence X ^ 2 ↔
      ∀ i j, i ≠ j → |inner ℝ (X i) (X j)| = coherence X := by
  rw [← sum_coherence_majorant N (coherence X)]
  constructor
  · intro heq i j hij
    have hrow := (Finset.sum_eq_sum_iff_of_le (fun i _ =>
      Finset.sum_le_sum (fun j _ => inner_sq_le_coherence_majorant X hX i j))).mp
        heq i (Finset.mem_univ i)
    have hentry := (Finset.sum_eq_sum_iff_of_le
      (fun j _ => inner_sq_le_coherence_majorant X hX i j)).mp hrow j
        (Finset.mem_univ j)
    apply (sq_eq_sq₀ (abs_nonneg _) (coherence_nonneg X)).mp
    simpa only [sq_abs, hij, ite_false, add_zero] using hentry
  · intro heq
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i = j
    · subst j
      simp only [real_inner_self_eq_norm_sq, hX i, one_pow, ite_true]
      ring
    · have hentry := congrArg (fun t : ℝ => t ^ 2) (heq i j hij)
      simpa only [sq_abs, hij, ite_false, add_zero] using hentry

/-- The Welch bound in a form which needs no positivity or cardinality
side conditions and makes sense also for an empty family. -/
theorem welch_bound {d N : ℕ} (X : Configuration d N) (hX : ∀ i, ‖X i‖ = 1) :
    (N : ℝ) ^ 2 ≤ (d : ℝ) *
      ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * coherence X ^ 2) :=
  (trace_bound X hX).trans
    (mul_le_mul_of_nonneg_left (frame_potential_le_coherence X hX) (Nat.cast_nonneg d))

/-- The usual lower bound for squared coherence, when its denominator is
positive. -/
theorem welch_sq_lower_bound {d N : ℕ} (hd : 0 < d) (hN : 1 < N)
    (X : Configuration d N) (hX : ∀ i, ‖X i‖ = 1) :
    ((N : ℝ) - d) / ((d : ℝ) * ((N : ℝ) - 1)) ≤ coherence X ^ 2 := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_trans zero_lt_one hNR
  have hcancel : (N : ℝ) ≤ (d : ℝ) * (1 + ((N : ℝ) - 1) * coherence X ^ 2) := by
    apply (mul_le_mul_iff_left₀ hN0).mp
    convert welch_bound X hX using 1 <;> ring
  apply (div_le_iff₀ (mul_pos hdR (sub_pos.mpr hNR))).mpr
  nlinarith only [hcancel]

/-- Equality throughout the two trace estimates is equivalent to a tight
frame whose distinct indexed vectors have one absolute inner product. -/
theorem welch_bound_eq_iff {d N : ℕ} (hd : 0 < d)
    (X : Configuration d N) (hX : ∀ i, ‖X i‖ = 1) :
    (N : ℝ) ^ 2 = (d : ℝ) *
        ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * coherence X ^ 2) ↔
      (∀ a b : Fin d, (∑ i, X i a * X i b) = if a = b then (N : ℝ) / d else 0) ∧
      (∀ i j, i ≠ j → |inner ℝ (X i) (X j)| = coherence X) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  constructor
  · intro heq
    have htrace : (N : ℝ) ^ 2 =
        (d : ℝ) * (∑ i, ∑ j, (inner ℝ (X i) (X j)) ^ 2) := by
      apply le_antisymm (trace_bound X hX)
      calc
        _ ≤ (d : ℝ) *
            ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * coherence X ^ 2) :=
          mul_le_mul_of_nonneg_left (frame_potential_le_coherence X hX) (Nat.cast_nonneg d)
        _ = _ := heq.symm
    have hupper := mul_left_cancel₀ hd0 (htrace.symm.trans heq)
    exact ⟨(trace_bound_eq_iff hd X hX).mp htrace,
      (frame_potential_eq_coherence_iff X hX).mp hupper⟩
  · rintro ⟨hframe, hequi⟩
    rw [← (frame_potential_eq_coherence_iff X hX).mpr hequi]
    exact (trace_bound_eq_iff hd X hX).mpr hframe

/-- Four unit vectors in three dimensions have coherence at least `1/3`. -/
theorem four_coherence_lower_bound (X : Configuration 3 4) (hX : ∀ i, ‖X i‖ = 1) :
    (1 : ℝ) / 3 ≤ coherence X := by
  have hsq := welch_sq_lower_bound (by decide : 0 < 3) (by decide : 1 < 4) X hX
  norm_num at hsq
  apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) (coherence_nonneg X)).mp
  nlinarith only [hsq]

/-- The coarse five-line lower bound used in the finite geometric argument. -/
theorem five_coherence_lower_bound (X : Configuration 3 5) (hX : ∀ i, ‖X i‖ = 1) :
    (1 : ℝ) / Real.sqrt 6 ≤ coherence X := by
  have hsq := welch_sq_lower_bound (by decide : 0 < 3) (by decide : 1 < 5) X hX
  norm_num at hsq
  have h := Real.sqrt_le_iff.mpr ⟨coherence_nonneg X, hsq⟩
  simpa only [Real.sqrt_div zero_le_one, Real.sqrt_one] using h

/-- Six unit vectors in three dimensions have coherence at least `1/√5`. -/
theorem six_coherence_lower_bound (X : Configuration 3 6) (hX : ∀ i, ‖X i‖ = 1) :
    (1 : ℝ) / Real.sqrt 5 ≤ coherence X := by
  have hsq := welch_sq_lower_bound (by decide : 0 < 3) (by decide : 1 < 6) X hX
  norm_num at hsq
  have h := Real.sqrt_le_iff.mpr ⟨coherence_nonneg X, hsq⟩
  simpa only [Real.sqrt_div zero_le_one, Real.sqrt_one] using h

end LinePackings
