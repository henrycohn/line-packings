module

public import LinePackings.Congruence

/-! # Congruence preserves every statistic of the absolute Gram entries -/

public section

namespace LinePackings

theorem Congruent.sum_abs_inner {d N : ℕ} {X Y : Configuration d N}
    (h : Congruent X Y) {α : Type*} [AddCommMonoid α] (f : ℝ → α) :
    (∑ i, ∑ j, f |inner ℝ (X i) (X j)|) =
      ∑ i, ∑ j, f |inner ℝ (Y i) (Y j)| := by
  obtain ⟨U, e, ε, hε, hY⟩ := h
  have habs (i j : Fin N) :
      |inner ℝ (Y i) (Y j)| = |inner ℝ (X (e i)) (X (e j))| := by
    rw [hY i, hY j, real_inner_smul_left, real_inner_smul_right, U.inner_map_map]
    rcases hε i with hi | hi <;> rcases hε j with hj | hj <;>
      simp only [hi, hj, one_mul, neg_mul, mul_neg, neg_neg, abs_neg]
  simp only [habs]
  symm
  calc
    _ = ∑ i, ∑ j, f |inner ℝ (X (e i)) (X j)| := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Equiv.sum_comp e (fun j => f |inner ℝ (X (e i)) (X j)|)
    _ = _ := Equiv.sum_comp e (fun i => ∑ j, f |inner ℝ (X i) (X j)|)

theorem Congruent.sum_sq_gram {d N : ℕ} {X Y : Configuration d N}
    (h : Congruent X Y) :
    (∑ i, ∑ j, gram X i j ^ 2) = ∑ i, ∑ j, gram Y i j ^ 2 := by
  simpa only [gram, Matrix.gram_apply, pow_two, abs_mul_abs_self] using
    h.sum_abs_inner (fun t : ℝ => t*t)

end LinePackings
