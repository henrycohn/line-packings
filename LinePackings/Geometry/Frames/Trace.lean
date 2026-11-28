module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The trace bound for a finite family of unit vectors

The proof uses the coordinate form of Cauchy–Schwarz. It applies to every
family of unit vectors, without a spanning or distinctness assumption.
-/

public section

namespace LinePackings

/-- The squared Gram entries of a real rectangular array have the same sum
whether its rows or its columns are used. -/
theorem sum_sq_row_gram_eq_sum_sq_column_gram {N d : ℕ}
    (x : Fin N → Fin d → ℝ) :
    (∑ i, ∑ j, (∑ a, x i a * x j a) ^ 2) =
      ∑ a, ∑ b, (∑ i, x i a * x i b) ^ 2 := by
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ i, ∑ j, ∑ a, ∑ b, x i a * x j a * (x i b * x j b)) =
        ∑ i, ∑ a, ∑ b, ∑ j, x i a * x j a * (x i b * x j b) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ b, ∑ i, ∑ j, x i a * x j a * (x i b * x j b) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- The frame potential expressed using the coordinate frame operator. -/
theorem sum_sq_inner_eq_sum_sq_frame {N d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∑ i, ∑ j, (inner ℝ (X i) (X j)) ^ 2) =
      ∑ a, ∑ b, (∑ i, X i a * X i b) ^ 2 := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm] using
    sum_sq_row_gram_eq_sum_sq_column_gram (fun i a => X i a)

/-- The total squared coordinate mass of a family of unit vectors. -/
theorem sum_frame_diagonal {N d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (hX : ∀ i, ‖X i‖ = 1) :
    (∑ a, ∑ i, (X i a) ^ 2) = (N : ℝ) := by
  rw [Finset.sum_comm]
  simp only [← EuclideanSpace.real_norm_sq_eq, hX, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The trace/Welch bound, before bounding the off-diagonal Gram entries
by the coherence. This includes zero-dimensional and empty families. -/
theorem trace_bound {N d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (hX : ∀ i, ‖X i‖ = 1) :
    (N : ℝ) ^ 2 ≤ (d : ℝ) * ∑ i, ∑ j, (inner ℝ (X i) (X j)) ^ 2 := by
  have hCS : (N : ℝ) ^ 2 ≤ (d : ℝ) * ∑ a, (∑ i, (X i a) ^ 2) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ))
      (fun a => ∑ i, (X i a) ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    rw [sum_frame_diagonal X hX] at h
    exact h
  have hdiag : (∑ a, (∑ i, (X i a) ^ 2) ^ 2) ≤
      ∑ a, ∑ b, (∑ i, X i a * X i b) ^ 2 := by
    apply Finset.sum_le_sum
    intro a ha
    simpa only [pow_two] using
      Finset.single_le_sum (fun b _ => sq_nonneg (∑ i, X i a * X i b))
        (Finset.mem_univ a)
  calc
    (N : ℝ) ^ 2 ≤ (d : ℝ) * ∑ a, (∑ i, (X i a) ^ 2) ^ 2 := hCS
    _ ≤ (d : ℝ) * ∑ a, ∑ b, (∑ i, X i a * X i b) ^ 2 :=
      mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg d)
    _ = _ := by rw [sum_sq_inner_eq_sum_sq_frame]

/-- Squared distance of a real square array from a scalar identity matrix. -/
theorem sum_sq_sub_scalar_diagonal {d : ℕ} (A : Fin d → Fin d → ℝ) (c : ℝ) :
    (∑ a, ∑ b, (A a b - if a = b then c else 0) ^ 2) =
      (∑ a, ∑ b, (A a b) ^ 2) - 2 * c * (∑ a, A a a) + (d : ℝ) * c ^ 2 := by
  classical
  have hrow (a : Fin d) :
      (∑ b, (A a b - if a = b then c else 0) ^ 2) =
        (∑ b, (A a b) ^ 2) + (c ^ 2 - 2 * c * A a a) := by
    calc
      _ = ∑ b, ((A a b) ^ 2 + if a = b then c ^ 2 - 2 * c * A a b else 0) := by
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hab : a = b
        · simp only [hab, ite_true]
          ring
        · simp only [hab, ite_false, sub_zero, add_zero]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Equality in the trace bound holds exactly for a tight frame: its
coordinate frame operator is `(N / d)` times the identity matrix. -/
theorem trace_bound_eq_iff {N d : ℕ} (hd : 0 < d)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (hX : ∀ i, ‖X i‖ = 1) :
    (N : ℝ) ^ 2 = (d : ℝ) * (∑ i, ∑ j, (inner ℝ (X i) (X j)) ^ 2) ↔
      ∀ a b : Fin d, (∑ i, X i a * X i b) = if a = b then (N : ℝ) / d else 0 := by
  let A : Fin d → Fin d → ℝ := fun a b => ∑ i, X i a * X i b
  have htr : (∑ a, A a a) = (N : ℝ) := by
    dsimp only [A]
    simp_rw [← pow_two]
    exact sum_frame_diagonal X hX
  have hpotential : (∑ i, ∑ j, (inner ℝ (X i) (X j)) ^ 2) =
      ∑ a, ∑ b, (A a b) ^ 2 := sum_sq_inner_eq_sum_sq_frame X
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hcd : (N : ℝ) / d * d = N := div_mul_cancel₀ _ hd0
  constructor
  · intro heq
    have hdefect := sum_sq_sub_scalar_diagonal A ((N : ℝ) / d)
    have hzero_mul : (d : ℝ) *
        (∑ a, ∑ b, (A a b - if a = b then (N : ℝ) / d else 0) ^ 2) = 0 := by
      calc
        _ = (d : ℝ) * (∑ a, ∑ b, (A a b) ^ 2) -
            2 * ((N : ℝ) / d * d) * N + ((N : ℝ) / d * d) ^ 2 := by
          rw [hdefect, htr]
          ring
        _ = 0 := by rw [← hpotential, ← heq, hcd]; ring
    have hzero := (mul_eq_zero.mp hzero_mul).resolve_left hd0
    intro a b
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg (fun b _ =>
        sq_nonneg (A a b - if a = b then (N : ℝ) / d else 0)))).mp hzero a
          (Finset.mem_univ a)
    have hentry := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => sq_nonneg (A a b - if a = b then (N : ℝ) / d else 0))).mp hrow b
        (Finset.mem_univ b)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hentry)
  · intro hA
    change ∀ a b, A a b = if a = b then (N : ℝ) / d else 0 at hA
    rw [hpotential]
    simp_rw [hA]
    have hsum : (∑ a : Fin d, ∑ b : Fin d,
        (if a = b then (N : ℝ) / d else 0) ^ 2) = (d : ℝ) * ((N : ℝ) / d) ^ 2 := by
      simp [ite_pow]
    rw [hsum]
    calc
      (N : ℝ) ^ 2 = ((N : ℝ) / d * d) ^ 2 := by rw [hcd]
      _ = _ := by ring

end LinePackings
