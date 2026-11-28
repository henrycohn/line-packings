module

public import LinePackings.Geometry.Frames.Welch
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Gram matrices of tight frames

If the coordinate frame operator is a scalar identity, associativity of
rectangular matrix multiplication gives the corresponding Gram-matrix
quadratic equation. No spanning hypothesis is required.
-/

public section

namespace LinePackings

/-- Coordinate tightness implies the quadratic equation for the Gram matrix. -/
theorem gram_mul_gram_of_tight_frame {d N : ℕ} (X : Configuration d N) (r : ℝ)
    (hframe : ∀ a b : Fin d, (∑ i, X i a * X i b) = if a = b then r else 0) :
    Matrix.gram ℝ X * Matrix.gram ℝ X = r • Matrix.gram ℝ X := by
  let A : Matrix (Fin d) (Fin N) ℝ := Matrix.of fun a i => X i a
  have hgram : Matrix.gram ℝ X = A.transpose * A := by
    simpa only [EuclideanSpace.basisFun_repr, Matrix.conjTranspose_eq_transpose_of_trivial, A] using
      Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin d) ℝ) X
  have hAA : A * A.transpose = r • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext a b
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, A, Matrix.of_apply] using hframe a b
  simp only [hgram]
  calc
    (A.transpose * A) * (A.transpose * A) = A.transpose * ((A * A.transpose) * A) := by
      simp only [Matrix.mul_assoc]
    _ = A.transpose * ((r • (1 : Matrix (Fin d) (Fin d) ℝ)) * A) := by rw [hAA]
    _ = r • (A.transpose * A) := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

/-- Equality in the trace estimate gives `G² = (N/d) G`. -/
theorem gram_mul_gram_of_trace_equality {d N : ℕ} (hd : 0 < d)
    (X : Configuration d N) (hX : ∀ i, ‖X i‖ = 1)
    (heq : (N : ℝ) ^ 2 = (d : ℝ) * (∑ i, ∑ j, (inner ℝ (X i) (X j)) ^ 2)) :
    Matrix.gram ℝ X * Matrix.gram ℝ X = ((N : ℝ) / d) • Matrix.gram ℝ X :=
  gram_mul_gram_of_tight_frame X ((N : ℝ) / d) ((trace_bound_eq_iff hd X hX).mp heq)

/-- Equality in the Welch bound gives `G² = (N/d) G`. -/
theorem gram_mul_gram_of_welch_equality {d N : ℕ} (hd : 0 < d)
    (X : Configuration d N) (hX : ∀ i, ‖X i‖ = 1)
    (heq : (N : ℝ) ^ 2 = (d : ℝ) *
      ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * coherence X ^ 2)) :
    Matrix.gram ℝ X * Matrix.gram ℝ X = ((N : ℝ) / d) • Matrix.gram ℝ X :=
  gram_mul_gram_of_tight_frame X ((N : ℝ) / d) ((welch_bound_eq_iff hd X hX).mp heq).1

end LinePackings
