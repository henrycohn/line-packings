module

public import LinePackings.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Vanishing mixed Gram minors above the ambient dimension -/

public section

namespace LinePackings

/-- Row and column selections may differ; independence of either list is not required. -/
theorem mixed_inner_det_eq_zero {d k : ℕ} (hdk : d < k)
    (X Y : Fin k → Space d) :
    Matrix.det (Matrix.of fun i j => inner ℝ (X i) (Y j)) = 0 := by
  let A : Matrix (Fin k) (Fin d) ℝ := Matrix.of fun i t => X i t
  let B : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun t j => Y j t
  have hmatrix : Matrix.of (fun i j => inner ℝ (X i) (Y j)) =
      A * B := by
    ext i j
    simp only [Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mul_apply, A, B, mul_comm]
  rw [hmatrix]
  by_contra hdet
  have hrank : (A * B).rank ≤ d :=
    (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hrank
  exact (Nat.not_le_of_lt hdk) hrank

theorem gram_submatrix_det_eq_zero {d N k : ℕ} (hdk : d < k)
    (X : Configuration d N) (rows columns : Fin k → Fin N) :
    ((gram X).submatrix rows columns).det = 0 := by
  exact mixed_inner_det_eq_zero hdk (X ∘ rows) (X ∘ columns)

end LinePackings
