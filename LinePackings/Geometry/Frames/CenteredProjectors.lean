module

public import LinePackings.Basic
public import LinePackings.Geometry.Frames.TracelessSymmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Centered projectors and their Gram matrix in the trace-free symmetric space. -/

@[expose] public section
namespace LinePackings
noncomputable section
open Matrix

/-- Columns of the centered rank-one projectors, indexed by matrix entries. -/
def centeredProjectors {d N : ℕ} (X : Configuration d N) :
    Matrix (Fin d × Fin d) (Fin N) ℝ :=
  fun p i => X i p.1 * X i p.2 - if p.1 = p.2 then 1 / (d : ℝ) else 0

/-- The Gram matrix of the centered projectors in the Frobenius inner product. -/
def centeredProjectorGram {d N : ℕ} (X : Configuration d N) : Matrix (Fin N) (Fin N) ℝ :=
  (centeredProjectors X)ᴴ * centeredProjectors X

theorem centeredProjectors_symmetric {d N : ℕ} (X : Configuration d N)
    (i : Fin N) (a b : Fin d) :
    centeredProjectors X (a, b) i = centeredProjectors X (b, a) i := by
  simp only [centeredProjectors, eq_comm, mul_comm]

theorem centeredProjectors_trace {d N : ℕ} (hd : 0 < d) (X : Configuration d N)
    (hX : ∀ i, ‖X i‖ = 1) (i : Fin N) :
    (∑ a, centeredProjectors X (a, a) i) = 0 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [centeredProjectors, ite_true, Finset.sum_sub_distrib,
    ← pow_two, ← EuclideanSpace.real_norm_sq_eq, hX, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem sum_centered_products {d : ℕ} (x y : Fin d → ℝ) (t : ℝ) :
    (∑ a, ∑ b, (x a * x b - if a = b then t else 0) *
      (y a * y b - if a = b then t else 0)) =
      (∑ a, x a * y a)^2 - t * ((∑ a, (x a)^2) + (∑ a, (y a)^2)) +
        (d : ℝ) * t^2 := by
  have hterm (a b : Fin d) :
      (x a * x b - if a = b then t else 0) *
        (y a * y b - if a = b then t else 0) =
      (x a * y a) * (x b * y b) - if a = b then t * ((x a)^2 + (y a)^2 - t) else 0 := by
    by_cases hab : a = b
    · subst b
      simp only [ite_true]
      ring
    · simp only [hab, ite_false, sub_zero]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Unit vectors give the familiar squared-inner-product entry formula. -/
theorem centeredProjectorGram_apply {d N : ℕ} (hd : 0 < d) (X : Configuration d N)
    (hX : ∀ i, ‖X i‖ = 1) (i j : Fin N) :
    centeredProjectorGram X i j = (inner ℝ (X i) (X j))^2 - 1 / (d : ℝ) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [centeredProjectorGram, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial, centeredProjectors, Fintype.sum_prod_type]
  rw [sum_centered_products]
  simp only [← EuclideanSpace.real_norm_sq_eq, hX, one_pow,
    PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  simp_rw [mul_comm (X j _) (X i _)]
  field_simp
  ring

theorem centeredProjectorGram_posSemidef {d N : ℕ} (X : Configuration d N) :
    (centeredProjectorGram X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _

/-- The rank bound uses only the independent symmetric coordinates. -/
theorem centeredProjectorGram_rank_le {d N : ℕ} (o : Fin d) (X : Configuration d N)
    (hX : ∀ i, ‖X i‖ = 1) :
    (centeredProjectorGram X).rank ≤
      Fintype.card (IndependentSymmetricCoordinates (Fin d) o) := by
  rw [centeredProjectorGram, Matrix.rank_conjTranspose_mul_self]
  exact rank_le_independent_symmetric_coordinates o (centeredProjectors X)
    (centeredProjectors_symmetric X)
    (centeredProjectors_trace (Nat.zero_le o.val |>.trans_lt o.isLt) X hX)

theorem centeredProjectorGram_rank_three {N : ℕ} (X : Configuration 3 N)
    (hX : ∀ i, ‖X i‖ = 1) : (centeredProjectorGram X).rank ≤ 5 := by
  simpa only [card_independent_symmetric_three] using centeredProjectorGram_rank_le 0 X hX

theorem centeredProjectorGram_rank_four {N : ℕ} (X : Configuration 4 N)
    (hX : ∀ i, ‖X i‖ = 1) : (centeredProjectorGram X).rank ≤ 9 := by
  simpa only [card_independent_symmetric_four] using centeredProjectorGram_rank_le 0 X hX

end
end LinePackings
