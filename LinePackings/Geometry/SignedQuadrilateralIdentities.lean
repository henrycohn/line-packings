module

public import LinePackings.Geometry.EquilateralQuadrilaterals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Signed four-cycle Gram rules in dimension three -/

public section

namespace LinePackings

private theorem negative_quadrilateral_det (c a b : ℝ) :
    Matrix.det (!![1,c,a,-c; c,1,c,b; a,c,1,c; -c,b,c,1] : Matrix (Fin 4) (Fin 4) ℝ) =
      (1-a^2)*(1-b^2)-4*c^2*(1-c^2) := by
  norm_num [Matrix.det_succ_row_zero, Matrix.det_fin_three, Matrix.det_fin_two,
    Matrix.det_unique, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  ring

/-- Switching three successive contacts to `c` leaves the last contact of a
negative four-cycle at `-c`. Its rank-three minor gives the diagonal identity. -/
theorem negative_quadrilateral_diagonal_identity (X : Configuration 3 4) {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1)
    (h01 : inner ℝ (X 0) (X 1) = c) (h12 : inner ℝ (X 1) (X 2) = c)
    (h23 : inner ℝ (X 2) (X 3) = c) (h30 : inner ℝ (X 3) (X 0) = -c) :
    (1-(inner ℝ (X 0) (X 2))^2)*(1-(inner ℝ (X 1) (X 3))^2) = 4*c^2*(1-c^2) := by
  have h10 := (real_inner_comm (X 0) (X 1)).trans h01
  have h21 := (real_inner_comm (X 1) (X 2)).trans h12
  have h32 := (real_inner_comm (X 2) (X 3)).trans h23
  have h03 := (real_inner_comm (X 3) (X 0)).trans h30
  have hG : (Matrix.of fun i j => inner ℝ (X i) (X j)) =
      (!![1,c,inner ℝ (X 0) (X 2),-c; c,1,c,inner ℝ (X 1) (X 3);
        inner ℝ (X 0) (X 2),c,1,c; -c,inner ℝ (X 1) (X 3),c,1] :
          Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hunit,h01,h12,h23,h30,h10,h21,h32,h03,real_inner_comm]
  have hdet := mixed_inner_det_eq_zero (by decide : 3 < 4) X X
  rw [hG,negative_quadrilateral_det] at hdet
  exact sub_eq_zero.mp hdet

/-- If two unit vectors each have inner product `c` with a third unit vector,
their mutual inner product is at least `2*c^2-1`. -/
theorem two_contacts_inner_ge {d : ℕ} {x y z : Space d} {c : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : inner ℝ x y = c) (hxz : inner ℝ x z = c) :
    2*c^2-1 ≤ inner ℝ y z := by
  have hbound := abs_real_inner_le_norm x (y+z)
  rw [inner_add_right,hxy,hxz,hx,one_mul] at hbound
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hbound 2
  rw [sq_abs,norm_add_sq_real,hy,hz] at hsq
  linarith only [hsq]

/-- Opposite signs along the two paths bound each diagonal from both sides. -/
theorem negative_quadrilateral_abs_diagonal_le (X : Configuration 3 4) {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1)
    (h01 : inner ℝ (X 0) (X 1) = c) (h12 : inner ℝ (X 1) (X 2) = c)
    (h23 : inner ℝ (X 2) (X 3) = c) (h30 : inner ℝ (X 3) (X 0) = -c) :
    |inner ℝ (X 0) (X 2)| ≤ 1-2*c^2 ∧ |inner ℝ (X 1) (X 3)| ≤ 1-2*c^2 := by
  have h10 := (real_inner_comm (X 0) (X 1)).trans h01
  have h21 := (real_inner_comm (X 1) (X 2)).trans h12
  have h32 := (real_inner_comm (X 2) (X 3)).trans h23
  have h03 := (real_inner_comm (X 3) (X 0)).trans h30
  have hx₁ := two_contacts_inner_ge (hunit 1) (hunit 0) (hunit 2) h10 h12
  have hx₂ := two_contacts_inner_ge (hunit 3) (by rw [norm_neg,hunit 0]) (hunit 2)
    (show inner ℝ (X 3) (-X 0) = c by rw [inner_neg_right,h30,neg_neg]) h32
  have hy₁ := two_contacts_inner_ge (hunit 2) (hunit 1) (hunit 3) h21 h23
  have hy₂ := two_contacts_inner_ge (hunit 0) (hunit 1) (by rw [norm_neg,hunit 3]) h01
    (show inner ℝ (X 0) (-X 3) = c by rw [inner_neg_right,h03,neg_neg])
  rw [inner_neg_left] at hx₂
  rw [inner_neg_right] at hy₂
  exact ⟨abs_le.mpr ⟨by linarith only [hx₁],by linarith only [hx₂]⟩,
    abs_le.mpr ⟨by linarith only [hy₁],by linarith only [hy₂]⟩⟩

/-- The sum of the two distinct circle intersections is parallel to the sum
of their centers. The identity is stated without division. -/
theorem equilateral_quadrilateral_reflection (X : Configuration 3 4) {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1)
    (h01 : inner ℝ (X 0) (X 1) = c) (h12 : inner ℝ (X 1) (X 2) = c)
    (h23 : inner ℝ (X 2) (X 3) = c) (h30 : inner ℝ (X 3) (X 0) = c)
    (h02 : X 0 ≠ X 2) (h13 : X 1 ≠ X 3) :
    (1+inner ℝ (X 0) (X 2)) • (X 1+X 3) = (2*c) • (X 0+X 2) := by
  let x := inner ℝ (X 0) (X 2)
  let y := inner ℝ (X 1) (X 3)
  have hdiag : (1+x)*(1+y) = 4*c^2 :=
    equilateral_quadrilateral_diagonal_identity X hunit h01 h12 h23 h30 h02 h13
  have hA : ‖X 1+X 3‖^2 = 2+2*y := by rw [norm_add_sq_real,hunit,hunit]; ring
  have hB : ‖X 0+X 2‖^2 = 2+2*x := by rw [norm_add_sq_real,hunit,hunit]; ring
  have hcross : inner ℝ (X 1+X 3) (X 0+X 2) = 4*c := by
    rw [inner_add_left,inner_add_right,inner_add_right,
      (real_inner_comm (X 0) (X 1)).trans h01,h12,h30,(real_inner_comm (X 2) (X 3)).trans h23]
    ring
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hnorm : ‖(1+x) • (X 1+X 3)-(2*c) • (X 0+X 2)‖^2 = 0 := by
    rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,hcross,
      norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,hA,hB]
    linear_combination (2*(1+x)) * hdiag
  exact sq_eq_zero_iff.mp hnorm

/-- Taking an inner product of the reflection identity gives a scalar
relation with any other representative. -/
theorem equilateral_quadrilateral_reflection_inner (X : Configuration 3 4) {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1)
    (h01 : inner ℝ (X 0) (X 1) = c) (h12 : inner ℝ (X 1) (X 2) = c)
    (h23 : inner ℝ (X 2) (X 3) = c) (h30 : inner ℝ (X 3) (X 0) = c)
    (h02 : X 0 ≠ X 2) (h13 : X 1 ≠ X 3) (z : Space 3) :
    (1+inner ℝ (X 0) (X 2)) * (inner ℝ (X 1) z + inner ℝ (X 3) z) =
      (2*c) * (inner ℝ (X 0) z + inner ℝ (X 2) z) := by
  have h := congrArg (fun v : Space 3 => inner ℝ v z)
    (equilateral_quadrilateral_reflection X hunit h01 h12 h23 h30 h02 h13)
  simpa only [real_inner_smul_left,inner_add_left] using h

end LinePackings
