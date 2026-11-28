module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Certified matrix inverse bounds in the maximum coordinate norm -/

public section

namespace LinePackings

open Matrix

theorem norm_mulVec_le_of_row_bounds {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hrows : ∀ i, ∑ j, |A i j| ≤ b) (v : ι → ℝ) :
    ‖A *ᵥ v‖ ≤ b*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hb (norm_nonneg v))).mpr
  intro i
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  calc
    _ ≤ ∑ j, |A i j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j)
        (abs_nonneg _)
    _ = (∑ j, |A i j|) * ‖v‖ := (Finset.sum_mul ..).symm
    _ ≤ b*‖v‖ := mul_le_mul_of_nonneg_right (hrows i) (norm_nonneg v)

/-- A row-sum bound for `B` and a residual strictly below one certify a left inverse bound. -/
theorem norm_le_of_inverse_residual {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (B : Matrix ι κ ℝ) {β ε K : ℝ}
    (hβ : 0 ≤ β) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hK : β ≤ K*(1-ε))
    (hB : ∀ i, ∑ j, |B i j| ≤ β)
    (hR : ∀ i, ∑ j, |((1 : Matrix ι ι ℝ)-B*A) i j| ≤ ε) (v : ι → ℝ) :
    ‖v‖ ≤ K*‖A *ᵥ v‖ := by
  have hid : v = B *ᵥ (A *ᵥ v)+(1-B*A) *ᵥ v := by
    rw [sub_mulVec, one_mulVec, mulVec_mulVec]
    abel
  have hnorm : ‖v‖ ≤ β*‖A *ᵥ v‖+ε*‖v‖ := by
    calc
      ‖v‖ = ‖B *ᵥ (A *ᵥ v)+(1-B*A) *ᵥ v‖ := congrArg norm hid
      _ ≤ ‖B *ᵥ (A *ᵥ v)‖+‖(1-B*A) *ᵥ v‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_mulVec_le_of_row_bounds B hβ hB _)
        (norm_mulVec_le_of_row_bounds _ hε0 hR _)
  have hscaled := mul_le_mul_of_nonneg_right hK (norm_nonneg (A *ᵥ v))
  have hmul : ‖v‖*(1-ε) ≤ (K*‖A *ᵥ v‖)*(1-ε) := by
    nlinarith only [hnorm, hscaled]
  exact (mul_le_mul_iff_of_pos_right (sub_pos.mpr hε1)).mp hmul

end LinePackings
