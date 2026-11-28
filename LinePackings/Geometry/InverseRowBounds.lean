module

public import LinePackings.Geometry.MatrixResidualBounds
public import LinePackings.Arithmetic.ScaledConfigurations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residual bounds with individual signed inverse rows

The improved isolation argument bounds `B(Aη)` directly by `D T²`,
rather than multiplying two coarse operator bounds. A residual below one
then gives the nonlinear displacement bound, and the source coordinate
tolerance `1/(6 N C)` forces the displacement to vanish.
-/

public section

namespace LinePackings

open Matrix

theorem norm_le_of_inverse_image_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (A : Matrix κ ι ℝ) (B : Matrix ι κ ℝ) (v : ι → ℝ)
    {ε T : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hR : ∀ i, ∑ j, |((1 : Matrix ι ι ℝ)-B*A) i j| ≤ ε)
    (himage : ‖B *ᵥ (A *ᵥ v)‖ ≤ T) : ‖v‖ ≤ T/(1-ε) := by
  have hid : v = B *ᵥ (A *ᵥ v)+(1-B*A) *ᵥ v := by
    rw [sub_mulVec, one_mulVec, mulVec_mulVec]
    abel
  have hnorm : ‖v‖ ≤ T+ε*‖v‖ := by
    calc
      ‖v‖ = ‖B *ᵥ (A *ᵥ v)+(1-B*A) *ᵥ v‖ := congrArg norm hid
      _ ≤ ‖B *ᵥ (A *ᵥ v)‖+‖(1-B*A) *ᵥ v‖ := norm_add_le _ _
      _ ≤ _ := add_le_add himage (norm_mulVec_le_of_row_bounds _ hε0 hR _)
  apply (le_div_iff₀ (sub_pos.mpr hε1)).mpr
  nlinarith only [hnorm]

theorem displacement_zero_of_quadratic_bound {N : ℕ} (η : Configuration 3 N)
    {C : ℝ} (hC : 0 ≤ C)
    (hquad : ‖flattenConfiguration η‖ ≤ C*displacementEnergy η)
    (hsmall : (3*N:ℝ)*C*‖flattenConfiguration η‖ < 1) : η = 0 := by
  have he := displacementEnergy_le_flatten_norm_sq η
  have hz : ‖flattenConfiguration η‖ = 0 := by
    by_contra hn
    have hp : 0 < ‖flattenConfiguration η‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have hbad : ‖flattenConfiguration η‖ < ‖flattenConfiguration η‖ := by
      calc
        _ ≤ C*displacementEnergy η := hquad
        _ ≤ C*((3*N:ℝ)*‖flattenConfiguration η‖^2) := mul_le_mul_of_nonneg_left he hC
        _ = ((3*N:ℝ)*C*‖flattenConfiguration η‖)*‖flattenConfiguration η‖ := by ring
        _ < _ := by simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall hp
    exact lt_irrefl _ hbad
  apply displacementEnergy_eq_zero_iff η |>.mp
  apply le_antisymm _ (displacementEnergy_nonneg η)
  simpa only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using he

theorem displacement_zero_of_coordinate_bound {N : ℕ} (hN : 0 < N)
    (η : Configuration 3 N) {C : ℝ} (hC : 0 < C)
    (hquad : ‖flattenConfiguration η‖ ≤ C*displacementEnergy η)
    (hclose : ∀ i k, |η i k| ≤ 1/(6*N*C)) : η = 0 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn : ‖flattenConfiguration η‖ ≤ 1/(6*N*C) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 1/(6*N*C))).mpr
    intro j
    simpa only [Real.norm_eq_abs, flattenConfiguration] using hclose j.1 j.2
  have hscale : (3*N:ℝ)*C*(1/(6*N*C)) = 1/2 := by
    have hn0 := hN'.ne'
    have hc0 := hC.ne'
    field_simp
    ring
  apply displacement_zero_of_quadratic_bound η hC.le hquad
  have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ (3*N:ℝ)*C by positivity)
  rw [hscale] at h
  exact lt_of_le_of_lt h (by norm_num)

end LinePackings
