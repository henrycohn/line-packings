module

public import LinePackings.Constructions
public import LinePackings.Coherence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact feasibility of the twelve rhombicuboctahedral lines -/

public section

namespace LinePackings

private theorem inner_vector3 (a b c d e f : ℝ) :
    inner ℝ (vector3 a b c) (vector3 d e f) = a*d+b*e+c*f := by
  simp [vector3, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  ring

private def rcoRaw (a : ℝ) : Configuration 3 12 :=
  ![vector3 a 1 1, vector3 a 1 (-1), vector3 a (-1) 1, vector3 a (-1) (-1),
    vector3 1 a 1, vector3 1 a (-1), vector3 (-1) a 1, vector3 (-1) a (-1),
    vector3 1 1 a, vector3 1 (-1) a, vector3 (-1) 1 a, vector3 (-1) (-1) a]

private theorem rcoRaw_self_inner (a : ℝ) (i : Fin 12) :
    inner ℝ (rcoRaw a i) (rcoRaw a i) = a^2 + 2 := by
  fin_cases i <;> norm_num [rcoRaw, inner_vector3, -inner_self_eq_norm_sq_to_K] <;> ring

private theorem rcoRaw_abs_inner_le {i j : Fin 12} (hij : i ≠ j) :
    |inner ℝ (rcoRaw (1 + Real.sqrt 2) i) (rcoRaw (1 + Real.sqrt 2) j)| ≤
      (1 + Real.sqrt 2)^2 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  have habs : |1 + Real.sqrt 2| = 1 + Real.sqrt 2 := abs_of_pos (by positivity)
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    rw [abs_le]
    constructor <;> norm_num [rcoRaw, inner_vector3, -inner_self_eq_norm_sq_to_K] <;>
      nlinarith only [hs, hp, habs]

theorem coherence12_pos : 0 < coherence12 := by
  unfold coherence12
  positivity

theorem coherence12_lt_three_quarters : coherence12 < (3/4 : ℝ) := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  have hlt : Real.sqrt 2 < (23/16 : ℝ) := by nlinarith only [hs, hp]
  unfold coherence12
  linarith only [hlt]

private theorem rco_scale_contact :
    ((Real.sqrt ((1 + Real.sqrt 2)^2 + 2))⁻¹)^2 * (1 + Real.sqrt 2)^2 =
      coherence12 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have ha : (1 + Real.sqrt 2)^2 = 3 + 2 * Real.sqrt 2 := by nlinarith only [hs]
  rw [inv_pow, Real.sq_sqrt (by positivity), ha]
  have hden : 3 + 2 * Real.sqrt 2 + 2 ≠ 0 := by positivity
  unfold coherence12
  field_simp
  nlinarith only [hs]

theorem rhombicuboctahedralLines_unit (i : Fin 12) :
    ‖rhombicuboctahedralLines i‖ = 1 := by
  have hnorm : 0 < (1 + Real.sqrt 2)^2 + 2 := by positivity
  have hself : inner ℝ (rhombicuboctahedralLines i) (rhombicuboctahedralLines i) = 1 := by
    change inner ℝ
      ((Real.sqrt ((1 + Real.sqrt 2)^2 + 2))⁻¹ • rcoRaw (1 + Real.sqrt 2) i)
      ((Real.sqrt ((1 + Real.sqrt 2)^2 + 2))⁻¹ • rcoRaw (1 + Real.sqrt 2) i) = 1
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
      rcoRaw_self_inner, inv_pow, Real.sq_sqrt hnorm.le, inv_mul_cancel₀ hnorm.ne']
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [real_inner_self_eq_norm_sq, one_pow] using hself

theorem rhombicuboctahedralLines_abs_inner_le {i j : Fin 12} (hij : i ≠ j) :
    |inner ℝ (rhombicuboctahedralLines i) (rhombicuboctahedralLines j)| ≤ coherence12 := by
  change |inner ℝ
    ((Real.sqrt ((1 + Real.sqrt 2)^2 + 2))⁻¹ • rcoRaw (1 + Real.sqrt 2) i)
    ((Real.sqrt ((1 + Real.sqrt 2)^2 + 2))⁻¹ • rcoRaw (1 + Real.sqrt 2) j)| ≤ _
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
    abs_mul, abs_of_nonneg (sq_nonneg _), ← rco_scale_contact]
  exact mul_le_mul_of_nonneg_left (rcoRaw_abs_inner_le hij) (sq_nonneg _)

theorem coherence_rhombicuboctahedralLines :
    coherence rhombicuboctahedralLines = coherence12 := by
  apply le_antisymm
  · exact (coherence_le_iff _ coherence12_pos.le).mpr
      (fun _ _ hij => rhombicuboctahedralLines_abs_inner_le hij)
  · have h := abs_inner_le_coherence rhombicuboctahedralLines (by decide : (0 : Fin 12) ≠ 1)
    have heq : inner ℝ (rhombicuboctahedralLines 0) (rhombicuboctahedralLines 1) =
        coherence12 := by
      simp only [rhombicuboctahedralLines, Matrix.cons_val_zero, Matrix.cons_val_one,
        real_inner_smul_left, real_inner_smul_right, inner_vector3]
      convert rco_scale_contact using 1
      ring
    rw [heq, abs_of_pos coherence12_pos] at h
    exact h

theorem rhombicuboctahedralLines_isLinePacking :
    IsLinePacking rhombicuboctahedralLines := by
  apply isLinePacking_of_coherence_lt_one _ rhombicuboctahedralLines_unit
  rw [coherence_rhombicuboctahedralLines]
  exact coherence12_lt_three_quarters.trans (by norm_num)

end LinePackings
