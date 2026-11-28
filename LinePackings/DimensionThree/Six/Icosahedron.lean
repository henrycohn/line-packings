module

public import LinePackings.Constructions
public import LinePackings.Coherence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact icosahedral coordinates and their coherence -/

public section

namespace LinePackings

private theorem inner_vector3 (a b c d e f : ℝ) :
    inner ℝ (vector3 a b c) (vector3 d e f) = a*d+b*e+c*f := by
  simp [vector3, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  ring

private def icoSign : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, -1, 1, -1, 1, -1;
     -1, 0, 1, -1, -1, 1;
     1, 1, 0, -1, 1, 1;
     -1, -1, -1, 0, 1, 1;
     1, -1, 1, 1, 0, 1;
     -1, 1, 1, 1, 1, 0]

private theorem ico_gram (i j : Fin 6) :
    inner ℝ (icosahedralLines i) (icosahedralLines j) =
      if i = j then 1 else (icoSign i j : ℝ) / Real.sqrt 5 := by
  have hs : (Real.sqrt 5)^2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hphi : goldenRatio^2 = goldenRatio + 1 := by
    dsimp only [goldenRatio]
    nlinarith only [hs]
  have hn : 0 < 1 + goldenRatio^2 := by positivity
  have ha : ((Real.sqrt (1 + goldenRatio^2))⁻¹)^2 *
      (1 + goldenRatio^2) = 1 := by
    rw [inv_pow, Real.sq_sqrt hn.le]
    exact inv_mul_cancel₀ (ne_of_gt hn)
  have hb : ((Real.sqrt (1 + goldenRatio^2))⁻¹)^2 *
      goldenRatio = 1 / Real.sqrt 5 := by
    rw [inv_pow, Real.sq_sqrt hn.le]
    have hp : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
    dsimp only [goldenRatio]
    nlinarith only [hs]
  have hscaled := congrArg
    (fun z : ℝ => ((Real.sqrt (1 + goldenRatio^2))⁻¹)^2 * z) hphi
  simp only [one_div] at hb
  fin_cases i <;> fin_cases j <;>
    norm_num [icosahedralLines, icoSign, real_inner_smul_left,
      real_inner_smul_right, inner_vector3, div_eq_mul_inv,
      -inner_self_eq_norm_sq_to_K] <;>
    nlinarith only [ha, hb, hscaled]

theorem icosahedralLines_unit (i : Fin 6) : ‖icosahedralLines i‖ = 1 := by
  have h := ico_gram i i
  simp only [ite_true, real_inner_self_eq_norm_sq] at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [one_pow] using h

theorem icosahedralLines_abs_inner {i j : Fin 6} (hij : i ≠ j) :
    |inner ℝ (icosahedralLines i) (icosahedralLines j)| = 1 / Real.sqrt 5 := by
  rw [ico_gram, ite_eq_right hij, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : ∀ i j : Fin 6, i ≠ j → |icoSign i j| = 1 := by decide
  norm_cast
  rw [hs i j hij]
  norm_num

/-- The signed Gram entries, in the literal coordinate order of the construction. -/
theorem icosahedralLines_gram :
    gram icosahedralLines =
      let c : ℝ := 1 / Real.sqrt 5
      !![1,-c,c,-c,c,-c;
         -c,1,c,-c,-c,c;
         c,c,1,-c,c,c;
         -c,-c,-c,1,c,c;
         c,-c,c,c,1,c;
         -c,c,c,c,c,1] := by
  ext i j
  simp only [gram, Matrix.gram_apply, ico_gram]
  fin_cases i <;> fin_cases j <;> norm_num [icoSign, div_eq_mul_inv]

theorem coherence_icosahedralLines : coherence icosahedralLines = 1 / Real.sqrt 5 :=
  coherence_eq_of_pairwise_abs_inner icosahedralLines
    (fun _ _ hij => icosahedralLines_abs_inner hij) (by decide : (0 : Fin 6) ≠ 1)

theorem icosahedralLines_isLinePacking : IsLinePacking icosahedralLines := by
  apply isLinePacking_of_coherence_lt_one icosahedralLines icosahedralLines_unit
  rw [coherence_icosahedralLines]
  apply (div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))).mpr
  norm_num [Real.lt_sqrt]

end LinePackings
