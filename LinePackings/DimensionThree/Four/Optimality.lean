module

public import LinePackings.Constructions
public import LinePackings.Congruence
public import LinePackings.Geometry.Frames.TightFrame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four lines in three dimensions

Equality in the Welch bound gives equiangularity and `G² = (4/3)G`.
After switching the first row to negative entries, three linear equations
determine the entire Gram matrix. Explicit cube coordinates realize it.
-/

public section

namespace LinePackings

private theorem inner_vector3 (a b c d e f : ℝ) :
    inner ℝ (vector3 a b c) (vector3 d e f) = a*d+b*e+c*f := by
  simp [vector3, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  ring

private def cubeSign : Fin 4 → ℝ := ![1, -1, -1, 1]

private theorem cubeSign_cases (i : Fin 4) : cubeSign i = 1 ∨ cubeSign i = -1 := by
  fin_cases i <;> norm_num [cubeSign]

private theorem cube_signed_gram (i j : Fin 4) :
    inner ℝ (cubeSign i • cubeDiagonals i) (cubeSign j • cubeDiagonals j) =
      if i = j then 1 else -(1/3 : ℝ) := by
  have hs : ((Real.sqrt 3)⁻¹) ^ 2 = (1/3 : ℝ) := by
    norm_num [inv_pow, Real.sq_sqrt]
  fin_cases i <;> fin_cases j <;>
    norm_num [cubeSign, cubeDiagonals, real_inner_smul_left,
      real_inner_smul_right, inner_vector3, -inner_self_eq_norm_sq_to_K] <;>
    nlinarith only [hs]

theorem cubeDiagonals_unit (i : Fin 4) : ‖cubeDiagonals i‖ = 1 := by
  have hs : ‖cubeDiagonals i‖ ^ 2 = 1 := by
    have h := cube_signed_gram i i
    rcases cubeSign_cases i with hi | hi <;>
      simpa only [hi, one_smul, neg_one_smul, inner_neg_left, inner_neg_right,
        neg_neg, ite_true, real_inner_self_eq_norm_sq] using h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [one_pow] using hs

theorem cubeDiagonals_abs_inner {i j : Fin 4} (hij : i ≠ j) :
    |inner ℝ (cubeDiagonals i) (cubeDiagonals j)| = (1/3 : ℝ) := by
  have h := cube_signed_gram i j
  rw [ite_eq_right hij, real_inner_smul_left, real_inner_smul_right] at h
  rcases cubeSign_cases i with hi | hi <;> rcases cubeSign_cases j with hj | hj <;>
    simpa [hi, hj] using congrArg abs h

theorem coherence_cubeDiagonals : coherence cubeDiagonals = (1/3 : ℝ) :=
  coherence_eq_of_pairwise_abs_inner cubeDiagonals
    (fun _ _ hij => cubeDiagonals_abs_inner hij) (by decide : (0 : Fin 4) ≠ 1)

theorem cubeDiagonals_isLinePacking : IsLinePacking cubeDiagonals :=
  isLinePacking_of_coherence_lt_one cubeDiagonals cubeDiagonals_unit
    (by rw [coherence_cubeDiagonals]; norm_num)

/-- Three first-row equations determine the other three off-diagonal entries. -/
private theorem normalized_four_gram (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hsymm : ∀ i j, G i j = G j i) (hdiag : ∀ i, G i i = 1)
    (hrow : ∀ j, j ≠ 0 → G 0 j = -(1/3 : ℝ))
    (hsq : G * G = (4/3 : ℝ) • G) :
    ∀ i j, G i j = if i = j then 1 else -(1/3 : ℝ) := by
  have h1 := congrFun (congrFun hsq 0) 1
  have h2 := congrFun (congrFun hsq 0) 2
  have h3 := congrFun (congrFun hsq 0) 3
  norm_num [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_succ, hdiag,
    hrow, hsymm 2 1, hsymm 3 1, hsymm 3 2] at h1 h2 h3
  have h12 : G 1 2 = -(1/3 : ℝ) := by linarith only [h1, h2, h3]
  have h13 : G 1 3 = -(1/3 : ℝ) := by linarith only [h1, h2, h3]
  have h23 : G 2 3 = -(1/3 : ℝ) := by linarith only [h1, h2, h3]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hdiag, hrow, h12, h13, h23, hsymm 1 0, hsymm 2 0,
      hsymm 3 0, hsymm 2 1, hsymm 3 1, hsymm 3 2]

/-- Every four-line Welch equality case is congruent to the cube diagonals. -/
theorem congruent_cubeDiagonals_of_coherence_eq {X : Configuration 3 4}
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X = (1/3 : ℝ)) :
    Congruent X cubeDiagonals := by
  classical
  have heq : (4 : ℝ)^2 = 3 * (4 + 4 * (4-1) * coherence X^2) := by
    rw [hc]
    norm_num
  have hequi := ((welch_bound_eq_iff (by decide : 0 < 3) X hX).mp heq).2
  let ε : Fin 4 → ℝ := fun i =>
    if i = 0 then 1 else if inner ℝ (X 0) (X i) = 1/3 then -1 else 1
  have hε (i : Fin 4) : ε i = 1 ∨ ε i = -1 := by
    dsimp only [ε]
    split_ifs <;> simp
  let Z : Configuration 3 4 := fun i => ε i • X i
  have hXZ : Congruent X Z := congruent_signs X ε hε
  have hZ (i : Fin 4) : ‖Z i‖ = 1 := by
    rcases hε i with hi | hi <;> simp only [Z, hi, one_smul, neg_one_smul, norm_neg, hX]
  have hcZ : coherence Z = (1/3 : ℝ) := hXZ.coherence_eq.symm.trans hc
  have heqZ : (4 : ℝ)^2 = 3 * (4 + 4 * (4-1) * coherence Z^2) := by
    rw [hcZ]
    norm_num
  have hrow (j : Fin 4) (hj : j ≠ 0) : inner ℝ (Z 0) (Z j) = -(1/3 : ℝ) := by
    have h := hequi 0 j (Ne.symm hj)
    rw [hc] at h
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1/3)).mp h with hp | hn
    · simp [Z, ε, hj, hp]
    · norm_num [Z, ε, hj, hn]
  have hregular := normalized_four_gram (Matrix.gram ℝ Z)
    (fun i j => by simpa only [Matrix.gram_apply] using real_inner_comm (Z j) (Z i))
    (fun i => by
      simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq, hZ, one_pow])
    (fun j hj => by simpa only [Matrix.gram_apply] using hrow j hj)
    (gram_mul_gram_of_welch_equality (by decide : 0 < 3) Z hZ heqZ)
  have hZW : Congruent Z (fun i => cubeSign i • cubeDiagonals i) := by
    apply congruent_of_inner_eq
    intro i j
    simpa only [Matrix.gram_apply] using (hregular i j).trans (cube_signed_gram i j).symm
  exact hXZ.trans (hZW.trans (congruent_signs cubeDiagonals cubeSign cubeSign_cases).symm)

/-- Optimality, explicit attainment, and complete classification for four lines. -/
theorem optimality_classification_four :
    IsLeast (coherenceSpectrum 3 4) (1/3) ∧
    IsLinePacking cubeDiagonals ∧ coherence cubeDiagonals = 1/3 ∧
    ∀ X : Configuration 3 4, IsLinePacking X →
      (coherence X = 1/3 ↔ Congruent X cubeDiagonals) := by
  refine ⟨⟨⟨cubeDiagonals, cubeDiagonals_isLinePacking, coherence_cubeDiagonals⟩, ?_⟩,
    cubeDiagonals_isLinePacking, coherence_cubeDiagonals, ?_⟩
  · rintro c ⟨X, hX, rfl⟩
    exact four_coherence_lower_bound X hX.1
  · intro X hX
    exact ⟨congruent_cubeDiagonals_of_coherence_eq hX.1,
      fun h => h.coherence_eq.trans coherence_cubeDiagonals⟩

end LinePackings
