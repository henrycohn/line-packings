module

public import LinePackings.DimensionThree.Six.Icosahedron
public import LinePackings.Congruence
public import LinePackings.Geometry.Frames.TightFrame
import LinePackings.DimensionThree.Six.SignPatterns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Optimality and classification of six lines in three dimensions -/

public section

namespace LinePackings

private def cycleGram (c : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => (if i = j then 1 else 0) + c * (sixCycleSigns i j : ℝ)

private theorem normalized_six_gram (c : ℝ) (hc : 0 < c)
    (H : Matrix (Fin 6) (Fin 6) ℝ)
    (hsymm : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 1)
    (hrow : ∀ j, j ≠ 0 → H 0 j = c)
    (habs : ∀ i j, i ≠ j → |H i j| = c) (hsq : H * H = (2 : ℝ) • H) :
    ∃ e : Equiv.Perm (Fin 6), ∀ i j, H (e i) (e j) = cycleGram c i j := by
  classical
  let b : Fin 10 → Bool :=
    ![decide (H 1 2 = c), decide (H 1 3 = c), decide (H 1 4 = c),
      decide (H 1 5 = c), decide (H 2 3 = c), decide (H 2 4 = c),
      decide (H 2 5 = c), decide (H 3 4 = c), decide (H 3 5 = c),
      decide (H 4 5 = c)]
  have hoff (i j : Fin 6) (hij : i ≠ j) :
      H i j = c * ((if decide (H i j = c) then (1 : ℤ) else -1) : ℝ) := by
    by_cases h : H i j = c
    · simp [h]
    · have hn := ((abs_eq hc.le).mp (habs i j hij)).resolve_left h
      simpa only [h, decide_false, Bool.false_eq_true, ite_false,
        Int.cast_one, mul_neg, mul_one] using hn
  have hH (i j : Fin 6) : H i j =
      (if i = j then 1 else 0) + c * (sixSignMatrix b i j : ℝ) := by
    fin_cases i <;> fin_cases j <;>
      norm_num [sixSignMatrix, b, hdiag, hrow,
        hsymm 1 0, hsymm 2 0, hsymm 3 0, hsymm 4 0, hsymm 5 0,
        hsymm 2 1, hsymm 3 1, hsymm 4 1, hsymm 5 1, hsymm 3 2,
        hsymm 4 2, hsymm 5 2, hsymm 4 3, hsymm 5 3, hsymm 5 4]
    all_goals first
      | simpa using hoff 1 2 (by decide)
      | simpa using hoff 1 3 (by decide)
      | simpa using hoff 1 4 (by decide)
      | simpa using hoff 1 5 (by decide)
      | simpa using hoff 2 3 (by decide)
      | simpa using hoff 2 4 (by decide)
      | simpa using hoff 2 5 (by decide)
      | simpa using hoff 3 4 (by decide)
      | simpa using hoff 3 5 (by decide)
      | simpa using hoff 4 5 (by decide)
  have hrows (i : Fin 5) : ∑ j : Fin 5, sixSignMatrix b i.succ j.succ = 0 := by
    have hi := congrFun (congrFun hsq 0) i.succ
    have hz : ((∑ j : Fin 5, sixSignMatrix b i.succ j.succ : ℤ) : ℝ) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hc))
      fin_cases i <;>
        norm_num [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_succ,
          hH, sixSignMatrix] at hi ⊢ <;>
        split_ifs at hi ⊢ <;> norm_num at hi ⊢ <;>
        nlinarith only [hi]
    exact_mod_cast hz
  obtain ⟨e, he⟩ := sixSignMatrix_equiv_cycle b hrows
  refine ⟨e, ?_⟩
  intro i j
  rw [hH, he]
  simp only [cycleGram, e.injective.eq_iff]

private theorem six_congruent_normal_form (X : Configuration 3 6)
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X = 1 / Real.sqrt 5) :
    ∃ Z : Configuration 3 6, Congruent X Z ∧
      ∀ i j, inner ℝ (Z i) (Z j) = cycleGram (1 / Real.sqrt 5) i j := by
  classical
  have hpos : (0 : ℝ) < 1 / Real.sqrt 5 := by positivity
  have hcsq : ((1 : ℝ) / Real.sqrt 5)^2 = 1/5 := by
    norm_num [div_pow, Real.sq_sqrt]
  have heq : (6 : ℝ)^2 = 3 * (6 + 6 * (6-1) * coherence X^2) := by
    rw [hc, hcsq]
    norm_num
  have hequi := ((welch_bound_eq_iff (by decide : 0 < 3) X hX).mp heq).2
  let ε : Fin 6 → ℝ := fun i =>
    if i = 0 then 1 else if inner ℝ (X 0) (X i) = 1 / Real.sqrt 5 then 1 else -1
  have hε (i : Fin 6) : ε i = 1 ∨ ε i = -1 := by
    dsimp only [ε]
    split_ifs <;> simp
  let Y : Configuration 3 6 := fun i => ε i • X i
  have hXY : Congruent X Y := congruent_signs X ε hε
  have hY (i : Fin 6) : ‖Y i‖ = 1 := by
    rcases hε i with hi | hi <;> simp only [Y, hi, one_smul, neg_one_smul, norm_neg, hX]
  have hcY : coherence Y = 1 / Real.sqrt 5 := hXY.coherence_eq.symm.trans hc
  have heqY : (6 : ℝ)^2 = 3 * (6 + 6 * (6-1) * coherence Y^2) := by
    rw [hcY, hcsq]
    norm_num
  have hrow (j : Fin 6) (hj : j ≠ 0) : inner ℝ (Y 0) (Y j) = 1 / Real.sqrt 5 := by
    have h := hequi 0 j (Ne.symm hj)
    rw [hc] at h
    by_cases hp : inner ℝ (X 0) (X j) = 1 / Real.sqrt 5
    · simp [Y, ε, hj, hp]
    · have hn := ((abs_eq hpos.le).mp h).resolve_left hp
      have hy0 : Y 0 = X 0 := by simp [Y, ε]
      have hyj : Y j = -(X j) := by
        simp only [Y, ε, ite_eq_right hj, ite_eq_right hp, neg_one_smul]
      rw [hy0, hyj, inner_neg_right, hn, neg_neg]
  have habs := ((welch_bound_eq_iff (by decide : 0 < 3) Y hY).mp heqY).2
  have hsq := gram_mul_gram_of_welch_equality (by decide : 0 < 3) Y hY heqY
  norm_num at hsq
  obtain ⟨e, he⟩ := normalized_six_gram (1 / Real.sqrt 5) hpos (Matrix.gram ℝ Y)
    (fun i j => by simpa only [Matrix.gram_apply] using real_inner_comm (Y j) (Y i))
    (fun i => by simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq, hY, one_pow])
    (fun j hj => by simpa only [Matrix.gram_apply] using hrow j hj)
    (fun i j hij => by simpa only [Matrix.gram_apply, hcY] using habs i j hij) hsq
  refine ⟨Y ∘ e, hXY.trans (congruent_reindex Y e), ?_⟩
  intro i j
  simpa only [Function.comp_apply, Matrix.gram_apply] using he i j

theorem congruent_icosahedralLines_of_coherence_eq {X : Configuration 3 6}
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X = 1 / Real.sqrt 5) :
    Congruent X icosahedralLines := by
  obtain ⟨Z, hXZ, hZ⟩ := six_congruent_normal_form X hX hc
  obtain ⟨W, hIW, hW⟩ := six_congruent_normal_form icosahedralLines
    icosahedralLines_unit coherence_icosahedralLines
  have hZW := congruent_of_inner_eq Z W (fun i j => (hZ i j).trans (hW i j).symm)
  exact hXZ.trans (hZW.trans hIW.symm)

theorem optimality_classification_six :
    IsLeast (coherenceSpectrum 3 6) (1/Real.sqrt 5) ∧
    IsLinePacking icosahedralLines ∧ coherence icosahedralLines = 1/Real.sqrt 5 ∧
    ∀ X : Configuration 3 6, IsLinePacking X →
      (coherence X = 1/Real.sqrt 5 ↔ Congruent X icosahedralLines) := by
  refine ⟨⟨⟨icosahedralLines, icosahedralLines_isLinePacking, coherence_icosahedralLines⟩,
    ?_⟩, icosahedralLines_isLinePacking, coherence_icosahedralLines, ?_⟩
  · rintro c ⟨X, hX, rfl⟩
    exact six_coherence_lower_bound X hX.1
  · intro X hX
    exact ⟨congruent_icosahedralLines_of_coherence_eq hX.1,
      fun h => h.coherence_eq.trans coherence_icosahedralLines⟩

end LinePackings
