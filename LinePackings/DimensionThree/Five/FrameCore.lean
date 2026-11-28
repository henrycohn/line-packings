module

public import LinePackings.DimensionThree.Five.FrameShape
public import LinePackings.Optimality.CohnWoo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Identification of a five-vector frame with the Cohn–Woo core. -/

@[expose] public section
namespace LinePackings

/-- The first five reference lines are four spatial cube diagonals and the
perpendicular coordinate axis. -/
noncomputable def cohnWooCore : Configuration 4 5 :=
  fun i => cohnWoo (Fin.castLE (by decide : 5 ≤ 11) i)

/-- Switching two of the four cube diagonals gives a regular tetrahedron. -/
theorem cohnWooCore_signed_gram (i j : Fin 5) :
    inner ℝ ((![1, -1, -1, 1, 1] : Fin 5 → ℝ) i • cohnWooCore i)
      ((![1, -1, -1, 1, 1] : Fin 5 → ℝ) j • cohnWooCore j) =
      if i = j then 1 else if i = 4 ∨ j = 4 then 0 else -1 / 3 := by
  have hq : ((Real.sqrt 3)⁻¹)^2 = (1 / 3 : ℝ) := by
    norm_num [inv_pow, Real.sq_sqrt]
  fin_cases i <;> fin_cases j <;>
    norm_num [cohnWooCore, cohnWoo, vector4, PiLp.inner_apply, Fin.sum_univ_succ,
      RCLike.inner_apply, -inner_self_eq_norm_sq_to_K] <;> nlinarith only [hq]

/-- The determined Gram complement identifies the core up to the exact ambient
isometry, permutation and signs used in `Congruent`. -/
theorem congruent_cohnWooCore_of_complement (X : Configuration 4 5)
    (hX : ∀ i, ‖X i‖ = 1) (a : Fin 5 → ℝ) (ha : ∀ i, 0 < a i)
    (z : Space 5) (hdiag : ∀ i, a i = 1 - (z i)^2)
    (hgram : ∀ i j, Real.sqrt (a i) * Real.sqrt (a j) * inner ℝ (X i) (X j) + z i * z j =
      if i = j then 1 else 0)
    (k : Fin 5) (hk : z k = 0) (hsq : ∀ i, i ≠ k → (z i)^2 = 1 / 4) :
    Congruent X cohnWooCore := by
  classical
  let e : Equiv.Perm (Fin 5) := Equiv.swap 4 k
  have he4 : e 4 = k := Equiv.swap_apply_left _ _
  have hene (i : Fin 5) (hi : i ≠ 4) : e i ≠ k := by
    intro h
    exact hi (e.injective (h.trans he4.symm))
  let ε : Fin 5 → ℝ := fun i => if z (e i) < 0 then -1 else 1
  let Z : Configuration 4 5 := fun i => ε i • X (e i)
  have hε (i : Fin 5) : ε i = 1 ∨ ε i = -1 := by
    dsimp only [ε]
    split <;> simp
  have hεz (i : Fin 5) : ε i * z (e i) = |z (e i)| := by
    by_cases hi : z (e i) < 0
    · simp only [ε, hi, ite_true, neg_one_mul, abs_of_neg hi]
    · simp only [ε, hi, ite_false, one_mul, abs_of_nonneg (le_of_not_gt hi)]
  have hz4 : |z (e 4)| = 0 := by rw [he4, hk, abs_zero]
  have hzi (i : Fin 5) (hi : i ≠ 4) : |z (e i)| = 1 / 2 := by
    have hs := hsq (e i) (hene i hi)
    have hh : |z (e i)|^2 = 1 / 4 := by simpa only [sq_abs] using hs
    nlinarith only [hh, abs_nonneg (z (e i))]
  have hai (i : Fin 5) (hi : i ≠ 4) : a (e i) = 3 / 4 := by
    rw [hdiag, hsq (e i) (hene i hi)]
    norm_num
  let τ : Fin 5 → ℝ := ![1, -1, -1, 1, 1]
  have hτ (i : Fin 5) : τ i = 1 ∨ τ i = -1 := by fin_cases i <;> norm_num [τ]
  have hG : ∀ i j, inner ℝ (Z i) (Z j) =
      inner ℝ (τ i • cohnWooCore i) (τ j • cohnWooCore j) := by
    intro i j
    rw [show inner ℝ (τ i • cohnWooCore i) (τ j • cohnWooCore j) =
      if i = j then 1 else if i = 4 ∨ j = 4 then 0 else -1 / 3 from
      cohnWooCore_signed_gram i j]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      rcases hε i with hi | hi <;>
        simp only [Z, hi, one_smul, neg_one_smul, inner_neg_left, inner_neg_right,
          neg_neg, real_inner_self_eq_norm_sq, hX, one_pow]
    · rw [ite_eq_right hij]
      have hg := hgram (e i) (e j)
      rw [ite_eq_right (e.injective.ne hij)] at hg
      have hscaled : Real.sqrt (a (e i)) * Real.sqrt (a (e j)) * inner ℝ (Z i) (Z j) +
          |z (e i)| * |z (e j)| = 0 := by
        rw [← hεz i, ← hεz j]
        simp only [Z, real_inner_smul_left, real_inner_smul_right]
        calc
          _ = (ε i * ε j) *
            (Real.sqrt (a (e i)) * Real.sqrt (a (e j)) * inner ℝ (X (e i)) (X (e j)) +
              z (e i) * z (e j)) := by ring
          _ = 0 := by rw [hg, mul_zero]
      have hn : Real.sqrt (a (e i)) * Real.sqrt (a (e j)) ≠ 0 :=
        mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (ha (e i))))
          (ne_of_gt (Real.sqrt_pos.mpr (ha (e j))))
      by_cases hi : i = 4
      · rw [ite_eq_left (Or.inl hi)]
        rw [hi, hz4, zero_mul, add_zero] at hscaled
        simpa only [hi] using
          (mul_eq_zero.mp hscaled).resolve_left (by simpa only [hi] using hn)
      · by_cases hj : j = 4
        · rw [ite_eq_left (Or.inr hj)]
          rw [hj, hz4, mul_zero, add_zero] at hscaled
          simpa only [hj] using
            (mul_eq_zero.mp hscaled).resolve_left (by simpa only [hj] using hn)
        · rw [ite_eq_right (not_or.mpr ⟨hi, hj⟩)]
          rw [hai i hi, hai j hj, Real.mul_self_sqrt (by norm_num),
            hzi i hi, hzi j hj] at hscaled
          linarith only [hscaled]
  exact ((congruent_reindex X e).trans
    (congruent_signs (X ∘ e) ε hε)).trans
    ((congruent_of_inner_eq Z (fun i => τ i • cohnWooCore i) hG).trans
      (congruent_signs cohnWooCore τ hτ).symm)

/-- Six unbiased outside lines force the five-line weighted core to be the
tetrahedron-plus-axis core of the Cohn–Woo configuration. -/
theorem weighted_frame_five_congruent_core (X : Configuration 4 5)
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1)
    (a : Fin 5 → ℝ) (ha : ∀ i, 0 < a i)
    (hframe : ∀ p q, ∑ i, a i * X i p * X i q = if p = q then 1 else 0)
    (Y : Configuration 4 6) (hY : IsLinePacking Y)
    (hunbiased : ∀ i j, |inner ℝ (X i) (Y j)| = 1 / 2) :
    Congruent X cohnWooCore := by
  obtain ⟨z, _, hdiag, hgram, k, hk, hsq⟩ :=
    weighted_frame_five_shape X hX hc a ha hframe Y hY hunbiased
  exact congruent_cohnWooCore_of_complement X hX a ha z hdiag hgram k hk hsq

end LinePackings
