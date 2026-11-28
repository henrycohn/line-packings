module

public import LinePackings.Geometry.Frames.OrthoplexBases
import LinePackings.DimensionThree.Four.Gram
import Mathlib.Tactic.NormNum

/-! Feasibility of the Cohn–Woo code and separation of the two eleven-line classes. -/

public section
namespace LinePackings

open FourGram

private theorem cohnWoo_self_inner (i : Fin 11) : inner ℝ (cohnWoo i) (cohnWoo i) = 1 := by
  have h : cohnWooEntry i i = 12 := by decide +revert +kernel
  rw [inner_cohnWoo, h]
  norm_num

theorem cohnWoo_unit (i : Fin 11) : ‖cohnWoo i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [real_inner_self_eq_norm_sq, one_pow] using cohnWoo_self_inner i

theorem cohnWoo_abs_inner_le {i j : Fin 11} (hij : i ≠ j) :
    |inner ℝ (cohnWoo i) (cohnWoo j)| ≤ (1 / 2 : ℝ) := by
  have h : ∀ i j, i ≠ j → |cohnWooEntry i j| ≤ 6 := by decide +kernel
  rw [inner_cohnWoo, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 12)]
  norm_num
  exact_mod_cast h i j hij

theorem coherence_cohnWoo : coherence cohnWoo = (1 / 2 : ℝ) := by
  apply le_antisymm ?_ (orthoplex_bound_four (le_refl 11) _ cohnWoo_unit)
  exact (coherence_le_iff _ (by norm_num)).mpr (fun _ _ hij => cohnWoo_abs_inner_le hij)

theorem cohnWoo_isLinePacking : IsLinePacking cohnWoo :=
  isLinePacking_of_coherence_lt_one _ cohnWoo_unit
    (by rw [coherence_cohnWoo]; norm_num)

/-- Every distinct pair in the 24-cell deletion has absolute inner product
zero or one half. -/
theorem cell24Deletion_abs_inner_cases {i j : Fin 11} (hij : i ≠ j) :
    |inner ℝ (cell24Deletion i) (cell24Deletion j)| = 0 ∨
      |inner ℝ (cell24Deletion i) (cell24Deletion j)| = (1 / 2 : ℝ) := by
  have h : ∀ i j, i ≠ j → |deletionEntry i j| = 0 ∨ |deletionEntry i j| = 6 := by decide +kernel
  rw [inner_cell24Deletion, abs_div, ← Int.cast_abs]
  rcases h i j hij with h | h <;> rw [h] <;> norm_num

private theorem cohnWoo_first_pair :
    |inner ℝ (cohnWoo 0) (cohnWoo 1)| = (1 / 3 : ℝ) := by
  rw [inner_cohnWoo, show cohnWooEntry 0 1 = 4 by decide +kernel]
  norm_num

/-- The two reference eleven-line codes are distinct congruence classes. -/
theorem not_congruent_cell24Deletion_cohnWoo : ¬Congruent cell24Deletion cohnWoo := by
  rintro ⟨U, e, ε, hε, hU⟩
  have he : |inner ℝ (cohnWoo 0) (cohnWoo 1)| =
      |inner ℝ (cell24Deletion (e 0)) (cell24Deletion (e 1))| := by
    rw [hU 0, hU 1, real_inner_smul_left, real_inner_smul_right, U.inner_map_map]
    rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;>
      simp only [h0, h1, one_mul, neg_mul, mul_neg, neg_neg, abs_neg]
  have hcases := cell24Deletion_abs_inner_cases
    (e.injective.ne (by decide : (0 : Fin 11) ≠ 1))
  rw [← he, cohnWoo_first_pair] at hcases
  norm_num at hcases

end LinePackings
