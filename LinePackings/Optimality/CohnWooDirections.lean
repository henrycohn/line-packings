module

public import LinePackings.DimensionThree.Five.FrameCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exhaustion of the six directions unbiased to the Cohn–Woo core. -/

public section
namespace LinePackings

private theorem core_inner_formula (v : Space 4) (i : Fin 5) :
    inner ℝ (cohnWooCore i) v =
      ![(Real.sqrt 3)⁻¹ * (v 0 + v 1 + v 2),
        (Real.sqrt 3)⁻¹ * (v 0 + v 1 - v 2),
        (Real.sqrt 3)⁻¹ * (v 0 - v 1 + v 2),
        (Real.sqrt 3)⁻¹ * (v 0 - v 1 - v 2), v 3] i := by
  fin_cases i <;> norm_num [cohnWooCore, cohnWoo, vector4, PiLp.inner_apply,
    RCLike.inner_apply, Fin.sum_univ_succ] <;> ring

private theorem sqrt_scaled_half_sign (s : ℝ)
    (h : |(Real.sqrt 3)⁻¹ * s| = 1 / 2) :
    s = Real.sqrt 3 / 2 ∨ s = -(Real.sqrt 3 / 2) := by
  have hs : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp h with h | h
  · left
    have hh := congrArg (fun t => Real.sqrt 3 * t) h
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul] at hh
    linarith only [hh]
  · right
    have hh := congrArg (fun t => Real.sqrt 3 * t) h
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul] at hh
    linarith only [hh]

/-- The five absolute inner-product equations have exactly the six listed
unoriented solutions. A separate norm or spanning hypothesis is unnecessary. -/
theorem unbiased_cohnWooCore_eq (v : Space 4)
    (h : ∀ i, |inner ℝ (cohnWooCore i) v| = 1 / 2) :
    ∃ j : Fin 11, 5 ≤ j.val ∧ (v = cohnWoo j ∨ v = -cohnWoo j) := by
  have h0 := sqrt_scaled_half_sign (v 0 + v 1 + v 2)
    (by simpa [core_inner_formula] using h 0)
  have h1 := sqrt_scaled_half_sign (v 0 + v 1 - v 2)
    (by simpa [core_inner_formula] using h 1)
  have h2 := sqrt_scaled_half_sign (v 0 - v 1 + v 2)
    (by simpa [core_inner_formula] using h 2)
  have h3 := sqrt_scaled_half_sign (v 0 - v 1 - v 2)
    (by simpa [core_inner_formula] using h 3)
  have h4 : v 3 = 1 / 2 ∨ v 3 = -(1 / 2) :=
    (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      (by simpa [core_inner_formula] using h 4)
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · rcases h4 with h4 | h4
    · refine ⟨5, by decide, Or.inl ?_⟩
      ext i
      fin_cases i <;> norm_num [cohnWoo, vector4, PiLp.neg_apply] <;>
        linarith only [h0, h1, h2, h3, h4]
    · refine ⟨6, by decide, Or.inr ?_⟩
      ext i
      fin_cases i <;> norm_num [cohnWoo, vector4, PiLp.neg_apply] <;>
        linarith only [h0, h1, h2, h3, h4]
  · exfalso
    linarith only [h0, h1, h2, h3, hs]
  · exfalso
    linarith only [h0, h1, h2, h3, hs]
  · rcases h4 with h4 | h4
    · refine ⟨7, by decide, Or.inl ?_⟩
      ext i
      fin_cases i <;> norm_num [cohnWoo, vector4, PiLp.neg_apply] <;>
        linarith only [h0, h1, h2, h3, h4]
    · refine ⟨8, by decide, Or.inr ?_⟩
      ext i
      fin_cases i <;> norm_num [cohnWoo, vector4, PiLp.neg_apply] <;>
        linarith only [h0, h1, h2, h3, h4]
  · exfalso
    linarith only [h0, h1, h2, h3, hs]
  · rcases h4 with h4 | h4
    · refine ⟨9, by decide, Or.inl ?_⟩
      ext i
      fin_cases i <;> norm_num [cohnWoo, vector4, PiLp.neg_apply] <;>
        linarith only [h0, h1, h2, h3, h4]
    · refine ⟨10, by decide, Or.inr ?_⟩
      ext i
      fin_cases i <;> norm_num [cohnWoo, vector4, PiLp.neg_apply] <;>
        linarith only [h0, h1, h2, h3, h4]
  · exfalso
    linarith only [h0, h1, h2, h3, hs]
  · exfalso
    linarith only [h0, h1, h2, h3, hs]
  · exfalso
    linarith only [h0, h1, h2, h3, hs]
  · exfalso
    linarith only [h0, h1, h2, h3, hs]
  · rcases h4 with h4 | h4
    · refine ⟨10, by decide, Or.inl ?_⟩
      ext i
      fin_cases i <;> norm_num [cohnWoo, vector4, PiLp.neg_apply] <;>
        linarith only [h0, h1, h2, h3, h4]
    · refine ⟨9, by decide, Or.inr ?_⟩
      ext i
      fin_cases i <;> norm_num [cohnWoo, vector4, PiLp.neg_apply] <;>
        linarith only [h0, h1, h2, h3, h4]
  · exfalso
    linarith only [h0, h1, h2, h3, hs]
  · rcases h4 with h4 | h4
    · refine ⟨8, by decide, Or.inl ?_⟩
      ext i
      fin_cases i <;> norm_num [cohnWoo, vector4, PiLp.neg_apply] <;>
        linarith only [h0, h1, h2, h3, h4]
    · refine ⟨7, by decide, Or.inr ?_⟩
      ext i
      fin_cases i <;> norm_num [cohnWoo, vector4, PiLp.neg_apply] <;>
        linarith only [h0, h1, h2, h3, h4]
  · exfalso
    linarith only [h0, h1, h2, h3, hs]
  · exfalso
    linarith only [h0, h1, h2, h3, hs]
  · rcases h4 with h4 | h4
    · refine ⟨6, by decide, Or.inl ?_⟩
      ext i
      fin_cases i <;> norm_num [cohnWoo, vector4, PiLp.neg_apply] <;>
        linarith only [h0, h1, h2, h3, h4]
    · refine ⟨5, by decide, Or.inr ?_⟩
      ext i
      fin_cases i <;> norm_num [cohnWoo, vector4, PiLp.neg_apply] <;>
        linarith only [h0, h1, h2, h3, h4]

end LinePackings
