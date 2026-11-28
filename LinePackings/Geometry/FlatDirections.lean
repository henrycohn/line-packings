module

public import LinePackings.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Flat directions in dimensions three and four, with literal coordinate checks. -/

public section
namespace LinePackings

/-- The four cube diagonals have the prescribed coordinate magnitudes. -/
theorem cubeDiagonals_abs_coordinate (i : Fin 4) (a : Fin 3) :
    |cubeDiagonals i a| = (Real.sqrt 3)⁻¹ := by
  fin_cases i <;> fin_cases a <;>
    simp [cubeDiagonals, vector3, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 3)]

/-- The four cube diagonals exhaust the unoriented flat directions in R³. -/
theorem flat_three_eq_cube (v : Space 3)
    (h : ∀ a, |v a| = (Real.sqrt 3)⁻¹) :
    ∃ i : Fin 4, v = cubeDiagonals i ∨ v = -cubeDiagonals i := by
  have hq : (0 : ℝ) ≤ (Real.sqrt 3)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 3)
  rcases (abs_eq hq).mp (h 0) with h0 | h0 <;>
    rcases (abs_eq hq).mp (h 1) with h1 | h1 <;>
    rcases (abs_eq hq).mp (h 2) with h2 | h2
  · refine ⟨0, Or.inl ?_⟩
    ext a
    fin_cases a <;> simp_all [cubeDiagonals, vector3]
  · refine ⟨1, Or.inl ?_⟩
    ext a
    fin_cases a <;> simp_all [cubeDiagonals, vector3]
  · refine ⟨2, Or.inl ?_⟩
    ext a
    fin_cases a <;> simp_all [cubeDiagonals, vector3]
  · refine ⟨3, Or.inl ?_⟩
    ext a
    fin_cases a <;> simp_all [cubeDiagonals, vector3]
  · refine ⟨3, Or.inr ?_⟩
    ext a
    fin_cases a <;> simp_all [cubeDiagonals, vector3]
  · refine ⟨2, Or.inr ?_⟩
    ext a
    fin_cases a <;> simp_all [cubeDiagonals, vector3]
  · refine ⟨1, Or.inr ?_⟩
    ext a
    fin_cases a <;> simp_all [cubeDiagonals, vector3]
  · refine ⟨0, Or.inr ?_⟩
    ext a
    fin_cases a <;> simp_all [cubeDiagonals, vector3]

/-- The eight flat four-dimensional directions have coordinate magnitudes one half. -/
theorem flatLines4_abs_coordinate (i : Fin 8) (a : Fin 4) : |flatLines4 i a| = (1 / 2 : ℝ) := by
  fin_cases i <;> fin_cases a <;> norm_num [flatLines4, vector4]

/-- The eight listed directions exhaust the unoriented flat directions in R⁴. -/
theorem flat_four_eq_flatLines (v : Space 4) (h : ∀ a, |v a| = (1 / 2 : ℝ)) :
    ∃ i : Fin 8, v = flatLines4 i ∨ v = -flatLines4 i := by
  have hq : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rcases (abs_eq hq).mp (h 0) with h0 | h0 <;>
    rcases (abs_eq hq).mp (h 1) with h1 | h1 <;>
    rcases (abs_eq hq).mp (h 2) with h2 | h2 <;>
    rcases (abs_eq hq).mp (h 3) with h3 | h3
  · refine ⟨0, Or.inl ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨1, Or.inl ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨2, Or.inl ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨3, Or.inl ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨4, Or.inl ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨5, Or.inl ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨6, Or.inl ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨7, Or.inl ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨7, Or.inr ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨6, Or.inr ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨5, Or.inr ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨4, Or.inr ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨3, Or.inr ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨2, Or.inr ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨1, Or.inr ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]
  · refine ⟨0, Or.inr ?_⟩
    ext a
    fin_cases a <;> simp_all [flatLines4, vector4]

theorem flatLines4_unit (i : Fin 8) : ‖flatLines4 i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> norm_num [flatLines4, vector4, Fin.sum_univ_succ]

/-- Distinct flat four-dimensional lines have coherence at most one half. -/
theorem flatLines4_abs_inner_le {i j : Fin 8} (hij : i ≠ j) :
    |inner ℝ (flatLines4 i) (flatLines4 j)| ≤ (1 / 2 : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [flatLines4, vector4, PiLp.inner_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, Fin.sum_univ_succ] at *

end LinePackings
