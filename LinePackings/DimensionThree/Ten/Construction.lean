module

public import LinePackings.DimensionThree.Ten.Rattler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Attainment throughout the closed ten-line family -/

public section

namespace LinePackings

theorem tenLines_unit (θ φ : ℝ) (i : Fin 10) : ‖tenLines θ φ i‖ = 1 := by
  cases i using Fin.lastCases with
  | last => simpa only [tenLines, Fin.snoc_last] using norm_polarVector θ φ
  | cast i => simpa only [tenLines, Fin.snoc_castSucc] using core10_unit i

theorem tenLines_abs_inner_le {θ φ : ℝ} (h : AdmissibleRattler θ φ)
    {i j : Fin 10} (hij : i ≠ j) :
    |inner ℝ (tenLines θ φ i) (tenLines θ φ j)| ≤ coherence10 := by
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact (hij rfl).elim
    | cast j =>
      rw [tenLines, Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm]
      exact admissibleRattler_core_inner_le h j
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      rw [tenLines, Fin.snoc_castSucc, Fin.snoc_last]
      exact admissibleRattler_core_inner_le h i
    | cast j =>
      rw [tenLines, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact core10_abs_inner_le (fun heq => hij (congrArg Fin.castSucc heq))

theorem coherence_tenLines {θ φ : ℝ} (h : AdmissibleRattler θ φ) :
    coherence (tenLines θ φ) = coherence10 := by
  have hc0 : 0 ≤ coherence10 := by linarith only [coherence10_bounds.1]
  apply le_antisymm
  · exact (coherence_le_iff _ hc0).mpr (fun _ _ hij => tenLines_abs_inner_le h hij)
  · have hpair := abs_inner_le_coherence (tenLines θ φ)
      (by decide : (0 : Fin 9).castSucc ≠ (1 : Fin 9).castSucc)
    rw [tenLines, Fin.snoc_castSucc, Fin.snoc_castSucc, core10_attaining_pair,
      abs_of_nonneg hc0] at hpair
    exact hpair

theorem tenLines_isLinePacking {θ φ : ℝ} (h : AdmissibleRattler θ φ) :
    IsLinePacking (tenLines θ φ) := by
  apply isLinePacking_of_coherence_lt_one _ (tenLines_unit θ φ)
  rw [coherence_tenLines h]
  linarith only [coherence10_bounds.2]

/-- The attainment clause of the ten-line theorem, with its closed domain. -/
theorem tenLines_attainment : ∀ θ φ : ℝ, AdmissibleRattler θ φ →
    IsLinePacking (tenLines θ φ) ∧ coherence (tenLines θ φ) = coherence10 := by
  intro θ φ h
  exact ⟨tenLines_isLinePacking h, coherence_tenLines h⟩

theorem admissibleRattler_pole {φ : ℝ} (hφ0 : 0 ≤ φ) (hφhi : φ ≤ Real.pi/6) :
    AdmissibleRattler 0 φ :=
  ⟨hφ0, hφhi, le_rfl, (rattlerBoundary_bounds hφ0 hφhi).1.le⟩

theorem coherence10_mem_spectrum : coherence10 ∈ coherenceSpectrum 3 10 := by
  have h := admissibleRattler_pole (φ := 0) le_rfl
    (by linarith only [Real.pi_pos])
  exact ⟨tenLines 0 0, tenLines_isLinePacking h, coherence_tenLines h⟩

/-- The pole is a genuine rattler: it has no contacts with the fixed core. -/
theorem pole_strict_core10 (φ : ℝ) (i : Fin 9) :
    |inner ℝ (core10 i) (polarVector 0 φ)| < coherence10 := by
  refine Fin.addCases (m := 6) (n := 3) ?_ ?_ i
  · intro k
    rw [core10_hexagon_polar_inner]
    simp only [Real.sin_zero, Real.cos_zero, mul_zero, zero_mul, zero_add, mul_one]
    rw [abs_of_nonneg (by linarith only [latitude10_bounds.1])]
    exact latitude10_bounds.2
  · intro k
    rw [core10_equator_polar_inner]
    simp only [Real.sin_zero, zero_mul, abs_zero]
    linarith only [coherence10_bounds.1]

end LinePackings
