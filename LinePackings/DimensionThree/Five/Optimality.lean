module

public import LinePackings.DimensionThree.Five.GraphReduction
public import LinePackings.DimensionThree.Five.Isolation
public import LinePackings.Geometry.GeometricSelection

/-!
# Optimality and full classification for five lines in three dimensions

The compact selector produces strict contact stars outside the reference
class. The ordinary signed-graph census resolves every such configuration.
The isolation proof supplies the required relative openness, so no geometric
coverage or isolation premise remains in the final theorem.
-/

public section

namespace LinePackings

theorem congruent_fiveLines_of_coherence_le {X : Configuration 3 5}
    (hunit : ∀ i, ‖X i‖ = 1) (hbound : coherence X ≤ 1 / Real.sqrt 5) :
    Congruent X fiveLines := by
  by_contra hnot
  have hcap : (1 : ℝ) / Real.sqrt 5 < 1 := by
    apply (div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))).mpr
    norm_num [Real.lt_sqrt]
  obtain ⟨Y, hY, hYbound, hYnot, _, hYstar, _⟩ :=
    exists_strict_contact_configuration (by decide : 3 < 5) hcap
      {Z : Configuration 3 5 | Congruent Z fiveLines}
      (isCompact_congruent fiveLines fiveLines_unit) isOpen_competitive_congruent_fiveLines
      ⟨X, ⟨hunit, hbound⟩, hnot⟩
  have hstars : StrictContactStars Y := by
    intro i hne u hu hperp
    obtain ⟨j, hj⟩ := hne
    have hcontact := mem_contactNeighbors.mp hj
    obtain ⟨k, hki, hkc, hkpos⟩ := hYstar i ⟨j, hcontact⟩ u hu hperp
    exact ⟨k, mem_contactNeighbors.mpr ⟨hki, hkc⟩, hkpos⟩
  exact hYnot (resolve_five_strict_stars hY.1 hYbound hstars).2

theorem five_coherence_lower_bound_exact (X : Configuration 3 5) (hunit : ∀ i, ‖X i‖ = 1) :
    1 / Real.sqrt 5 ≤ coherence X := by
  by_contra! hlt
  have hclass := congruent_fiveLines_of_coherence_le hunit hlt.le
  have heq := hclass.coherence_eq.trans coherence_fiveLines
  exact (ne_of_lt hlt) heq

/-- Optimality, explicit attainment, and the unique congruence class for five lines. -/
theorem optimality_classification_five :
    IsLeast (coherenceSpectrum 3 5) (1/Real.sqrt 5) ∧
    IsLinePacking fiveLines ∧ coherence fiveLines = 1/Real.sqrt 5 ∧
    ∀ X : Configuration 3 5, IsLinePacking X →
      (coherence X = 1/Real.sqrt 5 ↔ Congruent X fiveLines) := by
  refine ⟨⟨⟨fiveLines, fiveLines_isLinePacking, coherence_fiveLines⟩, ?_⟩,
    fiveLines_isLinePacking, coherence_fiveLines, ?_⟩
  · rintro c ⟨X, hX, rfl⟩
    exact five_coherence_lower_bound_exact X hX.1
  · intro X hX
    exact ⟨fun h => congruent_fiveLines_of_coherence_le hX.1 h.le,
      fun h => h.coherence_eq.trans coherence_fiveLines⟩

end LinePackings
