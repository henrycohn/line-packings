module

public import LinePackings.Constructions
import LinePackings.Congruence
import LinePackings.DimensionThree.Ten.Completeness
import LinePackings.DimensionThree.Ten.Construction
import LinePackings.DimensionThree.Ten.FamilyClassification

public section
namespace LinePackings

/-- The whole closed ten-line family and its exact congruence quotient. -/
theorem main3_ten :
    IsLeast (coherenceSpectrum 3 10) coherence10 ∧
    (∀ θ φ : ℝ, AdmissibleRattler θ φ →
      IsLinePacking (tenLines θ φ) ∧ coherence (tenLines θ φ) = coherence10) ∧
    (∀ X : Configuration 3 10, IsLinePacking X →
      (coherence X = coherence10 ↔
        ∃ θ φ : ℝ, AdmissibleRattler θ φ ∧ Congruent X (tenLines θ φ))) ∧
    (∀ θ φ θ' φ' : ℝ,
      AdmissibleRattler θ φ → AdmissibleRattler θ' φ' →
      (Congruent (tenLines θ φ) (tenLines θ' φ') ↔
        θ = θ' ∧ (θ = 0 ∨ φ = φ'))) := by
  have value {X : Configuration 3 10}
      (h : ∃ θ φ : ℝ, AdmissibleRattler θ φ ∧ Congruent X (tenLines θ φ)) :
      coherence X = coherence10 := by
    obtain ⟨θ, φ, hpar, hcongr⟩ := h
    exact hcongr.coherence_eq.trans (coherence_tenLines hpar)
  refine ⟨⟨coherence10_mem_spectrum, ?_⟩, tenLines_attainment, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    apply le_of_not_gt
    intro h
    exact h.ne (value (exists_admissible_of_coherence_le_ten X hX.1 h.le))
  · exact fun X hX => ⟨fun h => exists_admissible_of_coherence_le_ten X hX.1 h.le, value⟩
  · exact fun _ _ _ _ => tenLines_congruent_iff

end LinePackings
