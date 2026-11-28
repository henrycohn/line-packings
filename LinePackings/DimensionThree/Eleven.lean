module

public import LinePackings.Constructions
import LinePackings.Arithmetic.AlgebraicParameters
import LinePackings.Congruence
import LinePackings.DimensionThree.Eleven.Completeness
import LinePackings.DimensionThree.Eleven.Construction

public section
namespace LinePackings

/-- The pole and two staggered pentagons. -/
theorem main3_eleven :
    (∃! c : ℝ, IsRoot11 c) ∧
    ∀ c : ℝ, IsRoot11 c →
      IsLeast (coherenceSpectrum 3 11) c ∧
      IsLinePacking (elevenLines c) ∧ coherence (elevenLines c) = c ∧
      ∀ X : Configuration 3 11, IsLinePacking X →
        (coherence X = c ↔ Congruent X (elevenLines c)) := by
  refine ⟨existsUnique_root11, fun c hc => ?_⟩
  obtain ⟨hA, hcoh⟩ := elevenLines_attainment hc
  refine ⟨⟨⟨elevenLines c, hA, hcoh⟩, ?_⟩, hA, hcoh, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    apply le_of_not_gt
    intro h
    exact h.ne ((congruent_elevenLines_of_coherence_le hc X hX.1 h.le).coherence_eq.trans hcoh)
  · intro X hX
    exact ⟨fun h => congruent_elevenLines_of_coherence_le hc X hX.1 h.le,
      fun h => h.coherence_eq.trans hcoh⟩

end LinePackings
