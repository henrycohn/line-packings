module

public import LinePackings.Constructions
import LinePackings.Congruence
import LinePackings.DimensionThree.Eight.CatalogueExclusions
import LinePackings.DimensionThree.Eight.Construction
import LinePackings.Geometry.Gram.GramCongruence

public section
namespace LinePackings

/-- The isolated polynomial value and the eight-line Gram class. -/
theorem main3_eight :
    (∃! c : ℝ, IsRoot8 c) ∧
    ∀ c : ℝ, IsRoot8 c →
      IsLeast (coherenceSpectrum 3 8) c ∧
      ∃ A : Configuration 3 8,
        IsLinePacking A ∧ gram A = gram8 c ∧ coherence A = c ∧
        ∀ X : Configuration 3 8, IsLinePacking X →
          (coherence X = c ↔ Congruent X A) := by
  refine ⟨existsUnique_root8, fun c hc => ?_⟩
  obtain ⟨A, hA, hGram, hcoh⟩ := exists_eightLines hc
  have congr (X : Configuration 3 8) (hX : IsLinePacking X) (h : coherence X ≤ c) :
      Congruent X A := by
    apply (gramMatches_gram_iff_congruent X A).mp
    rw [hGram]
    exact gramMatches_gram8_of_coherence_le hc X hX.1 h
  refine ⟨⟨⟨A, hA, hcoh⟩, ?_⟩, A, hA, hGram, hcoh, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    apply le_of_not_gt
    intro h
    exact h.ne ((congr X hX h.le).coherence_eq.trans hcoh)
  · intro X hX
    exact ⟨fun h => congr X hX h.le, fun h => h.coherence_eq.trans hcoh⟩

end LinePackings
