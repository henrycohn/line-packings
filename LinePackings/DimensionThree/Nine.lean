module

public import LinePackings.Constructions
import LinePackings.DimensionThree.Nine.Completeness
import LinePackings.DimensionThree.Nine.Construction
import LinePackings.Congruence
import LinePackings.Geometry.Gram.GramCongruence

public section
namespace LinePackings

/-- Both distinct nine-line classes are realized, optimal, and exhaustive. -/
theorem main3_nine :
    (∃! c : ℝ, IsRoot9 c) ∧
    ∀ c : ℝ, IsRoot9 c →
      IsLeast (coherenceSpectrum 3 9) c ∧
      ∃ A B : Configuration 3 9,
        IsLinePacking A ∧ IsLinePacking B ∧
        gram A = gram9a c ∧ gram B = gram9b c ∧
        coherence A = c ∧ coherence B = c ∧ ¬Congruent A B ∧
        ∀ X : Configuration 3 9, IsLinePacking X →
          (coherence X = c ↔ Congruent X A ∨ Congruent X B) :=
by
  refine ⟨existsUnique_root9, fun c hc => ?_⟩
  obtain ⟨A, hA, hGA, hAcoh⟩ := exists_nineLinesA hc
  obtain ⟨B, hB, hGB, hBcoh⟩ := exists_nineLinesB hc
  have match_competitive (X : Configuration 3 9) (hX : IsLinePacking X) (h : coherence X ≤ c) :
      Congruent X A ∨ Congruent X B := by
    rcases gramMatches_nine_of_coherence_le hc X hX.1 h with ha | hb
    · exact Or.inl ((gramMatches_gram_iff_congruent X A).mp (hGA ▸ ha))
    · exact Or.inr ((gramMatches_gram_iff_congruent X B).mp (hGB ▸ hb))
  have value_of_match (X : Configuration 3 9) (h : Congruent X A ∨ Congruent X B) : coherence X = c :=
    h.elim (fun ha => ha.coherence_eq.trans hAcoh) (fun hb => hb.coherence_eq.trans hBcoh)
  refine ⟨⟨⟨A, hA, hAcoh⟩, ?_⟩, A, B, hA, hB, hGA, hGB, hAcoh, hBcoh,
    not_congruent_nine_grams hc hGA hGB, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    by_contra! h
    exact h.ne (value_of_match X (match_competitive X hX h.le))
  · exact fun X hX => ⟨fun h => match_competitive X hX h.le, value_of_match X⟩

end LinePackings
