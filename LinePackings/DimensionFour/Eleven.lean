module

public import LinePackings.Constructions
import LinePackings.DimensionFour.Eleven.Optimality

public section
namespace LinePackings

/-- The two eleven-line orthoplex classes in four dimensions. -/
theorem main4_eleven :
    IsLeast (coherenceSpectrum 4 11) (1/2) ∧
    IsLinePacking cell24Deletion ∧ coherence cell24Deletion = 1/2 ∧
    IsLinePacking cohnWoo ∧ coherence cohnWoo = 1/2 ∧
    ¬Congruent cell24Deletion cohnWoo ∧
    ∀ X : Configuration 4 11, IsLinePacking X →
      (coherence X = 1/2 ↔ Congruent X cell24Deletion ∨ Congruent X cohnWoo) :=
by exact LinePackings.optimality_classification_eleven_four

end LinePackings
