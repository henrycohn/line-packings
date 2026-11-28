module

public import LinePackings.Constructions
import LinePackings.DimensionThree.Five.Optimality

public section
namespace LinePackings

/-- Five icosahedral lines. -/
theorem main3_five :
    IsLeast (coherenceSpectrum 3 5) (1/Real.sqrt 5) ∧
    IsLinePacking fiveLines ∧ coherence fiveLines = 1/Real.sqrt 5 ∧
    ∀ X : Configuration 3 5, IsLinePacking X →
      (coherence X = 1/Real.sqrt 5 ↔ Congruent X fiveLines) := by
  exact LinePackings.optimality_classification_five

end LinePackings
