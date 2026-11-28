module

public import LinePackings.Constructions
import LinePackings.Geometry.Frames.OrthoplexBases

public section
namespace LinePackings

/-- The additional twelve-line four-dimensional classification in the text. -/
theorem main4_twelve :
    IsLeast (coherenceSpectrum 4 12) (1/2) ∧
    IsLinePacking cell24 ∧ coherence cell24 = 1/2 ∧
    ∀ X : Configuration 4 12, IsLinePacking X →
      (coherence X = 1/2 ↔ Congruent X cell24) := by
  exact LinePackings.optimality_classification_twelve_four

end LinePackings
