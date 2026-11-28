module

public import LinePackings.Constructions
import LinePackings.Geometry.Frames.OrthoplexBases

public section
namespace LinePackings

/-- The coordinate axes and cube diagonals. -/
theorem main3_seven :
    IsLeast (coherenceSpectrum 3 7) (1/Real.sqrt 3) ∧
    IsLinePacking sevenLines ∧ coherence sevenLines = 1/Real.sqrt 3 ∧
    ∀ X : Configuration 3 7, IsLinePacking X →
      (coherence X = 1/Real.sqrt 3 ↔ Congruent X sevenLines) := by
  exact LinePackings.optimality_classification_seven

end LinePackings
