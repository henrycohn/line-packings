module

public import LinePackings.Constructions
import LinePackings.DimensionThree.Six.Optimality

public section
namespace LinePackings

/-- All six icosahedral lines. -/
theorem main3_six :
    IsLeast (coherenceSpectrum 3 6) (1/Real.sqrt 5) ∧
    IsLinePacking icosahedralLines ∧ coherence icosahedralLines = 1/Real.sqrt 5 ∧
    ∀ X : Configuration 3 6, IsLinePacking X →
      (coherence X = 1/Real.sqrt 5 ↔ Congruent X icosahedralLines) := by
  exact LinePackings.optimality_classification_six

end LinePackings
