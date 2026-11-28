module

public import LinePackings.Constructions
import LinePackings.DimensionThree.Four.Optimality

public section
namespace LinePackings

/-- The four cube diagonals. -/
theorem main3_four :
    IsLeast (coherenceSpectrum 3 4) (1/3) ∧
    IsLinePacking cubeDiagonals ∧ coherence cubeDiagonals = 1/3 ∧
    ∀ X : Configuration 3 4, IsLinePacking X →
      (coherence X = 1/3 ↔ Congruent X cubeDiagonals) := by
  exact LinePackings.optimality_classification_four

end LinePackings
