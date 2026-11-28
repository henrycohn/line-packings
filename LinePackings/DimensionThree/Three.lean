module

public import LinePackings.Constructions
import LinePackings.DimensionThree.Elementary

public section
namespace LinePackings

/-- An orthonormal basis. -/
theorem main3_three :
    IsLeast (coherenceSpectrum 3 3) 0 ∧
    ∀ X : Configuration 3 3, IsLinePacking X →
      (coherence X = 0 ↔ Congruent X (coordinateAxes (le_refl 3))) := by
  exact LinePackings.optimality_classification_three

end LinePackings
