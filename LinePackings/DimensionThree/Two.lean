module

public import LinePackings.Constructions
import LinePackings.DimensionThree.Elementary

public section
namespace LinePackings

/-- Two perpendicular lines. -/
theorem main3_two :
    IsLeast (coherenceSpectrum 3 2) 0 ∧
    ∀ X : Configuration 3 2, IsLinePacking X →
      (coherence X = 0 ↔ Congruent X (coordinateAxes (by decide : 2 ≤ 3))) := by
  exact LinePackings.optimality_classification_two

end LinePackings
