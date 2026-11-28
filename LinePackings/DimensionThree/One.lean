module

public import LinePackings.Constructions
import LinePackings.DimensionThree.Elementary

public section
namespace LinePackings

/-- The singleton convention and its unique congruence class. -/
theorem main3_one :
    IsLeast (coherenceSpectrum 3 1) 0 ∧
    ∀ X : Configuration 3 1, IsLinePacking X →
      (coherence X = 0 ↔ Congruent X (coordinateAxes (by decide : 1 ≤ 3))) := by
  exact LinePackings.optimality_classification_one

end LinePackings
