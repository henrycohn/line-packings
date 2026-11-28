module

public import LinePackings.Constructions
import LinePackings.Census.PackedDisk.Order10
import LinePackings.Census.PackedDiskBridge.WholeFaces
import LinePackings.DimensionThree.Ten.StressExclusions

/-! # Exhaustion of competitive ten-line packings -/

public section
namespace LinePackings
open Census.PackedDisk Census.PackedDiskBridge

/-- Every competitive configuration lies in the closed ten-line family. -/
theorem exists_admissible_of_coherence_le_ten (X : Configuration 3 10) (hX : ∀ i, ‖X i‖ = 1)
    (hcoh : coherence X ≤ coherence10) :
    ∃ θ φ : ℝ, AdmissibleRattler θ φ ∧ Congruent X (tenLines θ φ) := by
  by_contra hout
  obtain ⟨s⟩ := exists_ten_peeling_counterexample hX hcoh hout
  obtain ⟨he, i, hi, hm⟩ := bounded_leaf_matched_by_census s.leaf (by decide) (by decide)
    ((by decide : 3 ≤ 4).trans s.length_ge_four) (by decide) s.stars s.length_ge_four census10 tab10_ends
  exact s.stress_row_impossible he hm (s.mem_stress_rows_of_packed_leaf he hm hi)

end LinePackings
