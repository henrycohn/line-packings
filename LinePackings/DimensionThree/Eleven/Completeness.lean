module

public import LinePackings.Constructions
import LinePackings.Census.PackedDisk.Order11
import LinePackings.Census.PackedDiskBridge.WholeFaces
import LinePackings.DimensionThree.Eleven.StressExclusions

/-! # Exhaustion of competitive eleven-line packings -/

public section
namespace LinePackings
open Census.PackedDisk Census.PackedDiskBridge

/-- Every competitive configuration is congruent to the pole and two staggered pentagons. -/
theorem congruent_elevenLines_of_coherence_le {r : ℝ} (hr : IsRoot11 r)
    (X : Configuration 3 11) (hX : ∀ i, ‖X i‖ = 1)
    (hcoh : coherence X ≤ r) : Congruent X (elevenLines r) := by
  by_contra hout
  obtain ⟨s⟩ := exists_eleven_peeling_counterexample hr hX hcoh hout
  obtain ⟨he, i, hi, hm⟩ := bounded_leaf_matched_by_census s.leaf (by decide) (by decide)
    ((by decide : 3 ≤ 4).trans s.length_ge_four) (by decide) s.stars s.length_ge_four census11 tab11_ends
  exact s.stress_row_impossible hr he hm (s.mem_stress_rows_of_packed_leaf hr he hm hi)

end LinePackings
