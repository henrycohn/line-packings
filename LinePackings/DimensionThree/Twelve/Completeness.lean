module

public import LinePackings.Constructions
import LinePackings.Census.PackedDisk.Order12
import LinePackings.Census.PackedDiskBridge.WholeFaces
import LinePackings.DimensionThree.Twelve.CatalogueExclusions
import LinePackings.DimensionThree.Twelve.StressExclusions

/-! # Exhaustion of competitive twelve-line packings -/

public section
namespace LinePackings
open Census.PackedDisk Census.PackedDiskBridge

/-- Every competitive configuration is congruent to the rhombicuboctahedron. -/
theorem congruent_rhombicuboctahedralLines_of_coherence_le
    (X : Configuration 3 12) (hX : ∀ i, ‖X i‖ = 1)
    (hcoh : coherence X ≤ coherence12) : Congruent X rhombicuboctahedralLines := by
  by_contra hout
  obtain ⟨s⟩ := exists_twelve_peeling_counterexample hX hcoh hout
  obtain ⟨he, i, hi, hm⟩ := bounded_leaf_matched_by_census s.leaf (by decide) (by decide)
    ((by decide : 3 ≤ 5).trans s.length_ge_five) (by decide) s.stars s.length_ge_five census12 tab12_ends
  exact s.stress_row_impossible he hm (s.mem_stress_rows_of_packed_leaf he hm hi)

end LinePackings
