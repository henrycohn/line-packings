module

public import LinePackings.DimensionThree.Nine.GroundedCases
import LinePackings.Census.NineLongCycles

/-! # A competitive nine-line nonmember must have a four-edge shortest negative cycle -/

public section

namespace LinePackings

theorem NinePeelingCounterexample.shortest_length_eq_four {r : ℝ} (chosen : NinePeelingCounterexample r)
    (hr : IsRoot9 r) : chosen.walk.length = 4 := by
  have hu := Census.NineLongCycles.cycle_le_five chosen.length_le_order chosen.leaf.reachable
    chosen.leaf.terminal
  have hl := chosen.length_ge_four
  by_contra hn
  have h5 : chosen.walk.length = 5 := by omega
  obtain ⟨w,hm⟩ := Census.NineLongCycles.five_matches
    (state := chosen.leaf.state) (by simpa only [h5] using chosen.leaf.reachable) chosen.leaf.terminal
  exact NineGroundedCases.impossible chosen hr (i := ⟨1007,by decide⟩) (by simpa only [h5] using hm)
    (by decide +kernel)

end LinePackings
