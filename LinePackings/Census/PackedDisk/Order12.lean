module

public import LinePackings.Census.PackedDisk.Statement
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Coverage
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Coverage
public import LinePackings.Census.PackedDisk.Order12.Cycle7.Coverage
public import LinePackings.Census.PackedDisk.Order12.Cycle8.Coverage
public import LinePackings.Census.PackedDisk.Order12.Cycle9.Coverage
public import LinePackings.Census.PackedDisk.Order12.Cycle10.Coverage
public import LinePackings.Census.PackedDisk.Order12.Cycle11.Coverage
public import LinePackings.Census.PackedDisk.Order12.Cycle12.Coverage

/-! # The complete signed-map census for 12 lines

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-- Every terminal state of every admissible starting cycle matches a map. -/
theorem census12 : Census 12 5 tab12 := by
  apply census_of_good
  intro K hmin hmax
  have h : K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 ∨ K = 10 ∨ K = 11 ∨ K = 12 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order12.Cycle5.census
  · exact Order12.Cycle6.census
  · exact Order12.Cycle7.census
  · exact Order12.Cycle8.census
  · exact Order12.Cycle9.census
  · exact Order12.Cycle10.census
  · exact Order12.Cycle11.census
  · exact Order12.Cycle12.census

/-- The matching index belongs to the actual catalogue, including its last partial block. -/
theorem census12_indexed {K : Nat} (h0 : 5 ≤ K) (hN : K ≤ 12) {l : PS}
    (hr : Reach (mkPar 12 K) (root (mkPar 12 K)) l) (hl : l.L = 0) :
    ∃ i : Fin ntab12, LeafIsoAt tab12 K l i.val :=
  census12.bounded tab12_ends (by omega) h0 hN hr hl

end LinePackings.Census.PackedDisk
