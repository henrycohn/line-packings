module

public import LinePackings.Census.PackedDisk.Statement
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Coverage
public import LinePackings.Census.PackedDisk.Order10.Cycle5.Coverage
public import LinePackings.Census.PackedDisk.Order10.Cycle6.Coverage
public import LinePackings.Census.PackedDisk.Order10.Cycle7.Coverage
public import LinePackings.Census.PackedDisk.Order10.Cycle8.Coverage
public import LinePackings.Census.PackedDisk.Order10.Cycle9.Coverage
public import LinePackings.Census.PackedDisk.Order10.Cycle10.Coverage

/-! # The complete signed-map census for 10 lines

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-- Every terminal state of every admissible starting cycle matches a map. -/
theorem census10 : Census 10 4 tab10 := by
  apply census_of_good
  intro K hmin hmax
  have h : K = 4 ∨ K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 ∨ K = 10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order10.Cycle4.census
  · exact Order10.Cycle5.census
  · exact Order10.Cycle6.census
  · exact Order10.Cycle7.census
  · exact Order10.Cycle8.census
  · exact Order10.Cycle9.census
  · exact Order10.Cycle10.census

/-- The matching index belongs to the actual catalogue, including its last partial block. -/
theorem census10_indexed {K : Nat} (h0 : 4 ≤ K) (hN : K ≤ 10) {l : PS}
    (hr : Reach (mkPar 10 K) (root (mkPar 10 K)) l) (hl : l.L = 0) :
    ∃ i : Fin ntab10, LeafIsoAt tab10 K l i.val :=
  census10.bounded tab10_ends (by omega) h0 hN hr hl

end LinePackings.Census.PackedDisk
