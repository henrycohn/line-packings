module

public import LinePackings.Census.PackedDisk.Statement
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Coverage
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Coverage
public import LinePackings.Census.PackedDisk.Order11.Cycle6.Coverage
public import LinePackings.Census.PackedDisk.Order11.Cycle7.Coverage
public import LinePackings.Census.PackedDisk.Order11.Cycle8.Coverage
public import LinePackings.Census.PackedDisk.Order11.Cycle9.Coverage
public import LinePackings.Census.PackedDisk.Order11.Cycle10.Coverage
public import LinePackings.Census.PackedDisk.Order11.Cycle11.Coverage

/-! # The complete signed-map census for 11 lines

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-- Every terminal state of every admissible starting cycle matches a map. -/
theorem census11 : Census 11 4 tab11 := by
  apply census_of_good
  intro K hmin hmax
  have h : K = 4 ∨ K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 ∨ K = 10 ∨ K = 11 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order11.Cycle4.census
  · exact Order11.Cycle5.census
  · exact Order11.Cycle6.census
  · exact Order11.Cycle7.census
  · exact Order11.Cycle8.census
  · exact Order11.Cycle9.census
  · exact Order11.Cycle10.census
  · exact Order11.Cycle11.census

/-- The matching index belongs to the actual catalogue, including its last partial block. -/
theorem census11_indexed {K : Nat} (h0 : 4 ≤ K) (hN : K ≤ 11) {l : PS}
    (hr : Reach (mkPar 11 K) (root (mkPar 11 K)) l) (hl : l.L = 0) :
    ∃ i : Fin ntab11, LeafIsoAt tab11 K l i.val :=
  census11.bounded tab11_ends (by omega) h0 hN hr hl

end LinePackings.Census.PackedDisk
