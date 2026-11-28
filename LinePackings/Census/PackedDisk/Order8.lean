module

public import LinePackings.Census.PackedDisk.Statement
public import LinePackings.Census.PackedDisk.Order8.Cycle4.Coverage
public import LinePackings.Census.PackedDisk.Order8.Cycle5.Coverage
public import LinePackings.Census.PackedDisk.Order8.Cycle6.Coverage
public import LinePackings.Census.PackedDisk.Order8.Cycle7.Coverage
public import LinePackings.Census.PackedDisk.Order8.Cycle8.Coverage

/-! # The complete signed-map census for 8 lines

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-- Every terminal state of every admissible starting cycle matches a map. -/
theorem census8 : Census 8 4 tab8 := by
  apply census_of_good
  intro K hmin hmax
  have h : K = 4 ∨ K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact Order8.Cycle4.census
  · exact Order8.Cycle5.census
  · exact Order8.Cycle6.census
  · exact Order8.Cycle7.census
  · exact Order8.Cycle8.census

/-- The matching index belongs to the actual catalogue, including its last partial block. -/
theorem census8_indexed {K : Nat} (h0 : 4 ≤ K) (hN : K ≤ 8) {l : PS}
    (hr : Reach (mkPar 8 K) (root (mkPar 8 K)) l) (hl : l.L = 0) :
    ∃ i : Fin ntab8, LeafIsoAt tab8 K l i.val :=
  census8.bounded tab8_ends (by omega) h0 hN hr hl

end LinePackings.Census.PackedDisk
