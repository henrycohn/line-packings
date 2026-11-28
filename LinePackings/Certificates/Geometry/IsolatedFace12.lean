module

public import LinePackings.Certificates.Geometry.IsolatedFaceRows
public import LinePackings.Certificates.Cases.Order12.Isolated

/-! # Isolated-face exclusions for 12 lines -/

public section
namespace LinePackings.SelectedPeeling
open Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map

private theorem valid_rotations : checkSortedRows rotationValid isoIdx12 tab12 0 = true := by
  decide +kernel

theorem not_mem_isoIdx12 {cap : ℕ} {r : ℝ} {S : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap r S) {l : PS} {i : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab12 s.walk.length l i) : i ∉ isoIdx12 :=
  s.not_mem_isolated_rows (by decide) (by decide) he hm iso12 valid_rotations

end LinePackings.SelectedPeeling
