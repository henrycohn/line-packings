module

public import LinePackings.Certificates.Geometry.IsolatedFaceRows
public import LinePackings.Certificates.Cases.Order10.Isolated

/-! # Isolated-face exclusions for 10 lines -/

public section
namespace LinePackings.SelectedPeeling
open Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map

private theorem valid_rotations : checkSortedRows rotationValid isoIdx10 tab10 0 = true := by
  decide +kernel

theorem not_mem_isoIdx10 {cap : ℕ} {r : ℝ} {S : Set (Configuration 3 10)}
    (s : SelectedPeeling 10 cap r S) {l : PS} {i : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab10 s.walk.length l i) : i ∉ isoIdx10 :=
  s.not_mem_isolated_rows (by decide) (by decide) he hm iso10 valid_rotations

end LinePackings.SelectedPeeling
