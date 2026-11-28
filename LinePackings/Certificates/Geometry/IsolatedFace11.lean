module

public import LinePackings.Certificates.Geometry.IsolatedFaceRows
public import LinePackings.Certificates.Cases.Order11.Isolated

/-! # Isolated-face exclusions for 11 lines -/

public section
namespace LinePackings.SelectedPeeling
open Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map

private theorem valid_rotations : checkSortedRows rotationValid isoIdx11 tab11 0 = true := by
  decide +kernel

theorem not_mem_isoIdx11 {cap : ℕ} {r : ℝ} {S : Set (Configuration 3 11)}
    (s : SelectedPeeling 11 cap r S) {l : PS} {i : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab11 s.walk.length l i) : i ∉ isoIdx11 :=
  s.not_mem_isolated_rows (by decide) (by decide) he hm iso11 valid_rotations

end LinePackings.SelectedPeeling
