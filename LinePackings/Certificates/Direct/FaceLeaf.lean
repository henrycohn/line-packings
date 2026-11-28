module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Geometry.RotationMatch

/-! # An ordered-face certificate on the actual selected disk -/

public section
namespace LinePackings.DirectSubgraphs
open Census Census.PackedDisk Census.PackedDiskBridge

theorem FaceCase.impossible_of_packed_leaf {N cap : ℕ} {bounds : ScaledIntervals.Bounds}
    {table : List ℕ} (c : FaceCase N bounds table) {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) (hn : N ≤ 12) (hp : 0 < coherence s.packing.val)
    {l : PS} (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt table s.walk.length l c.index)
    (hI : RankThreeGram.Contains bounds (coherence s.packing.val)) : False := by
  obtain ⟨w, _, matched⟩ := s.exists_packedRotationMatch hn hp he hm c.rotationVerified
  exact c.impossible s matched hp hI

end LinePackings.DirectSubgraphs
