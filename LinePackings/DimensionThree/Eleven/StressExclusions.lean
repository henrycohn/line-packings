module

public import LinePackings.DimensionThree.Eleven.StressRouting
import LinePackings.Certificates.Direct.Order11StressFaces
import LinePackings.Certificates.Geometry.SchurCases.Order11

/-! # Complete coverage of the eleven-line stress rows -/

public section
namespace LinePackings.ElevenPeelingCounterexample
open Census.PackedDisk Census.PackedDiskBridge Certificates LinePackings.Certificates.Map

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem stressCoverage : maskL (stressIdx11 ++ supportIdx11) =
    maskL (stressRouteIndices Schur.Cases.Order11.bank DirectSubgraphs.Order11StressFaces.groups) := by
  decide +kernel

/-- The Schur and replacement certificates exclude every eleven-line stress row. -/
theorem stress_row_impossible {r : ℝ} (hr : IsRoot11 r) (s : ElevenPeelingCounterexample r)
    {l : PS} {i : ℕ} (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab11 s.walk.length l i)
    (hit : i ∈ stressIdx11 ∨ i ∈ supportIdx11) : False :=
  stress_row_impossible_of_cover _ _ stressCoverage hr s he hm hit

end LinePackings.ElevenPeelingCounterexample
