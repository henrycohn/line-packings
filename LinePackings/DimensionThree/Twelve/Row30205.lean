module

public import LinePackings.Geometry.Peeling.LargePeelingSelection
public import LinePackings.Census.PackedDiskBridge.Replay
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Direct.TwelveMotion.Row30205Lower
import LinePackings.Certificates.Geometry.Top30205

/-! # Excluding row 30205 for a competitive twelve-line noncandidate -/

public section
namespace LinePackings.TwelvePeelingCounterexample
open Census.PackedDisk Census.PackedDiskBridge

/-- The two checked coherence ranges jointly exclude row 30205 on the selected leaf. -/
theorem row30205_impossible (s : TwelvePeelingCounterexample) {l : PS}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab12 s.walk.length l 30205) : False := by
  rcases le_total (coherence s.packing.val) (208841972787478/281474976710656 : ℝ) with h | h
  · exact Certificates.Direct.TwelveMotion.Row30205Lower.impossible_below s he hm h
  · exact s.not_candidate (Certificates.Geometry.Top30205.congruent_above s he hm h)

end LinePackings.TwelvePeelingCounterexample
