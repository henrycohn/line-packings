module

public import LinePackings.Certificates.Geometry.NearTwelve
public import LinePackings.Certificates.Geometry.CaseRealization
public import LinePackings.Certificates.Cases.Order12.NearData
public import LinePackings.Certificates.Cases.Order12.Parameters
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Geometry.GramParameters
import LinePackings.Certificates.Geometry.NearCandidates
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Applying the verified near-candidate tree to row 30362 -/

public section
namespace LinePackings.Certificates.Geometry.Near30362
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map

private theorem geometry_checked : GeometryTables.checkCode (by decide : 0 < 12) (entry tab12 30362)
    GeometryTables.Need.oriented.code = true := by decide +kernel

/-- This uses the unit representatives of the actual packing and the
orientation of its own matched rotation. -/
theorem congruent_of_near_rule {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab12 s.walk.length l 30362)
    (rule : GramNear gpar12 (entry tab12 30362) nd12.n (frameCoords twelveFrame) (1 / (nd12.E : ℝ))) :
    Congruent s.packing.val rhombicuboctahedralLines := by
  have hn : 12 ≤ 12 := le_rfl
  have hp : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  obtain ⟨e, _, rot, geo⟩ := GeometryTables.decode_oriented geometry_checked
  obtain ⟨w, _, hw⟩ := s.exists_packedRotationMatch hn hp he hm rot
  have range := inGramRange_twelve s.packing.property.1 s.competitive
  have geometry : GeometryTables.extra (by decide : 0 < 12) (entry tab12 30362) e .oriented = true := geo
  obtain ⟨_, ho, hg⟩ := exists_oriented_gramSat_of_checked_match s hw hn hp rot geometry
    (P := gpar12) range.1 range.2
  have hd := (checkRotation_sound rot).1
  have hfit := hd.order.trans_le hd.fits
  have facts := s.rotation_facts hw
  obtain ⟨a, ha⟩ := near_assignment_of_gramNear rule facts.1.1 hfit ho hg
  have hnear : NearCandN (nv (entry tab12 30362)) 12 (frameCoords twelveFrame) (1/3001)
      (mapCoordinates (s.inRotation w)) a := ha
  have hcap : coherence (s.inRotation w) ≤ coherence12 := facts.2.1 ▸ s.competitive
  exact (s.congruent_inRotation w).trans (congruent_twelve_of_nearCandN hfit facts.1.1 hcap hnear)

end LinePackings.Certificates.Geometry.Near30362
