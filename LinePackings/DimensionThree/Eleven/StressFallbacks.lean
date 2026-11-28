module

public import LinePackings.Geometry.Peeling.LargePeelingSelection
public import LinePackings.Census.PackedDiskBridge.Replay
public import LinePackings.Certificates.Geometry.StressFallback11
import LinePackings.Certificates.Angles.PackingBounds
import LinePackings.Certificates.Geometry.CaseRealization
import LinePackings.DimensionThree.Eleven.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Local replacement certificates for eleven-line stress rows -/

public section
namespace LinePackings.ElevenPeelingCounterexample
open Census Census.PackedDisk Census.PackedDiskBridge Certificates LinePackings.Certificates.Map
open Certificates.StressFallback11

/-- Exclude the stress rows with determinant conflicts, isolated-face certificates,
or local angle certificates on the disk of the same selected packing. -/
theorem fallback_row_impossible {r : ℝ} (hr : IsRoot11 r) (s : ElevenPeelingCounterexample r)
    {l : PS} {i : ℕ} (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab11 s.walk.length l i)
    (hit : i ∈ orientationIndices ∨ i ∈ isolatedIndices ∨ i ∈ angleIndices ∨ i ∈ angleFourIndices) : False := by
  have hn : 11 ≤ 12 := by decide
  have hN : 0 < 11 := by decide
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 69/100).trans
    (eleven_coherence_gt_69_div_100 _ s.packing.property.1)
  have matchGeometry {need : GeometryTables.Need} (g : ∃ e,
      decodeRotation? 11 (entry tab11 i) = some e ∧ checkRotation 11 (entry tab11 i) e = true ∧
        GeometryTables.extra hN (entry tab11 i) e need = true) :=
    exists_packedRotationMatch_of_geometry s hn hc he hm g
  rcases hit with ho | hi | ha | ha
  · obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (orientationGeometry ho)
    exact not_conflict_of_match s hw hn hc rot geo (orientation i ho)
  · exact s.not_mem_isolated_rows (by decide) hn he hm isolated isolatedRotations hi
  · obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (angleGeometry ha)
    obtain ⟨hv, hf⟩ := Bool.and_eq_true_iff.mp geo
    exact PackedCorners.eleven_impossible hr s hw hv (checkRotation_sound rot).2 hf (angle i ha)
  · obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (angleFourGeometry ha)
    obtain ⟨hd, ho⟩ := checkRotation_sound rot
    obtain ⟨hv, hf⟩ := Bool.and_eq_true_iff.mp geo
    exact PackedCorners.eleven_four_impossible s hw hd (negativeFour i ha) hv ho hf (angleFour i ha)

end LinePackings.ElevenPeelingCounterexample
