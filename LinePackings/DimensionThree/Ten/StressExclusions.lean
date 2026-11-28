module

public import LinePackings.DimensionThree.Ten.CatalogueExclusions
import LinePackings.Certificates.Map.CoverSound
import LinePackings.Certificates.Direct.FaceLeaf
import LinePackings.Certificates.Direct.Order10
import LinePackings.Certificates.Direct.Order10StressFaces
import LinePackings.Certificates.Geometry.CaseRealization
import LinePackings.Certificates.Geometry.PetersenStress
import LinePackings.Certificates.Geometry.SchurCases.Order10
import LinePackings.Certificates.Geometry.StressFallback10
import LinePackings.Certificates.GeometryTables.Order10
import LinePackings.Certificates.Angles.PackingBounds
import LinePackings.Geometry.Contact.ContactGirth
import LinePackings.DimensionThree.Ten.Parameters
import Mathlib.Tactic.Linarith

/-! # Excluding the ten-line stress rows on the selected packing -/

public section
namespace LinePackings.TenPeelingCounterexample
open Census Census.PackedDisk Census.PackedDiskBridge Certificates LinePackings.Certificates.Map
open Certificates.GeometryTables.Order10 Certificates.StressFallback10

private noncomputable def schurIndices : List ℕ :=
  Schur.Cases.Order10.bank.flatMap fun block => block.rows.map Prod.fst

private noncomputable def resolvedIndices : List ℕ :=
  schurIndices ++ (orientationIndices ++ (isolatedIndices ++
    (angleIndices ++ (DirectSubgraphs.Order10StressFaces.indices ++ [12213]))))

set_option maxRecDepth 100000 in
private theorem stressCoverage : maskL (stressIdx10 ++ supportIdx10) = maskL resolvedIndices := by
  decide +kernel

/-- The Schur bank and the replacement certificates exclude every ten-line
stress case on the selected packing, including the Petersen row. -/
theorem stress_row_impossible (s : TenPeelingCounterexample) {l : PS} {i : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab10 s.walk.length l i)
    (hit : i ∈ stressIdx10 ∨ i ∈ supportIdx10) : False := by
  have hn : 10 ≤ 12 := by decide
  have hN : 0 < 10 := by decide
  have hl : 1/2 < coherence s.packing.val :=
    half_lt_coherence_of_seven_le (by decide) _ s.packing.property.1
  have hu : coherence s.packing.val < 3/4 :=
    s.competitive.trans_lt (coherence10_bounds.2.trans (by norm_num))
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 1/2).trans hl
  have hbits := (testBit_maskL _ i).mpr (List.mem_append.mpr hit)
  rw [stressCoverage] at hbits
  have covered := (testBit_maskL resolvedIndices i).mp hbits
  simp only [resolvedIndices, List.mem_append, List.mem_singleton] at covered
  have matchGeometry {need : GeometryTables.Need} (g : ∃ e,
      decodeRotation? 10 (entry tab10 i) = some e ∧ checkRotation 10 (entry tab10 i) e = true ∧
        GeometryTables.extra hN (entry tab10 i) e need = true) :=
    exists_packedRotationMatch_of_geometry s hn hc he hm g
  have stressGeometry := hit.elim (fun h => stress_geometry h) (fun h => support_geometry h)
  rcases covered with hs | ho | hi | ha | hf | hp
  · obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry stressGeometry
    exact Schur.impossible_of_covered _ ((Schur.covered_iff_mem_indices _ _).mpr hs)
      s hw hn hl hu rot geo
  · obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (orientationGeometry ho)
    exact not_conflict_of_match s hw hn hc rot geo (orientation i ho)
  · exact s.not_mem_isolated_rows (by decide) hn he hm isolated isolatedRotations hi
  · obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (angleGeometry ha)
    obtain ⟨hv, hf⟩ := Bool.and_eq_true_iff.mp geo
    exact PackedCorners.ten_impossible s hw hv (checkRotation_sound rot).2 hf (angle i ha)
  · obtain ⟨row, hrow⟩ := DirectSubgraphs.Order10StressFaces.mem_indices_iff.mp hf
    have hindex := DirectSubgraphs.Order10StressFaces.index_of_find? hrow
    exact row.impossible_of_packed_leaf s hn hc he (hindex.symm ▸ hm)
      (DirectSubgraphs.Order10.coherence_mem s.packing.property.1 s.competitive)
  · subst i
    obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry stressGeometry
    exact StressMinor.Petersen.impossible s hw rot geo

end LinePackings.TenPeelingCounterexample
