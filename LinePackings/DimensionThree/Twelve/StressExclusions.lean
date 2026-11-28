module

public import LinePackings.Geometry.Peeling.LargePeelingSelection
public import LinePackings.Certificates.Cases.Order12.Stress
public import LinePackings.Certificates.Cases.Order12.Support
public import LinePackings.Census.PackedDiskBridge.Replay
import LinePackings.Certificates.Angles.PackingBounds
import LinePackings.Certificates.Map.CoverSound
import LinePackings.Certificates.Direct.FaceLeaf
import LinePackings.Certificates.Direct.Order12
import LinePackings.Certificates.Direct.Order12StressFaces
import LinePackings.Certificates.Direct.TwelveMotion.Row30484
import LinePackings.Certificates.Direct.TwelveMotion.Row30487
import LinePackings.Certificates.Direct.TwelveMotion.Row30768
import LinePackings.Certificates.Geometry.CaseRealization
import LinePackings.Certificates.Geometry.Near30362
import LinePackings.Certificates.Geometry.SchurCases.Order12
import LinePackings.Certificates.Geometry.SchurCases.Order12.Minor641
import LinePackings.Certificates.Geometry.SchurCases.Order12.MixedMinors
import LinePackings.Certificates.Geometry.StressFallback12
import LinePackings.Certificates.GeometryTables.Order12
import LinePackings.DimensionThree.Twelve.Rhombicuboctahedron
import LinePackings.DimensionThree.Twelve.CoherenceBound
import LinePackings.DimensionThree.Twelve.Row30205
import Mathlib.Tactic.NormNum

/-! # Applying the twelve-line stress certificates to the selected disk -/

public section
namespace LinePackings.TwelvePeelingCounterexample
open Census Census.PackedDisk Census.PackedDiskBridge Certificates LinePackings.Certificates.Map
open Certificates.GeometryTables.Order12 Certificates.StressFallback12

private noncomputable def schurIndices : List ℕ :=
  Schur.Cases.Order12.bank.flatMap fun block => block.rows.map Prod.fst

private noncomputable def stressRoutes : List ℕ :=
  schurIndices ++ (orientationIndices ++ (isolatedIndices ++ (angleIndices ++
    (DirectSubgraphs.Order12StressFaces.indices ++ (Geometry.SchurCases.Order12.MixedMinors.indices ++
      [641, 30362, 30484, 30487, 30768, 30205])))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem stressCoverage : maskL (stressIdx12 ++ supportIdx12) = maskL stressRoutes := by
  decide +kernel

/-- A matched stress row of a selected nonmember survives the available
certificates only at the index 30205. -/
theorem index_eq_of_stress_row (s : TwelvePeelingCounterexample) {l : PS} {i : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab12 s.walk.length l i)
    (hit : i ∈ stressIdx12 ∨ i ∈ supportIdx12) : i = 30205 := by
  have hn : 12 ≤ 12 := le_rfl
  have hN : 0 < 12 := by decide
  have lower := twelve_coherence_gt_181_div_250 _ s.packing.property.1
  have hl : 1/2 < coherence s.packing.val := (by norm_num : (1/2 : ℝ) < 181/250).trans lower
  have hu : coherence s.packing.val < 3/4 := s.competitive.trans_lt coherence12_lt_three_quarters
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans lower
  have hb := (testBit_maskL _ i).mpr (List.mem_append.mpr hit)
  rw [stressCoverage] at hb
  have covered := (testBit_maskL stressRoutes i).mp hb
  simp only [stressRoutes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at covered
  have matchGeometry {need : GeometryTables.Need} (g : ∃ e,
      decodeRotation? 12 (entry tab12 i) = some e ∧ checkRotation 12 (entry tab12 i) e = true ∧
        GeometryTables.extra hN (entry tab12 i) e need = true) :=
    exists_packedRotationMatch_of_geometry s hn hc he hm g
  rcases covered with hs | ho | hi | ha | hf | hx | h641 | hnear | h30484 | h30487 | h30768 | hopen
  · have geometry := hit.elim (fun h => stress_geometry h) (fun h => support_geometry h)
    obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry geometry
    exact (Schur.impossible_of_covered _ ((Schur.covered_iff_mem_indices _ _).mpr hs)
      s hw hn hl hu rot geo).elim
  · obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (orientationGeometry ho)
    exact (not_conflict_of_match s hw hn hc rot geo (orientation i ho)).elim
  · exact (s.not_mem_isolated_rows (by decide) hn he hm isolated isolatedRotations hi).elim
  · obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (angleGeometry ha)
    obtain ⟨hv, hf⟩ := Bool.and_eq_true_iff.mp geo
    exact (PackedCorners.twelve_impossible s hw hv (checkRotation_sound rot).2 hf (angle i ha)).elim
  · obtain ⟨row, hrow⟩ := DirectSubgraphs.Order12StressFaces.mem_indices_iff.mp hf
    have hindex := DirectSubgraphs.Order12StressFaces.index_of_find? hrow
    exact (row.impossible_of_packed_leaf s hn hc he (hindex.symm ▸ hm)
      (DirectSubgraphs.Order12.coherence_mem s.packing.property.1 s.competitive)).elim
  · exact (Geometry.SchurCases.Order12.MixedMinors.impossible s he hm hx).elim
  · exact (Schur.Cases.Order12.no_minor641 s he (h641 ▸ hm)).elim
  · exact (s.not_candidate (Geometry.Near30362.congruent_of_packed_leaf s he (hnear ▸ hm))).elim
  · exact (Direct.TwelveMotion.Row30484.impossible s he (h30484 ▸ hm)).elim
  · exact (Direct.TwelveMotion.Row30487.impossible s he (h30487 ▸ hm)).elim
  · exact (Direct.TwelveMotion.Row30768.impossible s he (h30768 ▸ hm)).elim
  · exact hopen

/-- The checked stress certificates exclude every stress or support row on the selected leaf. -/
theorem stress_row_impossible (s : TwelvePeelingCounterexample) {l : PS} {i : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab12 s.walk.length l i)
    (hit : i ∈ stressIdx12 ∨ i ∈ supportIdx12) : False := by
  have hi := s.index_eq_of_stress_row he hm hit
  have row : LeafIsoAt tab12 s.walk.length l 30205 := hi ▸ hm
  exact s.row30205_impossible he row

end LinePackings.TwelvePeelingCounterexample
