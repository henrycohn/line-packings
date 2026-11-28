module

public import LinePackings.Geometry.Peeling.LargePeelingSelection
public import LinePackings.Census.PackedDiskBridge.Replay
public import LinePackings.Certificates.Cases.Order12.Classification
import LinePackings.Certificates.GeometryTables.Order12
import LinePackings.Certificates.Angles.PackingBounds
import LinePackings.Certificates.Direct.FaceLeaf
import LinePackings.Certificates.Direct.Order12
import LinePackings.Certificates.Geometry.CaseRealization
import LinePackings.Certificates.Geometry.GramParameters
import LinePackings.Certificates.Geometry.IsolatedFace12
import LinePackings.Certificates.Geometry.NearCandidates
import LinePackings.Certificates.Geometry.NearTwelve
import LinePackings.Certificates.Geometry.RotationTerminalMatch
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Twelve-line exclusions on the selected packing's own terminal disk -/

public section
namespace LinePackings.TwelvePeelingCounterexample
open Census Census.PackedDisk Census.PackedDiskBridge Certificates LinePackings.Certificates.Map
open Certificates.GeometryTables.Order12

/-- A competitive nonmember can match only a stress or support row. Both
near-candidate and exact square-face cases force the rhombicuboctahedral class. -/
theorem mem_stress_rows_of_packed_leaf (s : TwelvePeelingCounterexample) {l : PS} {i : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab12 s.walk.length l i) (hi : i < ntab12) :
    i ∈ stressIdx12 ∨ i ∈ supportIdx12 := by
  have hN : 0 < 12 := by decide
  have hn : 12 ≤ 12 := le_rfl
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  have range := inGramRange_twelve s.packing.property.1 s.competitive
  have matchGeometry {need : GeometryTables.Need} (g : ∃ e,
      decodeRotation? 12 (entry tab12 i) = some e ∧ checkRotation 12 (entry tab12 i) e = true ∧
        GeometryTables.extra hN (entry tab12 i) e need = true) :=
    exists_packedRotationMatch_of_geometry s hn hc he hm g
  cases classify12 i hi with
  | iso listed _ => exact (s.not_mem_isoIdx12 he hm listed).elim
  | stress listed _ => exact Or.inl listed
  | orient listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (orient_geometry listed)
      exact (not_conflict_of_match s hw hn hc rot geo cert).elim
  | support listed _ => exact Or.inr listed
  | angleLocal listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (angleLocal_geometry listed)
      obtain ⟨hv, hf⟩ := Bool.and_eq_true_iff.mp geo
      exact (PackedCorners.twelve_impossible s hw hv (checkRotation_sound rot).2 hf cert).elim
  | gram listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gram_geometry listed)
      exact (not_gramVecInfeasible_of_checked_match s hw hc rot geo range.1 range.2
        (gramVec_of_gram cert)).elim
  | gramv listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gramv_geometry listed)
      exact (not_gramVecInfeasible_of_checked_match s hw hc rot geo range.1 range.2 cert).elim
  | gramo listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gramo_geometry listed)
      exact (not_gramOrientInfeasible_of_match s hw hn hc rot geo range.1 range.2 cert).elim
  | gramp listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gramp_geometry listed)
      exact (not_gramOrientInfeasible_of_match s hw hn hc rot geo range.1 range.2 cert).elim
  | near12 listed cert =>
      obtain ⟨_, w, hw, rot, geo⟩ := matchGeometry (near12_geometry listed)
      obtain ⟨_, ho, hg⟩ := exists_oriented_gramSat_of_checked_match s hw hn hc rot geo range.1 range.2
      have hd := (checkRotation_sound rot).1
      have hfit := hd.order.trans_le hd.fits
      obtain ⟨a, ha⟩ := near_assignment_of_gramNear cert (s.rotation_facts hw).1.1 hfit ho hg
      have heq := (s.rotation_facts hw).2.1
      have hcongr := congruent_twelve_of_nearCandN hfit (s.rotation_facts hw).1.1
        (heq ▸ s.competitive) (a := a) ha
      exact (s.not_candidate ((s.congruent_inRotation w).trans hcongr)).elim
  | subgraph hit => exact (DirectSubgraphs.Order12.impossible s he hm hit).elim
  | faceCase hit =>
      obtain ⟨row, hrow⟩ := hit
      have hindex := DirectSubgraphs.Order12Faces.index_of_find? hrow
      exact (row.impossible_of_packed_leaf s hn hc he (hindex.symm ▸ hm)
        (DirectSubgraphs.Order12.coherence_mem s.packing.property.1 s.competitive)).elim
  | terminal hrow =>
      have hterminal : LeafIsoAt tab12 s.walk.length l Terminal.Twelve.index := by
        simpa only [LeafIsoAt, Terminal.Twelve.entry_eq, hrow] using hm
      exact (s.not_candidate (Terminal.Twelve.congruent_of_packed_terminal s he hterminal)).elim

end LinePackings.TwelvePeelingCounterexample
