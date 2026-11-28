module

public import LinePackings.Geometry.Peeling.LargePeelingSelection
public import LinePackings.Census.PackedDiskBridge.Replay
public import LinePackings.Certificates.Cases.Order11.Classification
import LinePackings.Certificates.GeometryTables.Order11
import LinePackings.Certificates.Angles.PackingBounds
import LinePackings.Certificates.Direct.Order11
import LinePackings.Certificates.Geometry.CaseRealization
import LinePackings.Certificates.Geometry.GramParameters
import LinePackings.Certificates.Geometry.IsolatedFace11
import LinePackings.Certificates.Geometry.Perimeter
import LinePackings.Certificates.Geometry.PlacementSelection
import LinePackings.Certificates.Geometry.RotationTerminalMatch
import LinePackings.DimensionThree.Eleven.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Eleven-line exclusions on the selected packing's own terminal disk -/

public section
namespace LinePackings.ElevenPeelingCounterexample
open Census Census.PackedDisk Census.PackedDiskBridge Certificates LinePackings.Certificates.Map
open Certificates.GeometryTables.Order11

/-- Apart from the stress rows, a matched case either contradicts the
geometry or forces the unique two-ring configuration. -/
theorem mem_stress_rows_of_packed_leaf {r : ℝ} (hr : IsRoot11 r)
    (s : ElevenPeelingCounterexample r) {l : PS} {i : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab11 s.walk.length l i) (hi : i < ntab11) :
    i ∈ stressIdx11 ∨ i ∈ supportIdx11 := by
  have hN : 0 < 11 := by decide
  have hn : 11 ≤ 12 := by decide
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 69/100).trans
    (eleven_coherence_gt_69_div_100 _ s.packing.property.1)
  have range := inGramRange_eleven s.packing.property.1 hr s.competitive
  have matchGeometry {need : GeometryTables.Need} (g : ∃ e,
      decodeRotation? 11 (entry tab11 i) = some e ∧ checkRotation 11 (entry tab11 i) e = true ∧
        GeometryTables.extra hN (entry tab11 i) e need = true) :=
    exists_packedRotationMatch_of_geometry s hn hc he hm g
  have rangeFour {e : CatalogueRotation 11} {w : RotationWitness 11}
      (hw : w.Matches e s.walk.length s.leaf.state)
      (rot : checkRotation 11 (entry tab11 i) e = true) (cycle : NegCycle4 (entry tab11 i)) :=
    inGramRange_eleven_four s.packing.property.1
      (s.sq_le_half_of_negCycle4 hw (checkRotation_sound rot).1 hc cycle)
  have special {e : CatalogueRotation 11} {w : RotationWitness 11}
      (hw : w.Matches e s.walk.length s.leaf.state)
      (rot : checkRotation 11 (entry tab11 i) e = true)
      (geo : GeometryTables.extra hN (entry tab11 i) e .oriented = true)
      (cycle : NegCycle4 (entry tab11 i)) :
      (nv (entry tab11 i) < 11 → ¬ GramNoRoom gpar11c (entry tab11 i)) ∧
        ¬ GramNoPlace gpar11c 11 (entry tab11 i) ∧ ¬ GramMotion gpar11c (entry tab11 i) := by
    have r4 := rangeFour hw rot cycle
    obtain ⟨_, ho, hg⟩ := exists_oriented_gramSat_of_checked_match s hw hn hc rot geo r4.1 r4.2
    exact s.rotation_special_exclusions hw (checkRotation_sound rot).1 hn
      ((s.rotation_facts hw).2.1 ▸ hc) ho hg
  cases classify11 i hi with
  | perim listed cert =>
      obtain ⟨e, _, hw, rot, _⟩ := matchGeometry (perim_geometry listed)
      obtain ⟨hd, hf⟩ := checkRotation_sound rot
      exact (s.not_perimeter hw hd hf (CatalogueRotation.dartFaces_words hn e) hc
        (fun h => False.elim ((by decide : ¬ 11 ≤ 10) h)) cert).elim
  | iso listed _ => exact (s.not_mem_isoIdx11 he hm listed).elim
  | stress listed _ => exact Or.inl listed
  | orient listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (orient_geometry listed)
      exact (not_conflict_of_match s hw hn hc rot geo cert).elim
  | support listed _ => exact Or.inr listed
  | angleLocal listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (angleLocal_geometry listed)
      obtain ⟨hv, hf⟩ := Bool.and_eq_true_iff.mp geo
      exact (PackedCorners.eleven_impossible hr s hw hv (checkRotation_sound rot).2 hf cert).elim
  | anglecLocal listed cycle cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (anglecLocal_geometry listed)
      obtain ⟨hd, ho⟩ := checkRotation_sound rot
      obtain ⟨hv, hf⟩ := Bool.and_eq_true_iff.mp geo
      exact (PackedCorners.eleven_four_impossible s hw hd cycle hv ho hf cert).elim
  | gram listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gram_geometry listed)
      exact (not_gramVecInfeasible_of_checked_match s hw hc rot geo range.1 range.2
        (gramVec_of_gram cert)).elim
  | gramc listed cycle cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gramc_geometry listed)
      have r4 := rangeFour hw rot cycle
      exact (not_gramVecInfeasible_of_checked_match s hw hc rot geo r4.1 r4.2
        (gramVec_of_gram cert)).elim
  | gramv listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gramv_geometry listed)
      exact (not_gramVecInfeasible_of_checked_match s hw hc rot geo range.1 range.2 cert).elim
  | gramvc listed cycle cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gramvc_geometry listed)
      have r4 := rangeFour hw rot cycle
      exact (not_gramVecInfeasible_of_checked_match s hw hc rot geo r4.1 r4.2 cert).elim
  | gramo listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gramo_geometry listed)
      exact (not_gramOrientInfeasible_of_match s hw hn hc rot geo range.1 range.2 cert).elim
  | gramoc listed cycle cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gramoc_geometry listed)
      have r4 := rangeFour hw rot cycle
      exact (not_gramOrientInfeasible_of_match s hw hn hc rot geo r4.1 r4.2 cert).elim
  | roomc listed missing cycle cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (roomc_geometry listed)
      exact ((special hw rot geo cycle).1 missing cert).elim
  | noplacec listed cycle cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (noplacec_geometry listed)
      exact ((special hw rot geo cycle).2.1 cert).elim
  | grampc listed cycle cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (grampc_geometry listed)
      have r4 := rangeFour hw rot cycle
      exact (not_gramOrientInfeasible_of_match s hw hn hc rot geo r4.1 r4.2 cert).elim
  | subgraph hit => exact (DirectSubgraphs.Order11.impossible hr s he hm hit).elim
  | terminal hrow =>
      have hterminal : LeafIsoAt tab11 s.walk.length l Terminal.Eleven.index := by
        simpa only [LeafIsoAt, Terminal.Eleven.entry_eq, hrow] using hm
      exact (s.not_candidate (Terminal.Eleven.realization_of_packed_terminal s hr he hterminal).2).elim

end LinePackings.ElevenPeelingCounterexample
