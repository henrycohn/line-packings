module

public import LinePackings.Geometry.Peeling.LargePeelingSelection
public import LinePackings.Census.PackedDiskBridge.Replay
public import LinePackings.Certificates.Cases.Order10.Classification
import LinePackings.Certificates.GeometryTables.Order10
import LinePackings.Certificates.Angles.PackingBounds
import LinePackings.Certificates.Direct.FaceLeaf
import LinePackings.Certificates.Direct.Order10
import LinePackings.Certificates.Geometry.CaseRealization
import LinePackings.Certificates.Geometry.GramParameters
import LinePackings.Certificates.Geometry.IsolatedFace10
import LinePackings.Certificates.Geometry.NearCandidatesTen
import LinePackings.Certificates.Geometry.Perimeter
import LinePackings.Certificates.Geometry.PlacementSelection
import LinePackings.DimensionThree.Ten.CoherenceBound
import LinePackings.DimensionThree.Ten.Parameters
import Mathlib.Tactic.Linarith

/-! # Ten-line exclusions on the selected packing's own terminal disk -/

public section
namespace LinePackings.TenPeelingCounterexample
open Census Census.PackedDisk Census.PackedDiskBridge Certificates LinePackings.Certificates.Map
open Certificates.GeometryTables.Order10

private theorem coherence10_le_sqrt_two_div_two : coherence10 ≤ Real.sqrt 2 / 2 := by
  refine coherence10_bounds.2.le.trans ?_
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- A ten-line counterexample can match only a stress or support row. A
near-core match already puts the packing in the entire closed ten-line family. -/
theorem mem_stress_rows_of_packed_leaf (s : TenPeelingCounterexample) {l : PS} {i : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab10 s.walk.length l i) (hi : i < ntab10) :
    i ∈ stressIdx10 ∨ i ∈ supportIdx10 := by
  have hN : 0 < 10 := by decide
  have hn : 10 ≤ 12 := by decide
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 13/20).trans
    (ten_coherence_gt_13_div_20 _ s.packing.property.1)
  have range := inGramRange_ten s.packing.property.1 s.competitive
  have matchGeometry {need : GeometryTables.Need} (g : ∃ e,
      decodeRotation? 10 (entry tab10 i) = some e ∧ checkRotation 10 (entry tab10 i) e = true ∧
        GeometryTables.extra hN (entry tab10 i) e need = true) :=
    exists_packedRotationMatch_of_geometry s hn hc he hm g
  have excludeVec {e : CatalogueRotation 10} {w : RotationWitness 10}
      (hw : w.Matches e s.walk.length s.leaf.state)
      (rot : checkRotation 10 (entry tab10 i) e = true)
      (geo : GeometryTables.extra hN (entry tab10 i) e .sectors = true) :
      ¬ GramVecInfeasible gpar10 (entry tab10 i) :=
    not_gramVecInfeasible_of_checked_match s hw hc rot geo range.1 range.2
  have excludeOrient {e : CatalogueRotation 10} {w : RotationWitness 10}
      (hw : w.Matches e s.walk.length s.leaf.state)
      (rot : checkRotation 10 (entry tab10 i) e = true)
      (geo : GeometryTables.extra hN (entry tab10 i) e .oriented = true) :=
    not_gramOrientInfeasible_of_match s hw hn hc rot geo range.1 range.2
  have orientedGram {e : CatalogueRotation 10} {w : RotationWitness 10}
      (hw : w.Matches e s.walk.length s.leaf.state)
      (rot : checkRotation 10 (entry tab10 i) e = true)
      (geo : GeometryTables.extra hN (entry tab10 i) e .oriented = true) :
      ∃ b, Realizes true (entry tab10 i) (orientRows b (mapCoordinates (s.inRotation w))) ∧
        GramSat gpar10 (entry tab10 i) (coherence (s.inRotation w)) (mapGram (s.inRotation w)) :=
    exists_oriented_gramSat_of_checked_match s hw hn hc rot geo range.1 range.2
  have special {e : CatalogueRotation 10} {w : RotationWitness 10}
      (hw : w.Matches e s.walk.length s.leaf.state)
      (rot : checkRotation 10 (entry tab10 i) e = true)
      (geo : GeometryTables.extra hN (entry tab10 i) e .oriented = true) :
      (nv (entry tab10 i) < 10 → ¬ GramNoRoom gpar10 (entry tab10 i)) ∧
        ¬ GramNoPlace gpar10 10 (entry tab10 i) ∧ ¬ GramMotion gpar10 (entry tab10 i) := by
    obtain ⟨_, ho, hg⟩ := orientedGram hw rot geo
    exact s.rotation_special_exclusions hw (checkRotation_sound rot).1 hn
      ((s.rotation_facts hw).2.1 ▸ hc) ho hg
  cases classify10 i hi with
  | perim listed cert =>
      obtain ⟨e, _, hw, rot, _⟩ := matchGeometry (perim_geometry listed)
      obtain ⟨hd, hf⟩ := checkRotation_sound rot
      exact (s.not_perimeter hw hd hf (CatalogueRotation.dartFaces_words hn e) hc
        (fun _ => coherence10_le_sqrt_two_div_two) cert).elim
  | iso listed _ => exact (s.not_mem_isoIdx10 he hm listed).elim
  | stress listed _ => exact Or.inl listed
  | orient listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (orient_geometry listed)
      exact (not_conflict_of_match s hw hn hc rot geo cert).elim
  | support listed _ => exact Or.inr listed
  | angleLocal listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (angleLocal_geometry listed)
      obtain ⟨hv, hf⟩ := Bool.and_eq_true_iff.mp geo
      exact (PackedCorners.ten_impossible s hw hv (checkRotation_sound rot).2 hf cert).elim
  | gram listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gram_geometry listed)
      exact (excludeVec hw rot geo (gramVec_of_gram cert)).elim
  | gramv listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gramv_geometry listed)
      exact (excludeVec hw rot geo cert).elim
  | gramo listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gramo_geometry listed)
      exact (excludeOrient hw rot geo cert).elim
  | room listed missing cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (room_geometry listed)
      exact ((special hw rot geo).1 missing cert).elim
  | noplace listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (noplace_geometry listed)
      exact ((special hw rot geo).2.1 cert).elim
  | gramp listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (gramp_geometry listed)
      exact (excludeOrient hw rot geo cert).elim
  | near10 listed cert =>
      obtain ⟨_, w, hw, rot, geo⟩ := matchGeometry (near10_geometry listed)
      obtain ⟨_, ho, hg⟩ := orientedGram hw rot geo
      have hd := (checkRotation_sound rot).1
      obtain ⟨θ, φ, hpar, hcongr⟩ := mem_ten_family_of_gramNear cert
        (s.rotation_facts hw).1.1 ((s.rotation_facts hw).2.1 ▸ s.competitive)
        (hd.order.trans_le hd.fits) ho hg
      exact (s.not_candidate ⟨θ, φ, hpar, (s.congruent_inRotation w).trans hcongr⟩).elim
  | motion listed cert =>
      obtain ⟨_, _, hw, rot, geo⟩ := matchGeometry (motion_geometry listed)
      exact ((special hw rot geo).2.2 cert).elim
  | subgraph hit => exact (DirectSubgraphs.Order10.impossible s he hm hit).elim
  | faceCase hit =>
      obtain ⟨row, hrow⟩ := hit
      have hindex := DirectSubgraphs.Order10Faces.index_of_find? hrow
      exact (row.impossible_of_packed_leaf s hn hc he (hindex.symm ▸ hm)
        (DirectSubgraphs.Order10.coherence_mem s.packing.property.1 s.competitive)).elim

end LinePackings.TenPeelingCounterexample
