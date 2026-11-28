module

public import LinePackings.DimensionThree.Eleven.CatalogueExclusions
public import LinePackings.Certificates.Direct.Order11.Bank
public import LinePackings.Certificates.Direct.FaceGroupIndices
public import LinePackings.Certificates.Geometry.SphericalStressBank
public import LinePackings.DimensionThree.Eleven.StressFallbacks
import LinePackings.Certificates.Map.CoverSound
import LinePackings.Certificates.Direct.FaceLeaf
import LinePackings.Certificates.Direct.Order11
import LinePackings.Certificates.Geometry.CaseRealization
import LinePackings.Certificates.GeometryTables.Order11
import LinePackings.Geometry.Contact.ContactGirth
import Mathlib.Tactic.NormNum

/-! # Applying the stress and ordered-face rows to an eleven-line packing -/

public section
namespace LinePackings.ElevenPeelingCounterexample
open Census Census.PackedDisk Census.PackedDiskBridge Certificates LinePackings.Certificates.Map
open Certificates.GeometryTables.Order11 Certificates.StressFallback11

@[expose] def stressRouteIndices (bank : List (Schur.Bank 11 tab11))
    (faces : Array (List (DirectSubgraphs.FaceCase 11 DirectSubgraphs.Order11.bounds tab11))) : List ℕ :=
  (bank.flatMap fun block => block.rows.map Prod.fst) ++
    (orientationIndices ++ (isolatedIndices ++ (angleIndices ++
      (angleFourIndices ++ DirectSubgraphs.faceGroupIndices faces ntab11))))

/-- The numerical cover suffices on the actual signed leaf of a selected
counterexample. Each bank entry provides its own arithmetic checks. -/
theorem stress_row_impossible_of_cover
    (bank : List (Schur.Bank 11 tab11))
    (faces : Array (List (DirectSubgraphs.FaceCase 11 DirectSubgraphs.Order11.bounds tab11)))
    (cover : maskL (stressIdx11 ++ supportIdx11) = maskL (stressRouteIndices bank faces))
    {r : ℝ} (hr : IsRoot11 r) (s : ElevenPeelingCounterexample r)
    {l : PS} {i : ℕ} (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab11 s.walk.length l i)
    (hit : i ∈ stressIdx11 ∨ i ∈ supportIdx11) : False := by
  have hn : 11 ≤ 12 := by decide
  have hN : 0 < 11 := by decide
  have hl : 1/2 < coherence s.packing.val :=
    half_lt_coherence_of_seven_le (by decide) _ s.packing.property.1
  have hu : coherence s.packing.val < 3/4 := s.competitive.trans_lt (hr.2.1.trans (by norm_num))
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 1/2).trans hl
  have bit := (testBit_maskL _ i).mpr (List.mem_append.mpr hit)
  rw [cover] at bit
  have covered := (testBit_maskL (stressRouteIndices bank faces) i).mp bit
  simp only [stressRouteIndices, List.mem_append] at covered
  rcases covered with hs | ho | hi | ha | ha | hf
  · have geometry := hit.elim (fun h => stress_geometry h) (fun h => support_geometry h)
    obtain ⟨_, _, hw, rot, geo⟩ := exists_packedRotationMatch_of_geometry s hn hc he hm geometry
    exact Schur.impossible_of_covered bank ((Schur.covered_iff_mem_indices bank _).mpr hs)
      s hw hn hl hu rot geo
  · exact s.fallback_row_impossible hr he hm (Or.inl ho)
  · exact s.fallback_row_impossible hr he hm (Or.inr (Or.inl hi))
  · exact s.fallback_row_impossible hr he hm (Or.inr (Or.inr (Or.inl ha)))
  · exact s.fallback_row_impossible hr he hm (Or.inr (Or.inr (Or.inr ha)))
  · obtain ⟨row, checked⟩ := DirectSubgraphs.mem_faceGroupIndices_iff.mp hf
    have index := DirectSubgraphs.index_of_findFaceCase? checked
    exact row.impossible_of_packed_leaf s hn hc he (index.symm ▸ hm)
      (DirectSubgraphs.Order11.coherence_mem s.packing.property.1 hr s.competitive)

end LinePackings.ElevenPeelingCounterexample
