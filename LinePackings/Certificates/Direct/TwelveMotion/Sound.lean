module

public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Geometry.RotationMatch
public import LinePackings.Constructions
import LinePackings.Certificates.Direct.Selected
import LinePackings.Certificates.Geometry.GramParameters
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # A checked motion tree excludes the actual twelve-line local minimum -/

public section
namespace LinePackings.Certificates.Direct.TwelveMotion
open Census Census.PackedDisk Census.PackedDiskBridge RankThreeGram

theorem motion_impossible_on_packed_leaf {cap index : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} {tab : List ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab s.walk.length l index)
    {e : CatalogueRotation 12} (rotation : checkRotation 12 (entry tab index) e = true)
    (plan : MotionPlan 12) (bounds : ScaledIntervals.Bounds)
    (low : (ScaledIntervals.interval bounds).1 ≤ 181/250)
    (high : 209563985594473/281474976710656 ≤ (ScaledIntervals.interval bounds).2)
    (checked : plan.Valid e bounds) : False := by
  have hlo := twelve_coherence_gt_181_div_250 _ s.packing.property.1
  have hp : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans hlo
  have range := inGramRange_twelve s.packing.property.1 s.competitive
  have contains : Contains bounds (coherence s.packing.val) := by
    apply DirectSubgraphs.mem_of_window low high
    · simpa only [Rat.cast_div, Rat.cast_ofNat] using hlo.le
    · rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 281474976710656)).mpr
      have h := range.2
      change (281474976710656 : ℝ) * coherence s.packing.val ≤ 209563985594473 at h
      simpa only [mul_comm] using h
  obtain ⟨_, _, hmatch⟩ := s.exists_packedRotationMatch le_rfl hp he hm rotation
  exact plan.impossible s hmatch contains hp checked

/-- Check a motion or Gram exclusion on a shorter interval when the packing
has the required upper bound on its coherence. -/
theorem motion_impossible_on_packed_leaf_of_window {cap index : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} {tab : List ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab s.walk.length l index)
    {e : CatalogueRotation 12} (rotation : checkRotation 12 (entry tab index) e = true)
    (plan : MotionPlan 12) (bounds : ScaledIntervals.Bounds) {upper : ℚ}
    (low : (ScaledIntervals.interval bounds).1 ≤ 181/250)
    (high : upper ≤ (ScaledIntervals.interval bounds).2)
    (hupper : coherence s.packing.val ≤ (upper : ℝ))
    (checked : plan.Valid e bounds) : False := by
  have hl := twelve_coherence_gt_181_div_250 _ s.packing.property.1
  have hp : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans hl
  have contains : Contains bounds (coherence s.packing.val) := by
    apply DirectSubgraphs.mem_of_window low high
    · simpa only [Rat.cast_div, Rat.cast_ofNat] using hl.le
    · exact hupper
  obtain ⟨_, _, hmatch⟩ := s.exists_packedRotationMatch le_rfl hp he hm rotation
  exact plan.impossible s hmatch contains hp checked

end LinePackings.Certificates.Direct.TwelveMotion
