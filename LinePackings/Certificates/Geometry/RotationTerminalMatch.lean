module

public import LinePackings.Certificates.Geometry.RotationTerminalRelabel
public import LinePackings.Certificates.Geometry.RotationMatch
public import LinePackings.Certificates.Terminal.TwelveRealization
public import LinePackings.Certificates.Terminal.Twelve
public import LinePackings.Certificates.Terminal.Eleven
public import LinePackings.DimensionThree.Eleven.RingTerminal
import LinePackings.Geometry.Contact.ContactGirth
import Mathlib.Tactic.NormNum

/-! # The two terminal table entries on the selected geometric packing

The census labels refer to the disk of the same selected packing as the
geometric rigidity theorems. These conclusions include every realization of
the two terminal rows that can arise from the disk search.
-/

public section
namespace LinePackings.Certificates.Terminal
open Census Census.PackedDisk Census.PackedDiskBridge

namespace Eleven

theorem exists_match_of_packed {cap : ℕ} {r : ℝ} {S : Set (Configuration 3 11)}
    (s : SelectedPeeling 11 cap r S) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab11 s.walk.length l index) :
    ∃ w : RotationWitness 11, w.which = index ∧ w.Matches rotation s.walk.length s.leaf.state := by
  have hc : 0 < coherence s.packing.val := lt_trans (by norm_num : (0:ℝ) < 1/2)
    (half_lt_coherence_of_seven_le (by decide) _ s.packing.property.1)
  obtain ⟨w,hi,hw⟩ := s.exists_packedRotationMatch (by decide) hc he hm
    (e := rowRotation) ((congrArg (fun t => checkRotation 11 t rowRotation) entry_eq).trans check_rowRotation)
  exact ⟨w.after rowRelabelling,hi,matches_rotation_of_decode decode_row hw⟩

theorem realization_of_packed_terminal {cap : ℕ} {r : ℝ} {S : Set (Configuration 3 11)}
    (s : SelectedPeeling 11 cap r S) (hr : IsRoot11 r) {l : PS}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab11 s.walk.length l index) :
    coherence s.packing.val = r ∧ Congruent s.packing.val (elevenLines r) := by
  obtain ⟨_,_,hw⟩ := exists_match_of_packed s he hm
  exact realization_of_match s.leaf hr hw

end Eleven
namespace Twelve

theorem exists_match_of_packed {cap : ℕ} {r : ℝ} {S : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap r S) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l index) :
    ∃ w : RotationWitness 12, w.which = index ∧ w.Matches rotation s.walk.length s.leaf.state := by
  have hc : 0 < coherence s.packing.val := lt_trans (by norm_num : (0:ℝ) < 1/2)
    (half_lt_coherence_of_seven_le (by decide) _ s.packing.property.1)
  obtain ⟨w,hi,hw⟩ := s.exists_packedRotationMatch (by decide) hc he hm
    (e := rowRotation) ((congrArg (fun t => checkRotation 12 t rowRotation) entry_eq).trans check_rowRotation)
  exact ⟨w.after rowRelabelling,hi,matches_rotation_of_decode decode_row hw⟩

theorem congruent_of_packed_terminal {cap : ℕ} {r : ℝ} {S : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap r S) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l index) :
    Congruent s.packing.val rhombicuboctahedralLines := by
  obtain ⟨_,_,hw⟩ := exists_match_of_packed s he hm
  exact congruent_of_match s.leaf s.stars hw

end Twelve
end LinePackings.Certificates.Terminal
