module

public import LinePackings.Certificates.Direct.Order12.Witnesses
public import LinePackings.Certificates.Direct.Selected
public import LinePackings.Constructions
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.Linarith

/-! # Direct Gram exclusions for competitive twelve-line packings -/

public section

namespace LinePackings.DirectSubgraphs.Order12
open Census Census.PackedDisk Census.PackedDiskBridge Certificates

theorem coherence_mem {X : Configuration 3 12} (hX : ∀ i, ‖X i‖ = 1)
    (h : coherence X ≤ coherence12) :
    RationalBounds.Mem (ScaledIntervals.interval bounds) (coherence X) := by
  apply mem_of_window (l := 181/250) (u := 149/200) (by decide +kernel) (by decide +kernel)
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (twelve_coherence_gt_181_div_250 X hX).le
  · have hs : Real.sqrt 2 < 1133/800 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    simp only [Rat.cast_div, Rat.cast_ofNat]
    unfold coherence12 at h
    linarith only [hs, h]

theorem not_packedContacts {i : ℕ} {X : Configuration 3 12}
    (hit : covered batches i = true) (hcompetitive : coherence X ≤ coherence12) :
    ¬ PackedContacts X (entry tab12 i) := by
  intro H
  exact not_carriesDarts_of_covered hit H.packing (coherence_mem H.packing.1 hcompetitive)
    (carriesDarts_of_packedContacts (by decide) H)

theorem impossible {cap i : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l i) (hit : covered batches i = true) : False :=
  impossible_of_packed_leaf s (by decide) he hm hit (coherence_mem s.packing.property.1 s.competitive)

end LinePackings.DirectSubgraphs.Order12
