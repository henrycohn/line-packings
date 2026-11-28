module

public import LinePackings.Certificates.Direct.Order10.Witnesses
public import LinePackings.Certificates.Direct.Selected
public import LinePackings.Constructions
import LinePackings.DimensionThree.Ten.CoherenceBound
import Mathlib.Tactic.Linarith

/-! # Direct Gram exclusions for competitive ten-line packings -/

public section

namespace LinePackings.DirectSubgraphs.Order10
open Census Census.PackedDisk Census.PackedDiskBridge Certificates

theorem coherence_mem {X : Configuration 3 10} (hX : ∀ i, ‖X i‖ = 1)
    (h : coherence X ≤ coherence10) :
    RationalBounds.Mem (ScaledIntervals.interval bounds) (coherence X) := by
  apply mem_of_window (l := 13/20) (u := 686141/1000000) (by decide +kernel) (by decide +kernel)
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (ten_coherence_gt_13_div_20 X hX).le
  · have hs : Real.sqrt 33 < 5744564 / 1000000 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    simp only [Rat.cast_div, Rat.cast_ofNat]
    unfold coherence10 at h
    linarith only [hs, h]

theorem not_packedContacts {i : ℕ} {X : Configuration 3 10}
    (hit : covered batches i = true) (hcompetitive : coherence X ≤ coherence10) :
    ¬ PackedContacts X (entry tab10 i) := by
  intro H
  exact not_carriesDarts_of_covered hit H.packing (coherence_mem H.packing.1 hcompetitive)
    (carriesDarts_of_packedContacts (by decide) H)

theorem impossible {cap i : ℕ} {K : Set (Configuration 3 10)}
    (s : SelectedPeeling 10 cap coherence10 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab10 s.walk.length l i) (hit : covered batches i = true) : False :=
  impossible_of_packed_leaf s (by decide) he hm hit (coherence_mem s.packing.property.1 s.competitive)

end LinePackings.DirectSubgraphs.Order10
