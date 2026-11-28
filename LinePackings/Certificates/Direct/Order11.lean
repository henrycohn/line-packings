module

public import LinePackings.Certificates.Direct.Order11.Witnesses
public import LinePackings.Certificates.Direct.Selected
public import LinePackings.Constructions
import LinePackings.DimensionThree.Eleven.CoherenceBound

/-! # Direct Gram exclusions for competitive eleven-line packings -/

public section

namespace LinePackings.DirectSubgraphs.Order11
open Census Census.PackedDisk Census.PackedDiskBridge Certificates

theorem coherence_mem {X : Configuration 3 11} (hX : ∀ i, ‖X i‖ = 1)
    {r : ℝ} (hr : IsRoot11 r) (h : coherence X ≤ r) :
    RationalBounds.Mem (ScaledIntervals.interval bounds) (coherence X) := by
  apply mem_of_window (l := 69/100) (u := 714435/1000000) (by decide +kernel) (by decide +kernel)
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (eleven_coherence_gt_69_div_100 X hX).le
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using h.trans hr.2.1.le

theorem not_packedContacts {i : ℕ} {X : Configuration 3 11} {r : ℝ} (hr : IsRoot11 r)
    (hit : covered batches i = true) (hcompetitive : coherence X ≤ r) :
    ¬ PackedContacts X (entry tab11 i) := by
  intro H
  exact not_carriesDarts_of_covered hit H.packing (coherence_mem H.packing.1 hr hcompetitive)
    (carriesDarts_of_packedContacts (by decide) H)

theorem impossible {cap i : ℕ} {r : ℝ} (hr : IsRoot11 r) {K : Set (Configuration 3 11)}
    (s : SelectedPeeling 11 cap r K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab11 s.walk.length l i) (hit : covered batches i = true) : False :=
  impossible_of_packed_leaf s (by decide) he hm hit (coherence_mem s.packing.property.1 hr s.competitive)

end LinePackings.DirectSubgraphs.Order11
