module

public import LinePackings.DimensionThree.Eight.AngleFrameCase
import LinePackings.DimensionThree.Eight.CoherenceBound
import LinePackings.DimensionThree.Eight.CoherenceInterval

/-! # Identifying the optimizer in the last eight-line case -/

public section
namespace LinePackings.EightAngleFrameCase
open Census RankThreeGram

theorem impossible {r : ℝ} (chosen : EightCounterexample r) (hr : IsRoot8 r)
    {w : EightCatalogueWitness} {e : EightCatalogueCase}
    (hentry : eightCatalogue[w.which]? = some e)
    (hm : w.Matches e chosen.walk.length chosen.leaf.state) (hi : w.which ∈ indices) : False := by
  have hb := (Array.getElem?_eq_some_iff.mp hentry).1
  let i : Fin eightCatalogue.size := ⟨w.which,hb⟩
  have he : eightCatalogue[i.val] = e := Option.some.inj ((Array.getElem?_eq_getElem hb).symm.trans hentry)
  subst e
  apply impossible_of_mem_frames rows (i := i) hi chosen (w := w.rotation) (eight_matches_iff_rotation.mp hm)
  · change RationalBounds.Mem (ScaledIntervals.interval bounds) (coherence chosen.packing.val)
    rw [show ScaledIntervals.interval bounds = eightGramCoherenceInterval from by decide +kernel]
    exact eight_coherence_mem_gramInterval chosen.packing.property.1 hr chosen.competitive
  · exact (by norm_num : (0:ℝ) < 121/200).trans
      (eight_coherence_gt_121_div_200 _ chosen.packing.property.1)

  · intro _ l G hcong hG hcheck
    exact EightIsolationProposal.excludes_selected chosen hr ⟨l.permutation,l.switches⟩ hcong hG hcheck

end LinePackings.EightAngleFrameCase
