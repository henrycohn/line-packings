module

public import LinePackings.DimensionThree.Nine.AllCases
import LinePackings.DimensionThree.Nine.ShortestCycle
import LinePackings.Geometry.BoundedCornerWeights
import LinePackings.DimensionThree.Nine.CoherenceBound
import LinePackings.Census.NineFullCensus.Coverage
import Mathlib.Tactic.Linarith

/-! # Exhaustion of all competitive nine-line configurations -/

public section
namespace LinePackings
open Census

/-- A selected nonmember would yield a terminal disk with corner weight greater
than ten at every used vertex. Every such disk realizes an excluded catalogue entry. -/
theorem NinePeelingCounterexample.impossible {r : ℝ} (s : NinePeelingCounterexample r)
    (hr : IsRoot9 r) : False := by
  have he := s.shortest_length_eq_four hr
  have path : Relation.ReflTransGen (FiniteSearch.Step terminal (children ⟨9, 5, 7⟩ 4))
      (initial 4) s.leaf.state := by
    simpa only [he] using s.leaf.reachable
  rcases NineFullCensus.Coverage.all path s.leaf.terminal with ⟨v, hv, hw⟩ | ⟨w, i, hm⟩
  · have half : 1 / 2 < coherence s.packing.val :=
      (by norm_num : (1 / 2 : ℝ) < 63 / 100).trans
        (nine_coherence_gt_63_div_100 _ s.packing.property.1)
    have lower := s.leaf.ten_lt_weight_of_half_lt half s.stars (v := v) (by simpa only [he] using hv)
    have weight_eq := congrArg (fun c => cornerWeight c s.leaf.state v) he
    exact hw.not_gt (lower.trans_eq weight_eq)
  · exact s.no_match hr (by simpa only [he] using hm)

/-- Every competitive unit configuration matches one of the two optimal Gram matrices. -/
theorem gramMatches_nine_of_coherence_le {r : ℝ} (hr : IsRoot9 r) (X : Configuration 3 9)
    (hunit : ∀ i, ‖X i‖ = 1) (hle : coherence X ≤ r) :
    GramMatches X (gram9a r) ∨ GramMatches X (gram9b r) := by
  by_contra h
  have hne : ({Y : Configuration 3 9 | (∀ i, ‖Y i‖ = 1) ∧ coherence Y ≤ r} \
      {Y | GramMatches Y (gram9a r) ∨ GramMatches Y (gram9b r)}).Nonempty :=
    ⟨X, ⟨hunit, hle⟩, h⟩
  obtain ⟨s⟩ := exists_nine_peeling_counterexample hr hne
  exact s.impossible hr

end LinePackings
