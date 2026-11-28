module

public import LinePackings.Census.PrunedPeelingCount
public import LinePackings.Census.StateFromFaces
public import LinePackings.Census.MarkedHistoryCoverage
public import LinePackings.Census.PackedCatalogueHints

/-! # Accounting for a pruned subtree by distinct, directly replayed marked histories -/

@[expose] public section
namespace LinePackings.Census

/-- The upper bound comes from the pruned streaming computation. Distinct
checked histories attain it, so every eligible terminal passes its own match. -/
theorem match_of_pruned_markings {b : Bounds} {cycle depth count : ℕ} {s t : RawState}
    {accept : RawState → Bool} {histories : List (List (List ℕ))} {marked : List RawState}
    (hcount : PeelingCount.prunedFrom b cycle depth s = some count)
    (hreplay : replayMarkedHistories b cycle s accept histories = some marked)
    (hn : count ≤ histories.length)
    (ht : FiniteSearch.EligibleFrom terminal (children b cycle) (fun x => !failsCornerWeight cycle x) s t) :
    accept t = true := by
  obtain ⟨upper,hcard,hcover⟩ := PeelingCount.finite_cover_of_prunedFrom hcount
  obtain ⟨hnodup,hlen,hmarked⟩ := replayMarkedHistories_sound hreplay
  have hsub : marked.toFinset ⊆ upper := fun x hx =>
    hcover x (hmarked x (List.mem_toFinset.mp hx)).1
  have hle : upper.card ≤ marked.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup,hlen]
    exact hcard.trans hn
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  have hm := hcover t ht
  rw [← heq] at hm
  exact (hmarked t (List.mem_toFinset.mp hm)).2

end LinePackings.Census
