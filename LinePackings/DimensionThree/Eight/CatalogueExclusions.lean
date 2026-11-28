module

public import LinePackings.DimensionThree.Eight.CapCases
public import LinePackings.DimensionThree.Eight.SharedGramExclusions
public import LinePackings.DimensionThree.Eight.GroundedCases
public import LinePackings.DimensionThree.Eight.CatalogueCoverage
public import LinePackings.DimensionThree.Eight.CatalogueAngleExclusions
public import LinePackings.DimensionThree.Eight.AngleFrameExclusion

/-! # The checked graph resolutions on the selected packing -/

@[expose] public section

namespace LinePackings

def eightCheckedGraphCases : List ℕ :=
  EightCapCases.indices ++ ((List.finRange 6).map eightAngleCatalogueIndex ++
    (EightGramObstructions.hits.map PackedGram.Hit.index ++
    (EightAngleFrameCase.indices ++ EightGroundedCases.indices)))

/-- Each of the 86 indices occurs in exactly one resolution list. -/
theorem eight_checked_graph_cases_perm :
    eightCheckedGraphCases.Perm (List.range Census.eightCatalogue.size) := by decide +kernel

theorem eight_checked_graph_case_count : eightCheckedGraphCases.length = 86 := by
  have hsize : Census.eightCatalogue.size = 86 := by decide +kernel
  simpa only [List.length_range, hsize] using eight_checked_graph_cases_perm.length_eq

/-- Every index in the checked catalogue has a resolution on the selected packing. -/
theorem mem_eightCheckedGraphCases (i : Fin Census.eightCatalogue.size) :
    i.val ∈ eightCheckedGraphCases := by
  exact eight_checked_graph_cases_perm.mem_iff.mpr (List.mem_range.mpr i.isLt)

theorem EightCounterexample.checked_graph_case_impossible {r : ℝ} (chosen : EightCounterexample r)
    (hr : IsRoot8 r) {w : Census.EightCatalogueWitness} {entry : Census.EightCatalogueCase}
    (hentry : Census.eightCatalogue[w.which]? = some entry)
    (hmatch : w.Matches entry chosen.walk.length chosen.leaf.state)
    (hchecked : w.which ∈ eightCheckedGraphCases) : False := by
  simp only [eightCheckedGraphCases,List.mem_append] at hchecked
  rcases hchecked with hcap | hangle | hgram | hguide | hstress
  · exact EightCapCases.impossible chosen hr hentry hmatch hcap
  · obtain ⟨i,_,hi⟩ := List.mem_map.mp hangle
    exact chosen.leaf.catalogue_angle_impossible i (hi.symm ▸ hentry) hmatch
  · obtain ⟨hit, hmem, hi⟩ := List.mem_map.mp hgram
    exact EightGramObstructions.impossible chosen hr hentry hmatch hmem hi
  · exact EightAngleFrameCase.impossible chosen hr hentry hmatch hguide
  · exact EightGroundedCases.impossible chosen hr hentry hmatch hstress

/-- A selected nonmember would have to realize a key outside the checked list. -/
theorem EightCounterexample.catalogue_match_outside_checked_graph_cases {r : ℝ}
    (chosen : EightCounterexample r) (hr : IsRoot8 r) :
    ∃ (w : Census.EightCatalogueWitness) (entry : Census.EightCatalogueCase),
      Census.eightCatalogue[w.which]? = some entry ∧
      w.Matches entry chosen.walk.length chosen.leaf.state ∧
      RealizesSignedGraph (fun i => signValue (w.switches i) • chosen.leaf.indexed.val (w.permutation i))
        (coherence chosen.packing.val) entry.pattern ∧ w.which ∉ eightCheckedGraphCases := by
  obtain ⟨w,entry,hentry,hmatch,hreal⟩ := chosen.catalogue_match
  exact ⟨w,entry,hentry,hmatch,hreal,chosen.checked_graph_case_impossible hr hentry hmatch⟩

/-- A selected competitive nonmember would realize an excluded catalogue case. -/
theorem EightCounterexample.impossible {r : ℝ} (chosen : EightCounterexample r)
    (hr : IsRoot8 r) : False := by
  obtain ⟨w, entry, hentry, hmatch, _⟩ := chosen.catalogue_match
  have hi : w.which < Census.eightCatalogue.size := (Array.getElem?_eq_some_iff.mp hentry).1
  exact chosen.checked_graph_case_impossible hr hentry hmatch (mem_eightCheckedGraphCases ⟨w.which, hi⟩)

/-- A competitive eight-line configuration belongs to the prescribed Gram class. -/
theorem gramMatches_gram8_of_coherence_le {r : ℝ} (hr : IsRoot8 r) (X : Configuration 3 8)
    (hunit : ∀ i, ‖X i‖ = 1) (hcoh : coherence X ≤ r) : GramMatches X (gram8 r) := by
  by_contra h
  have hne : ({Y : Configuration 3 8 | (∀ i, ‖Y i‖ = 1) ∧ coherence Y ≤ r} \
      {Y | GramMatches Y (gram8 r)}).Nonempty :=
    ⟨X, ⟨hunit, hcoh⟩, h⟩
  obtain ⟨chosen⟩ := exists_eight_counterexample_peeling_leaf hr hne
  exact chosen.impossible hr

end LinePackings
