module

public import LinePackings.Census.EightCatalogueCycleFiveData
import LinePackings.Census.UnprunedCatalogue

/-! # All cycle-five leaves match the unique eight-line catalogue entry -/

public section

namespace LinePackings.Census

set_option maxRecDepth 10000 in
theorem eight_catalogue_cycle_five_checked :
    FiniteSearch.checkTree terminal (children ⟨8,5,8⟩ 5)
      (acceptsEightCatalogueMatch eightCatalogue eightCatalogueCycleFiveProposals 5)
      7 (initial 5) = true :=
  PeelingCount.checkTree_of_missedFrom
    (accept := acceptsEightCatalogueMatch eightCatalogue eightCatalogueCycleFiveProposals 5) (by decide +kernel)

private theorem cycle_five_proposals_index :
    eightCatalogueCycleFiveProposals.all (fun p => p.2.which == 79) = true := by
  decide +kernel

private theorem cycle_five_entry_key :
    (eightCatalogue[79]?.map EightCatalogueCase.key) = some "8 bcd,aef,afg,agh,bGH,bHc,cEd,dEF" := by
  decide +kernel

theorem eight_catalogue_cycle_five_matches {state : RawState}
    (hpath : Relation.ReflTransGen (FiniteSearch.Step terminal (children ⟨8,5,8⟩ 5))
      (initial 5) state) (hterminal : terminal state = true) :
    ∃ (w : EightCatalogueWitness) (entry : EightCatalogueCase),
      eightCatalogue[w.which]? = some entry ∧ entry.key = "8 bcd,aef,afg,agh,bGH,bHc,cEd,dEF" ∧
        w.Matches entry 5 state := by
  have hcheck := FiniteSearch.accept_of_checkTree eight_catalogue_cycle_five_checked hpath hterminal
  obtain ⟨p,hp,entry,hentry,hmatch⟩ := match_of_acceptsEightCatalogueMatch hcheck
  have hindex : p.2.which = 79 := beq_iff_eq.mp (List.all_eq_true.mp cycle_five_proposals_index _ hp)
  have hkey := cycle_five_entry_key
  rw [← hindex,hentry] at hkey
  exact ⟨p.2,entry,hentry,Option.some.inj hkey,hmatch⟩

end LinePackings.Census
