module

public import LinePackings.DimensionThree.Eight.CatalogueRealizations
public import LinePackings.Census.EightCatalogueCycleFive
import LinePackings.Census.PackedDiskBridge.EightWholeCensus

/-! # Full catalogue coverage for a selected eight-line nonmember -/

public section

namespace LinePackings

/-- The entire cycle-five branch gives one specific signed map on the same
packing, with the strict off-diagonal noncontacts supplied by realization. -/
theorem EightCounterexample.cycle_five_catalogue_match {r : ℝ} (chosen : EightCounterexample r)
    (hcycle : chosen.walk.length = 5) :
    ∃ (w : Census.EightCatalogueWitness) (entry : Census.EightCatalogueCase),
      Census.eightCatalogue[w.which]? = some entry ∧ entry.key = "8 bcd,aef,afg,agh,bGH,bHc,cEd,dEF" ∧
      w.Matches entry 5 chosen.leaf.state ∧
      RealizesSignedGraph (fun i => signValue (w.switches i) • chosen.leaf.indexed.val (w.permutation i))
        (coherence chosen.packing.val) entry.pattern := by
  have hpath := chosen.leaf.reachable
  have hpath' : Relation.ReflTransGen (FiniteSearch.Step Census.terminal (Census.children ⟨8,5,8⟩ 5))
      (Census.initial 5) chosen.leaf.state := by
    simpa only [hcycle] using hpath
  obtain ⟨w,entry,he,hkey,hw⟩ := Census.eight_catalogue_cycle_five_matches hpath' chosen.leaf.terminal
  exact ⟨w,entry,he,hkey,hw,chosen.leaf.realizes_catalogue_match (by simpa only [hcycle] using hw)⟩

/-- The original selected packing produces a checked catalogue member under
signed relabelling, on its own reachable terminal state. -/
theorem EightCounterexample.catalogue_match {r : ℝ} (chosen : EightCounterexample r) :
    ∃ (w : Census.EightCatalogueWitness) (entry : Census.EightCatalogueCase),
      Census.eightCatalogue[w.which]? = some entry ∧
      w.Matches entry chosen.walk.length chosen.leaf.state ∧
      RealizesSignedGraph (fun i => signValue (w.switches i) • chosen.leaf.indexed.val (w.permutation i))
        (coherence chosen.packing.val) entry.pattern := by
  obtain ⟨w, entry, hentry, hm⟩ :=
    Census.PackedDiskBridge.eight_catalogue_witness chosen
  exact ⟨w, entry, hentry, hm, chosen.leaf.realizes_catalogue_match hm⟩

end LinePackings
