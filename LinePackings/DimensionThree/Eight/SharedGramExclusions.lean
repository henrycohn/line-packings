module

public import LinePackings.DimensionThree.Eight.GramObstructions
public import LinePackings.DimensionThree.Eight.CatalogueRealizations
public import LinePackings.DimensionThree.Eight.CoherenceInterval
import LinePackings.Geometry.Peeling.SelectedRotationPacking

/-! # Applying shared partial graph obstructions to the eight-line catalogue -/

public section

namespace LinePackings.EightGramObstructions

private theorem agrees : hits.all (fun h => (Census.eightCatalogue[h.index]?).any (fun e =>
    decide (∀ i j : Fin 8, e.pattern i j = PackedGram.pattern h.edges i j))) = true := by
  decide +kernel

theorem impossible {r : ℝ} (chosen : EightCounterexample r) (hr : IsRoot8 r)
    {w : Census.EightCatalogueWitness} {entry : Census.EightCatalogueCase}
    (hentry : Census.eightCatalogue[w.which]? = some entry)
    (hmatch : w.Matches entry chosen.walk.length chosen.leaf.state)
    {hit : PackedGram.Hit} (hh : hit ∈ hits) (hi : hit.index = w.which) : False := by
  have same := List.all_eq_true.mp agrees _ hh
  simp only [hi, hentry, Option.any_some, decide_eq_true_eq] at same
  obtain ⟨hX,hcoh,he,_,_⟩ := chosen.rotation_facts (w := w.rotation) (entry := entry.rotation)
    (Census.eight_matches_iff_rotation.mp hmatch)
  have hu : ScaledIntervals.interval bounds = eightGramCoherenceInterval := by decide +kernel
  apply hit.impossible checked (List.all_eq_true.mp hits_valid _ hh) (chosen.inRotation w.rotation) hX
  · exact (funext (fun i => funext (same i))) ▸ he
  · rw [hu, hcoh]
    exact eight_coherence_mem_gramInterval chosen.packing.property.1 hr chosen.competitive

end LinePackings.EightGramObstructions
