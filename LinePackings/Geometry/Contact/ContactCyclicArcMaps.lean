module

public import LinePackings.Geometry.Contact.ContactCyclicArcKernel
public import LinePackings.Geometry.Topology.CyclicIntervalMaps

/-! # Complete marked circle embeddings from actual simple cyclic contact darts

The domain is the standard additive circle of period n. Its topology is
fixed independently of the sphere image and every closed edge parameter
is retained in the embedding.
-/

public section

namespace LinePackings

theorem exists_contactCyclicArc_embedding {N n : ℕ} (P : LinePacking 3 N) (hn : 3 ≤ n)
    (d : Fin n → ContactDart P)
    (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (hinj : Function.Injective (fun i => (d i).fst)) :
    ∃ F : AddCircle (n : ℝ) → UnitSphere (Space 3),
      Topology.IsClosedEmbedding F ∧
      (∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (d i) t) ∧
      Set.range F = ⋃ i, sphereContactArc P (d i) := by
  have hn0 : 0 < n := by omega
  let : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast hn0⟩
  let E (p : Σ _ : Fin n, unitInterval) := contactArcParam P (d p.1) p.2
  have hE : Continuous E := continuous_sigma (fun i => continuous_contactArcParam P (d i))
  have hseam (i : Fin n) : E ⟨i,1⟩ = E ⟨finRotate n i,0⟩ := by
    change contactArcParam P (d i) 1 = contactArcParam P (d (finRotate n i)) 0
    rw [contactArcParam_one,contactArcParam_zero,hhead]
  obtain ⟨F,⟨hF,hmark⟩,_⟩ := existsUnique_continuous_cyclicInterval_lift hn0 E hE hseam
  have hFinj : Function.Injective F := by
    intro x y h
    obtain ⟨⟨i,s⟩,rfl⟩ := cyclicIntervalPoint_surjective hn0 x
    obtain ⟨⟨j,t⟩,rfl⟩ := cyclicIntervalPoint_surjective hn0 y
    exact (contactCyclicArcs_eq_iff P hn d hhead hinj i j s t).mp
      ((hmark i s).symm.trans (h.trans (hmark j t)))
  refine ⟨F,hF.isClosedEmbedding hFinj,hmark,?_⟩
  have hrange := range_of_cyclicInterval_values hn0 E F hmark
  simpa only [E,range_contactArcParam] using hrange

end LinePackings
