module

public import LinePackings.Geometry.Convex.FacetBlockAttachmentGeometry
public import Mathlib.Data.Set.Finite.Lemmas

/-! # Geometry of an entire finite reachable class of original facets

Grow a singleton inside the finite reachable class. A walk to any missing
facet provides a boundary dart, so the proved attachment step enlarges the
block. No selected global merge order or geometric premise is exported.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem reachable_facetBlock_geometry (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (F₀ : contactCoreFacets P) :
    let R := {G : contactCoreFacets P | (facetComplementGraph P).Reachable F₀ G}
    Convex ℝ (facetBlockCone P R) ∧ interior (facetBlockSphere P R) ⊆ (sphereContactTrace P)ᶜ ∧
      ∃ a : UnitSphere (Space 3), ∀ z ∈ facetBlockSphere P R, 0 < inner ℝ a.val z.val := by
  let Γ := facetComplementGraph P
  let R := {G : contactCoreFacets P | Γ.Reachable F₀ G}
  let M := fun J : Set (contactCoreFacets P) => F₀ ∈ J ∧
    Convex ℝ (facetBlockCone P J) ∧ interior (facetBlockSphere P J) ⊆ (sphereContactTrace P)ᶜ ∧
      ∃ a : UnitSphere (Space 3), ∀ z ∈ facetBlockSphere P J, 0 < inner ℝ a.val z.val
  have hbase : M {F₀} := by
    refine ⟨Set.mem_singleton F₀,?_,?_,?_⟩
    · rw [facetBlockCone_singleton]
      exact (PointedCone.hull ℝ F₀.val).convex
    · rw [facetBlockSphere_singleton]
      exact interior_sphere_normalize_contactCoreFacet_subset_contactComplement P hc hstar F₀.property
    · obtain ⟨a,ha⟩ := exists_hemisphere_normalize_contactCoreFacet P hc hstar F₀.property
      refine ⟨a,?_⟩
      rw [facetBlockSphere_singleton]
      exact fun z hz => ha z.val hz
  have hstep : ∀ J ⊂ R, M J → ∃ G ∈ R \ J, M (insert G J) := by
    intro J hJR hJ
    obtain ⟨G,hGR,hGJ⟩ := Set.exists_of_ssubset hJR
    obtain ⟨w⟩ := hGR
    obtain ⟨d,_,hdJ,hdnot⟩ := w.exists_boundary_dart J hJ.1 hGJ
    have hdR : d.snd ∈ R := (hJR.le hdJ).trans d.adj.reachable
    have hnew := facetBlock_attachment_geometry P hc hstar hJ.2.1 hJ.2.2.1
      d.fst d.snd hdJ hdnot d.adj
    exact ⟨d.snd,⟨hdR,hdnot⟩,Set.mem_insert_of_mem _ hJ.1,hnew⟩
  have hstart : ({F₀} : Set (contactCoreFacets P)) ⊆ R := by
    rintro F rfl
    exact SimpleGraph.Reachable.rfl
  have hresult : M R := (facetBlock_indices_finite P R).induction_to {F₀} hstart hbase hstep
  exact hresult.2

end LinePackings
