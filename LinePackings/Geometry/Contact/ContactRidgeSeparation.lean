module

public import LinePackings.Geometry.ReachableFacetBlockGeometry
public import LinePackings.Geometry.Convex.FacetMergeBoundary

/-! # A retained contact ridge separates different reachable facet classes

Putting both original incident facets in one class would put an interior
point of their contact arc inside the class's trace-free interior. Thus
even a longer noncontact path cannot identify the two sides.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem not_facetComplement_reachable_of_contact_chord (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (e : ContactDart P)
    (F G : contactCoreFacets P) (hne : F ≠ G)
    (hseg : F.val ∩ G.val = segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd)) :
    ¬ (facetComplementGraph P).Reachable F G := by
  intro hreach
  let R := {H : contactCoreFacets P | (facetComplementGraph P).Reachable F H}
  have hF : F ∈ R := SimpleGraph.Reachable.rfl
  have hG : G ∈ R := hreach
  have htrace : interior (facetBlockSphere P R) ⊆ (sphereContactTrace P)ᶜ :=
    (reachable_facetBlock_geometry P hc hstar F).2.1
  let p := liftedSpherePoint P e.fst
  let q := liftedSpherePoint P e.snd
  have hlo : -1 < inner ℝ p.val q.val := inner_gt_neg_one_of_common_height
    (unitSphere_norm p) (unitSphere_norm q) (contactExposingForm P e)
    (contactExposingForm_fst P e) (contactExposingForm_snd P e)
  have hhi : inner ℝ p.val q.val < 1 :=
    (inner_lt_one_iff_real_of_norm_eq_one (unitSphere_norm p) (unitSphere_norm q)).mpr (contact_endpoints_ne P e)
  obtain ⟨z,_,hzarc,hzp,hzq⟩ := exists_sphereArc_nonendpoint_in_nhds p q hlo hhi
    (W := Set.univ) Filter.univ_mem
  have hzpair := shared_facet_arc_nonendpoint_mem_union_interior P hc hstar F G hne
    (contactDart_fst_mem_core P e) (contactDart_snd_mem_core P e) (contact_endpoints_ne P e)
    hseg hzarc hzp hzq
  have hzR : z ∈ interior (facetBlockSphere P R) := interior_mono
    (Set.union_subset (normalize_facet_subset_facetBlockSphere P hF)
      (normalize_facet_subset_facetBlockSphere P hG)) hzpair
  exact htrace hzR ((mem_contactTrace P z.val).mpr ⟨e,hzarc⟩)

theorem exists_contact_facets_not_complement_reachable (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (e : ContactDart P) :
    ∃ F G : contactCoreFacets P, F ≠ G ∧
      F.val ∩ G.val = segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) ∧
      ¬ (facetComplementGraph P).Reachable F G := by
  obtain ⟨F,G,hne,hseg,_⟩ := exists_contact_facets_not_complement_adj P hc hstar e
  exact ⟨F,G,hne,hseg,not_facetComplement_reachable_of_contact_chord P hc hstar e F G hne hseg⟩

end LinePackings
