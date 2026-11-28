module

public import LinePackings.Geometry.FirstFacetMerge

/-! # Whole unit-section geometry and trace avoidance of the first merge

The new interior outside both old interiors can lie only in their common
closed arc. Its open part is noncontact, and the strict endpoint sectors
exclude the two retained vertices from the merged interior.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem interior_facet_union_subset_contactComplement (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F G : contactCoreFacets P) (hFG : (facetComplementGraph P).Adj F G) :
    interior ({z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val} ∪
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}) ⊆ (sphereContactTrace P)ᶜ := by
  obtain ⟨p,q,hp,hq,hpq,hnot,hlo,_,hseg,hpnot,hqnot,_,_,_⟩ := exists_noncontact_facet_merge P hc hstar F G hFG
  let QF := {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val}
  let QG := {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}
  have hFclosed : IsClosed QF := (isCompact_sphere_normalize_contactCoreFacet P hc hstar F.property).isClosed
  have hGclosed : IsClosed QG := (isCompact_sphere_normalize_contactCoreFacet P hc hstar G.property).isClosed
  intro z hz hztrace
  change z ∈ interior (QF ∪ QG) at hz
  have hzF : z ∈ QF := by
    by_contra hnotF
    have hzcomp : z ∈ interior QFᶜ := by rw [hFclosed.isOpen_compl.interior_eq]; exact hnotF
    have hzGint : z ∈ interior QG := interior_union_inter_interior_compl_left_subset ⟨hz,hzcomp⟩
    exact (interior_sphere_normalize_contactCoreFacet_subset_contactComplement P hc hstar G.property hzGint) hztrace
  have hzG : z ∈ QG := by
    by_contra hnotG
    have hzcomp : z ∈ interior QGᶜ := by rw [hGclosed.isOpen_compl.interior_eq]; exact hnotG
    have hzFint : z ∈ interior QF := interior_union_inter_interior_compl_right_subset ⟨hz,hzcomp⟩
    exact (interior_sphere_normalize_contactCoreFacet_subset_contactComplement P hc hstar F.property hzFint) hztrace
  have hzarc : z.val ∈ NormedSpace.normalize '' (F.val ∩ G.val) :=
    (normalize_contactCoreFacet_inter P hc hstar F.property G.property) ▸ ⟨hzF,hzG⟩
  rw [hseg,normalize_segment_of_unit (unitSphere_norm p) (unitSphere_norm q) hlo] at hzarc
  have hpF : p.val ∈ F.val := (show p.val ∈ F.val ∩ G.val by rw [hseg]; exact left_mem_segment ℝ _ _).1
  have hqF : q.val ∈ F.val := (show q.val ∈ F.val ∩ G.val by rw [hseg]; exact right_mem_segment ℝ _ _).1
  have hpair : z.val ∈ ({p.val,q.val} : Set (Space 3)) :=
    (contactCoreFacet_noncontact_arc_inter_trace P hc hstar F.property ⟨hp,hpF⟩ ⟨hq,hqF⟩ hpq hnot) ▸ ⟨hzarc,hztrace⟩
  rcases hpair with hzp | hzq
  · have hzp' : z = p := Subtype.ext hzp
    exact hpnot (hzp' ▸ hz)
  · have hzq' : z = q := Subtype.ext hzq
    exact hqnot (hzq' ▸ hz)

theorem exists_hemisphere_facet_union (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F G : contactCoreFacets P) (hFG : (facetComplementGraph P).Adj F G) :
    ∃ a : UnitSphere (Space 3), ∀ z ∈
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val} ∪
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val},
      0 < inner ℝ a.val z.val := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,a,ha⟩ := exists_noncontact_facet_merge P hc hstar F G hFG
  refine ⟨a,?_⟩
  intro z hz
  apply ha z.val _ (unitSphere_ne_zero z)
  rcases hz with hzF | hzG
  · exact Or.inl (normalize_image_subset_coneHull F.val hzF)
  · exact Or.inr (normalize_image_subset_coneHull G.val hzG)

theorem sphericalSegment_subset_facet_union (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F G : contactCoreFacets P) (hFG : (facetComplementGraph P).Adj F G)
    {x y : Space 3} (hx : x ∈ (NormedSpace.normalize '' F.val) ∪ (NormedSpace.normalize '' G.val))
    (hy : y ∈ (NormedSpace.normalize '' F.val) ∪ (NormedSpace.normalize '' G.val)) :
    sphericalSegment x y ⊆ (NormedSpace.normalize '' F.val) ∪ (NormedSpace.normalize '' G.val) := by
  have hconv := convex_union_contactCoreFacet_cones P hc hstar F G hFG
  have hsub : (NormedSpace.normalize '' F.val) ∪ (NormedSpace.normalize '' G.val) ⊆
      (PointedCone.hull ℝ F.val : Set (Space 3)) ∪ (PointedCone.hull ℝ G.val : Set (Space 3)) :=
    Set.union_subset_union (normalize_image_subset_coneHull F.val) (normalize_image_subset_coneHull G.val)
  intro z hz
  have hzcone := sphericalSegment_subset_cone_union _ _ hconv (hsub hx) (hsub hy) hz
  let z' : UnitSphere (Space 3) := ⟨z,by rw [mem_sphere_zero_iff_norm]; exact hz.1⟩
  rcases hzcone with hzF | hzG
  · have h : z' ∈ {z : UnitSphere (Space 3) | z.val ∈ PointedCone.hull ℝ F.val} := hzF
    have h' : z' ∈ {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val} :=
      (contactCoreFacet_cone_unit_section P F.property) ▸ h
    exact Or.inl h'
  · have h : z' ∈ {z : UnitSphere (Space 3) | z.val ∈ PointedCone.hull ℝ G.val} := hzG
    have h' : z' ∈ {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val} :=
      (contactCoreFacet_cone_unit_section P G.property) ▸ h
    exact Or.inr h'

end LinePackings
