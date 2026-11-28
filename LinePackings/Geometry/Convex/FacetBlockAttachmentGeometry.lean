module

public import LinePackings.Geometry.Convex.FacetBlockAttachment

/-! # Convexity and trace avoidance survive an actual facet attachment

The exact whole-cone intersection confines every possible new interior
trace point to the original noncontact arc. Its endpoints were excluded
by the local sector proof. A new common hemisphere is produced as well.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem facetBlock_attachment_geometry (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {J : Set (contactCoreFacets P)} (hconv : Convex ℝ (facetBlockCone P J))
    (htrace : interior (facetBlockSphere P J) ⊆ (sphereContactTrace P)ᶜ)
    (F G : contactCoreFacets P) (hF : F ∈ J) (hG : G ∉ J) (hFG : (facetComplementGraph P).Adj F G) :
    Convex ℝ (facetBlockCone P (insert G J)) ∧
      interior (facetBlockSphere P (insert G J)) ⊆ (sphereContactTrace P)ᶜ ∧
      ∃ a : UnitSphere (Space 3), ∀ z ∈ facetBlockSphere P (insert G J), 0 < inner ℝ a.val z.val := by
  obtain ⟨p,q,hp,hq,hpq,hnot,_,_,hseg,hpnot,hqnot,hnewconv,hinter,a,ha⟩ :=
    exists_facetBlock_attachment P hc hstar hconv htrace F G hF hG hFG
  let Q := facetBlockSphere P J
  let R := {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}
  have hQclosed : IsClosed Q := (isCompact_facetBlockSphere P hc hstar J).isClosed
  have hRclosed : IsClosed R := (isCompact_sphere_normalize_contactCoreFacet P hc hstar G.property).isClosed
  have hnewtrace : interior (Q ∪ R) ⊆ (sphereContactTrace P)ᶜ := by
    intro z hz hztrace
    have hzQ : z ∈ Q := by
      by_contra hnQ
      have hzcomp : z ∈ interior Qᶜ := by rw [hQclosed.isOpen_compl.interior_eq]; exact hnQ
      have hzRint : z ∈ interior R := interior_union_inter_interior_compl_left_subset ⟨hz,hzcomp⟩
      exact (interior_sphere_normalize_contactCoreFacet_subset_contactComplement P hc hstar G.property hzRint) hztrace
    have hzR : z ∈ R := by
      by_contra hnR
      have hzcomp : z ∈ interior Rᶜ := by rw [hRclosed.isOpen_compl.interior_eq]; exact hnR
      have hzQint : z ∈ interior Q := interior_union_inter_interior_compl_right_subset ⟨hz,hzcomp⟩
      exact htrace hzQint hztrace
    have hzinter : z.val ∈ facetBlockCone P J ∩ (PointedCone.hull ℝ G.val : Set (Space 3)) :=
      ⟨(Set.ext_iff.mp (facetBlockCone_unit_section P J) z).mpr hzQ,
        (Set.ext_iff.mp (contactCoreFacet_cone_unit_section P G.property) z).mpr hzR⟩
    rw [hinter] at hzinter
    obtain ⟨s,t,hs,ht,hst⟩ := mem_coneHull_pair.mp hzinter
    have hzarc : z.val ∈ sphericalSegment p.val q.val := ⟨unitSphere_norm z,s,t,hs,ht,hst.symm⟩
    have hpF : p.val ∈ F.val := (show p.val ∈ F.val ∩ G.val by rw [hseg]; exact left_mem_segment ℝ _ _).1
    have hqF : q.val ∈ F.val := (show q.val ∈ F.val ∩ G.val by rw [hseg]; exact right_mem_segment ℝ _ _).1
    have hpair : z.val ∈ ({p.val,q.val} : Set (Space 3)) :=
      (contactCoreFacet_noncontact_arc_inter_trace P hc hstar F.property ⟨hp,hpF⟩ ⟨hq,hqF⟩ hpq hnot) ▸ ⟨hzarc,hztrace⟩
    rcases hpair with hzp | hzq
    · exact hpnot ((Subtype.ext hzp : z = p) ▸ hz)
    · exact hqnot ((Subtype.ext hzq : z = q) ▸ hz)
  refine ⟨?_,?_,a,?_⟩
  · rwa [facetBlockCone_insert]
  · rw [facetBlockSphere_insert]
    exact hnewtrace
  · intro z hz
    rw [facetBlockSphere_insert] at hz
    apply ha z.val ?_ (unitSphere_ne_zero z)
    rcases hz with hzJ | hzG
    · exact Or.inl ((Set.ext_iff.mp (facetBlockCone_unit_section P J) z).mpr hzJ)
    · exact Or.inr (normalize_image_subset_coneHull G.val hzG)

end LinePackings
