module

public import LinePackings.Geometry.Convex.FacetPairLocalSectors
public import LinePackings.Geometry.Convex.FacetComplementEdges
public import LinePackings.Geometry.Convex.FacetSeparatingPlanes
public import LinePackings.Geometry.Spherical.SphericalConeGluing

/-! # Geometric gluing of two original noncontact-adjacent facets

Every endpoint, tangent ray and eventual whole-cone sector input is
produced from the actual facets. The existing crossing theorem then proves
convexity of the actual union, its entire intersection, and one common
strict hemisphere functional on all nonzero union points.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem exists_noncontact_facet_merge (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F G : contactCoreFacets P) (hFG : (facetComplementGraph P).Adj F G) :
    ∃ p q : UnitSphere (Space 3), p.val ∈ contactCorePoints P ∧ q.val ∈ contactCorePoints P ∧
      p.val ≠ q.val ∧ inner ℝ p.val q.val ≠ coherence P.val ∧
      -1 < inner ℝ p.val q.val ∧ inner ℝ p.val q.val < 1 ∧
      F.val ∩ G.val = segment ℝ p.val q.val ∧
      p ∉ interior ({z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val} ∪
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}) ∧
      q ∉ interior ({z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val} ∪
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}) ∧
      Convex ℝ ((PointedCone.hull ℝ F.val : Set (Space 3)) ∪ (PointedCone.hull ℝ G.val : Set (Space 3))) ∧
      (PointedCone.hull ℝ F.val : Set (Space 3)) ∩ (PointedCone.hull ℝ G.val : Set (Space 3)) =
        (PointedCone.hull ℝ ({p.val,q.val} : Set (Space 3)) : Set (Space 3)) ∧
      ∃ a : UnitSphere (Space 3), ∀ x ∈ (PointedCone.hull ℝ F.val : Set (Space 3)) ∪
        (PointedCone.hull ℝ G.val : Set (Space 3)), x ≠ 0 → 0 < inner ℝ a.val x := by
  obtain ⟨hne,p,hp,q,hq,hpq,hnot,hseg⟩ := (facetComplementGraph_adj_iff_noncontact_chord P hc hstar F G).mp hFG
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,rfl⟩ := hq
  let p := liftedSpherePoint P u
  let q := liftedSpherePoint P v
  have hpCore : p.val ∈ contactCorePoints P := ⟨u,hu,rfl⟩
  have hqCore : q.val ∈ contactCorePoints P := ⟨v,hv,rfl⟩
  have hpFG : p.val ∈ F.val ∩ G.val := by rw [hseg]; exact left_mem_segment ℝ _ _
  have hqFG : q.val ∈ F.val ∩ G.val := by rw [hseg]; exact right_mem_segment ℝ _ _
  obtain ⟨e,f,_,hef,hpnot,hlocalP⟩ := exists_facetPair_local_sector_at_vertex P hc hstar u hu
    F.property G.property q hqCore hpFG.1 hqFG.1 hpFG.2 hqFG.2 hpq hnot
  have hnot' : inner ℝ q.val p.val ≠ coherence P.val :=
    fun h => hnot ((real_inner_comm _ _).trans h)
  obtain ⟨g,h,_,hgh,hqnot,hlocalQ⟩ := exists_facetPair_local_sector_at_vertex P hc hstar v hv
    F.property G.property p hpCore hqFG.1 hpFG.1 hqFG.2 hpFG.2 (Ne.symm hpq) hnot'
  let a : UnitSphere (Space 3) := ⟨contactTangent P e.val,by
    rw [mem_sphere_zero_iff_norm]; exact norm_contactTangent P e.val⟩
  let b : UnitSphere (Space 3) := ⟨contactTangent P f.val,by
    rw [mem_sphere_zero_iff_norm]; exact norm_contactTangent P f.val⟩
  let r : UnitSphere (Space 3) := ⟨contactTangent P g.val,by
    rw [mem_sphere_zero_iff_norm]; exact norm_contactTangent P g.val⟩
  let s : UnitSphere (Space 3) := ⟨contactTangent P h.val,by
    rw [mem_sphere_zero_iff_norm]; exact norm_contactTangent P h.val⟩
  have hpa : inner ℝ p.val a.val = 0 := (mem_sphereTangentPlane _ _).mp (outgoingContactTangent P u e).property
  have hpb : inner ℝ p.val b.val = 0 := (mem_sphereTangentPlane _ _).mp (outgoingContactTangent P u f).property
  have hqr : inner ℝ q.val r.val = 0 := (mem_sphereTangentPlane _ _).mp (outgoingContactTangent P v g).property
  have hqs : inner ℝ q.val s.val = 0 := (mem_sphereTangentPlane _ _).mp (outgoingContactTangent P v h).property
  obtain ⟨k,_,_,hface⟩ := contactCoreFacet_support P hc hstar F.property
  have hkp : k p.val = 1 := by have h := hpFG.1; rw [hface] at h; exact h.2
  have hkq : k q.val = 1 := by have h := hqFG.1; rw [hface] at h; exact h.2
  have hpqlo := inner_gt_neg_one_of_common_height (unitSphere_norm p) (unitSphere_norm q) k hkp hkq
  have hpqhi := (inner_lt_one_iff_real_of_norm_eq_one (unitSphere_norm p) (unitSphere_norm q)).mpr hpq
  have hneval : F.val ≠ G.val := fun heq => hne (Subtype.ext heq)
  obtain ⟨l,_,hker,hFside,hGside⟩ := exists_contactCoreFacet_separating_plane P hc hstar
    F.property G.property hneval hpq hpFG.1 hqFG.1 hpFG.2 hqFG.2
  have hresult := convex_union_and_hemisphere_of_local_sectors
    (PointedCone.hull ℝ F.val) (PointedCone.hull ℝ G.val) p q a b r s
    (PointedCone.subset_hull (R := ℝ) hpFG.1) (PointedCone.subset_hull (R := ℝ) hqFG.1)
    (PointedCone.subset_hull (R := ℝ) hpFG.2) (PointedCone.subset_hull (R := ℝ) hqFG.2)
    l.toLinearMap hker hFside hGside hpqlo hpqhi hpa hpb hqr hqs hef hgh hlocalP hlocalQ
  exact ⟨p,q,hpCore,hqCore,hpq,hnot,hpqlo,hpqhi,hseg,hpnot,hqnot,hresult⟩

theorem convex_union_contactCoreFacet_cones (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F G : contactCoreFacets P) (hFG : (facetComplementGraph P).Adj F G) :
    Convex ℝ ((PointedCone.hull ℝ F.val : Set (Space 3)) ∪ (PointedCone.hull ℝ G.val : Set (Space 3))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hconv,_,_⟩ := exists_noncontact_facet_merge P hc hstar F G hFG
  exact hconv

theorem contactCoreFacet_cone_sup_eq_union (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F G : contactCoreFacets P) (hFG : (facetComplementGraph P).Adj F G) :
    (PointedCone.hull ℝ F.val ⊔ PointedCone.hull ℝ G.val : PointedCone ℝ (Space 3)) =
      ((PointedCone.hull ℝ F.val : Set (Space 3)) ∪ (PointedCone.hull ℝ G.val : Set (Space 3))) :=
  cone_sup_eq_union_of_convex _ _ (convex_union_contactCoreFacet_cones P hc hstar F G hFG)

theorem merged_facet_cone_unit_section (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F G : contactCoreFacets P) (hFG : (facetComplementGraph P).Adj F G) :
    {z : UnitSphere (Space 3) | z.val ∈ (PointedCone.hull ℝ F.val ⊔ PointedCone.hull ℝ G.val : PointedCone ℝ (Space 3))} =
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val} ∪
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val} := by
  change (Subtype.val : UnitSphere (Space 3) → Space 3) ⁻¹'
    ((PointedCone.hull ℝ F.val ⊔ PointedCone.hull ℝ G.val : PointedCone ℝ (Space 3)) : Set (Space 3)) = _
  rw [contactCoreFacet_cone_sup_eq_union P hc hstar F G hFG,Set.preimage_union]
  change {z : UnitSphere (Space 3) | z.val ∈ PointedCone.hull ℝ F.val} ∪
    {z : UnitSphere (Space 3) | z.val ∈ PointedCone.hull ℝ G.val} = _
  rw [contactCoreFacet_cone_unit_section P F.property,contactCoreFacet_cone_unit_section P G.property]

end LinePackings
