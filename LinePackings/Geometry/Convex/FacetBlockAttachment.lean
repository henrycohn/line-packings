module

public import LinePackings.Geometry.Convex.FacetBlockLocalSectors
public import LinePackings.Geometry.Convex.FacetBlockSeparation
public import LinePackings.Geometry.Convex.FacetComplementEdges
public import LinePackings.Geometry.Spherical.SphericalConeGluing

/-! # Attaching one original facet to a convex trace-free block

Every whole-cone separator and local-sector input is produced from the
literal old block, its two geometric induction properties, and one actual
noncontact adjacency. The whole intersection is a conclusion of gluing;
no unique-ridge or old-hemisphere assumption is made.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem exists_facetBlock_attachment (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {J : Set (contactCoreFacets P)} (hconv : Convex ℝ (facetBlockCone P J))
    (htrace : interior (facetBlockSphere P J) ⊆ (sphereContactTrace P)ᶜ)
    (F G : contactCoreFacets P) (hF : F ∈ J) (hG : G ∉ J) (hFG : (facetComplementGraph P).Adj F G) :
    ∃ p q : UnitSphere (Space 3), p.val ∈ contactCorePoints P ∧ q.val ∈ contactCorePoints P ∧
      p.val ≠ q.val ∧ inner ℝ p.val q.val ≠ coherence P.val ∧
      -1 < inner ℝ p.val q.val ∧ inner ℝ p.val q.val < 1 ∧
      F.val ∩ G.val = segment ℝ p.val q.val ∧
      p ∉ interior (facetBlockSphere P J ∪
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}) ∧
      q ∉ interior (facetBlockSphere P J ∪
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}) ∧
      Convex ℝ (facetBlockCone P J ∪ (PointedCone.hull ℝ G.val : Set (Space 3))) ∧
      facetBlockCone P J ∩ (PointedCone.hull ℝ G.val : Set (Space 3)) =
        (PointedCone.hull ℝ ({p.val,q.val} : Set (Space 3)) : Set (Space 3)) ∧
      ∃ a : UnitSphere (Space 3), ∀ x ∈ facetBlockCone P J ∪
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
  obtain ⟨e,f,_,hef,hpnot,hlocalP⟩ := exists_facetBlock_local_sector_at_vertex P hc hstar u hu
    hconv htrace hF q hqCore hpFG.1 hqFG.1 hpFG.2 hqFG.2 hpq hnot
  have hnot' : inner ℝ q.val p.val ≠ coherence P.val :=
    fun h => hnot ((real_inner_comm _ _).trans h)
  obtain ⟨g,h,_,hgh,hqnot,hlocalQ⟩ := exists_facetBlock_local_sector_at_vertex P hc hstar v hv
    hconv htrace hF p hpCore hqFG.1 hpFG.1 hqFG.2 hpFG.2 (Ne.symm hpq) hnot'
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
  have hpJ : p.val ∈ facetBlockCone P J := facet_cone_subset_facetBlockCone P hF
    (PointedCone.subset_hull (R := ℝ) hpFG.1)
  have hqJ : q.val ∈ facetBlockCone P J := facet_cone_subset_facetBlockCone P hF
    (PointedCone.subset_hull (R := ℝ) hqFG.1)
  obtain ⟨l,_,hker,hFside,hGside⟩ := exists_facetBlock_separating_plane P hc hstar
    hconv hG hpq hpJ hqJ hpFG.2 hqFG.2
  let C := PointedCone.hull ℝ (facetBlockCone P J)
  have hCset : (C : Set (Space 3)) = facetBlockCone P J := coneHull_facetBlockCone P ⟨F,hF⟩ hconv
  have hpC : p.val ∈ C := (Set.ext_iff.mp hCset p.val).mpr hpJ
  have hqC : q.val ∈ C := (Set.ext_iff.mp hCset q.val).mpr hqJ
  have hresult := convex_union_and_hemisphere_of_local_sectors C (PointedCone.hull ℝ G.val) p q a b r s
    hpC hqC (PointedCone.subset_hull (R := ℝ) hpFG.2) (PointedCone.subset_hull (R := ℝ) hqFG.2)
    l.toLinearMap hker (fun x hx => hFside x ((Set.ext_iff.mp hCset x).mp hx)) hGside
    hpqlo hpqhi hpa hpb hqr hqs hef hgh
    (by
      filter_upwards [hlocalP] with z hz
      intro hzC
      apply hz
      rwa [hCset] at hzC)
    (by
      filter_upwards [hlocalQ] with z hz
      intro hzC
      apply hz
      rwa [hCset] at hzC)
  rw [hCset] at hresult
  exact ⟨p,q,hpCore,hqCore,hpq,hnot,hpqlo,hpqhi,hseg,hpnot,hqnot,hresult⟩

end LinePackings
