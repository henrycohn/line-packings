module

public import LinePackings.Geometry.Convex.FacetMergeGeometry

/-! # Exactly the open shared ridge is removed from the first merged boundary

Only two original facets contain a nonendpoint shared-arc point. The finite
closed cover therefore puts that point in the two-facet union's interior.
For a noncontact merge, endpoint exclusion gives the complete interior and
sphere-frontier formulas, retaining every other boundary point.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem shared_facet_arc_nonendpoint_mem_union_interior (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F G : contactCoreFacets P) (hne : F ≠ G)
    {p q : Space 3} (hp : p ∈ contactCorePoints P) (hq : q ∈ contactCorePoints P) (hpq : p ≠ q)
    (hseg : F.val ∩ G.val = segment ℝ p q) {z : UnitSphere (Space 3)}
    (hz : z.val ∈ sphericalSegment p q) (hzp : z.val ≠ p) (hzq : z.val ≠ q) :
    z ∈ interior ({y : UnitSphere (Space 3) | y.val ∈ NormedSpace.normalize '' F.val} ∪
      {y : UnitSphere (Space 3) | y.val ∈ NormedSpace.normalize '' G.val}) := by
  have hpFG : p ∈ F.val ∩ G.val := by rw [hseg]; exact left_mem_segment ℝ p q
  have hqFG : q ∈ F.val ∩ G.val := by rw [hseg]; exact right_mem_segment ℝ p q
  have hclass := normalize_contactCoreFacet_shared_arc_incidence P hc hstar F.property G.property
    (fun h => hne (Subtype.ext h)) hp hq hpq hpFG.1 hqFG.1 hpFG.2 hqFG.2 hz hzp hzq
  let others := {H : Set (Space 3) | H ∈ contactCoreFacets P ∧ H ≠ F.val ∧ H ≠ G.val}
  let A : Set (UnitSphere (Space 3)) := ⋃ H ∈ others,
    {y : UnitSphere (Space 3) | y.val ∈ NormedSpace.normalize '' H}
  have hfinite : others.Finite := (contactCoreFacets_finite P).subset (fun _ h => h.1)
  have hclosed : IsClosed A := hfinite.isClosed_biUnion fun H hH =>
    (isCompact_sphere_normalize_contactCoreFacet P hc hstar hH.1).isClosed
  have hznot : z ∉ A := by
    intro hzA
    obtain ⟨H,hzA⟩ := Set.mem_iUnion.mp hzA
    obtain ⟨hH,hzH⟩ := Set.mem_iUnion.mp hzA
    rcases (hclass H hH.1).mp hzH with heq | heq
    · exact hH.2.1 heq
    · exact hH.2.2 heq
  have hsub : Aᶜ ⊆ {y : UnitSphere (Space 3) | y.val ∈ NormedSpace.normalize '' F.val} ∪
      {y : UnitSphere (Space 3) | y.val ∈ NormedSpace.normalize '' G.val} := by
    intro y hy
    have hcover : y ∈ ⋃ H ∈ contactCoreFacets P,
        {y : UnitSphere (Space 3) | y.val ∈ NormedSpace.normalize '' H} := by
      rw [← univ_eq_union_sphere_normalize_contactCoreFacets P hc hstar]
      trivial
    obtain ⟨H,hcover⟩ := Set.mem_iUnion.mp hcover
    obtain ⟨hH,hyH⟩ := Set.mem_iUnion.mp hcover
    by_cases heqF : H = F.val
    · exact Or.inl (heqF ▸ hyH)
    by_cases heqG : H = G.val
    · exact Or.inr (heqG ▸ hyH)
    exact False.elim (hy (Set.mem_iUnion.mpr ⟨H,Set.mem_iUnion.mpr ⟨⟨hH,heqF,heqG⟩,hyH⟩⟩))
  exact interior_maximal hsub hclosed.isOpen_compl hznot

theorem exists_noncontact_facet_union_boundary_formulas (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F G : contactCoreFacets P) (hFG : (facetComplementGraph P).Adj F G) :
    ∃ p q : UnitSphere (Space 3), p.val ∈ contactCorePoints P ∧ q.val ∈ contactCorePoints P ∧
      p.val ≠ q.val ∧ inner ℝ p.val q.val ≠ coherence P.val ∧ F.val ∩ G.val = segment ℝ p.val q.val ∧
      let QF := {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val}
      let QG := {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}
      let J := {z : UnitSphere (Space 3) | z.val ∈ sphericalSegment p.val q.val ∧ z.val ≠ p.val ∧ z.val ≠ q.val}
      interior (QF ∪ QG) = (interior QF ∪ interior QG) ∪ J ∧
        frontier (QF ∪ QG) = (frontier QF ∪ frontier QG) \ J := by
  obtain ⟨p,q,hp,hq,hpq,hnot,hlo,_,hseg,hpnot,hqnot,_,_,_⟩ := exists_noncontact_facet_merge P hc hstar F G hFG
  let QF := {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val}
  let QG := {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}
  let J := {z : UnitSphere (Space 3) | z.val ∈ sphericalSegment p.val q.val ∧ z.val ≠ p.val ∧ z.val ≠ q.val}
  have hFclosed : IsClosed QF := (isCompact_sphere_normalize_contactCoreFacet P hc hstar F.property).isClosed
  have hGclosed : IsClosed QG := (isCompact_sphere_normalize_contactCoreFacet P hc hstar G.property).isClosed
  have hJsub : J ⊆ interior (QF ∪ QG) := by
    rintro z ⟨hz,hzp,hzq⟩
    exact shared_facet_arc_nonendpoint_mem_union_interior P hc hstar F G hFG.1 hp hq hpq hseg hz hzp hzq
  have hint : interior (QF ∪ QG) = (interior QF ∪ interior QG) ∪ J := by
    apply Set.Subset.antisymm
    · intro z hz
      by_cases hzFint : z ∈ interior QF
      · exact Or.inl (Or.inl hzFint)
      by_cases hzGint : z ∈ interior QG
      · exact Or.inl (Or.inr hzGint)
      have hzF : z ∈ QF := by
        by_contra hnF
        apply hzGint
        exact interior_union_inter_interior_compl_left_subset
          ⟨hz,by rwa [hFclosed.isOpen_compl.interior_eq]⟩
      have hzG : z ∈ QG := by
        by_contra hnG
        apply hzFint
        exact interior_union_inter_interior_compl_right_subset
          ⟨hz,by rwa [hGclosed.isOpen_compl.interior_eq]⟩
      have hzarc : z.val ∈ NormedSpace.normalize '' (F.val ∩ G.val) :=
        (normalize_contactCoreFacet_inter P hc hstar F.property G.property) ▸ ⟨hzF,hzG⟩
      rw [hseg,normalize_segment_of_unit (unitSphere_norm p) (unitSphere_norm q) hlo] at hzarc
      exact Or.inr ⟨hzarc,fun h => hpnot ((Subtype.ext h : z = p) ▸ hz),
        fun h => hqnot ((Subtype.ext h : z = q) ▸ hz)⟩
    · exact Set.union_subset subset_interior_union hJsub
  have hfront : frontier (QF ∪ QG) = (frontier QF ∪ frontier QG) \ J := by
    apply Set.Subset.antisymm
    · intro z hz
      have hzbody := (hFclosed.union hGclosed).frontier_subset hz
      refine ⟨?_,fun hzJ => hz.2 (hJsub hzJ)⟩
      rcases hzbody with hzF | hzG
      · exact Or.inl ⟨subset_closure hzF,fun h => hz.2 (interior_mono Set.subset_union_left h)⟩
      · exact Or.inr ⟨subset_closure hzG,fun h => hz.2 (interior_mono Set.subset_union_right h)⟩
    · rintro z ⟨hzfront,hzJ⟩
      have hzbody : z ∈ QF ∪ QG := hzfront.elim
        (fun h => Or.inl (hFclosed.frontier_subset h)) (fun h => Or.inr (hGclosed.frontier_subset h))
      refine ⟨subset_closure hzbody,?_⟩
      intro hzint
      rw [hint] at hzint
      rcases hzint with (hzFi | hzGi) | hzJ'
      · rcases hzfront with hzF | hzG
        · exact hzF.2 hzFi
        · exact Set.disjoint_left.mp
            (disjoint_interior_sphere_normalize_contactCoreFacet P hc hstar F.property G.property
              (fun h => hFG.1 (Subtype.ext h))) hzFi (hGclosed.frontier_subset hzG)
      · rcases hzfront with hzF | hzG
        · exact Set.disjoint_left.mp
            (disjoint_interior_sphere_normalize_contactCoreFacet P hc hstar G.property F.property
              (fun h => hFG.1 (Subtype.ext h.symm))) hzGi (hFclosed.frontier_subset hzF)
        · exact hzG.2 hzGi
      · exact hzJ hzJ'
  exact ⟨p,q,hp,hq,hpq,hnot,hseg,hint,hfront⟩

end LinePackings
