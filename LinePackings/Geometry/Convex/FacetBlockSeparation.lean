module

public import LinePackings.Geometry.Convex.FacetBlockTopology
public import LinePackings.Geometry.Contact.ContactFacetConeInteriors

/-! # Separating a convex facet block from a missing original facet

The new facet's ambient cone interior is disjoint from the entire old
literal cone union. Separation therefore supplies a nonzero functional
on both whole sets. Shared independent rays determine its exact kernel.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem disjoint_facet_cone_interior_facetBlockCone (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {J : Set (contactCoreFacets P)} {G : contactCoreFacets P} (hG : G ∉ J) :
    Disjoint (interior (PointedCone.hull ℝ G.val : Set (Space 3))) (facetBlockCone P J) := by
  apply Set.disjoint_left.mpr
  intro x hxG hxJ
  have hx0 : x ≠ 0 := fun h => zero_not_mem_interior_contactCoreFacet_cone P hc hstar G.property (h ▸ hxG)
  let z : UnitSphere (Space 3) := ⟨NormedSpace.normalize x,by
    rw [mem_sphere_zero_iff_norm]
    exact NormedSpace.norm_normalize hx0⟩
  have hzG : z ∈ interior {w : UnitSphere (Space 3) | w.val ∈ NormedSpace.normalize '' G.val} := by
    have h := sphere_mem_interior_cone_section (PointedCone.hull ℝ G.val)
      (z := z) (normalize_mem_interior_pointedCone _ hxG hx0)
    rwa [contactCoreFacet_cone_unit_section P G.property] at h
  have hzK : z.val ∈ facetBlockCone P J := (normalize_mem_facetBlockCone_iff P J x).mpr hxJ
  have hzJ : z ∈ facetBlockSphere P J := (Set.ext_iff.mp (facetBlockCone_unit_section P J) z).mp hzK
  exact Set.disjoint_left.mp (disjoint_facet_interior_facetBlockSphere P hc hstar hG) hzG hzJ

theorem exists_facetBlock_separating_plane (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {J : Set (contactCoreFacets P)} (hconv : Convex ℝ (facetBlockCone P J))
    {G : contactCoreFacets P} (hG : G ∉ J)
    {p q : Space 3} (hpq : p ≠ q) (hpJ : p ∈ facetBlockCone P J) (hqJ : q ∈ facetBlockCone P J)
    (hpG : p ∈ G.val) (hqG : q ∈ G.val) :
    ∃ f : Space 3 →L[ℝ] ℝ, f ≠ 0 ∧
      LinearMap.ker f.toLinearMap = Submodule.span ℝ ({p,q} : Set (Space 3)) ∧
      (∀ x ∈ facetBlockCone P J, 0 ≤ f x) ∧ ∀ x ∈ PointedCone.hull ℝ G.val, f x ≤ 0 := by
  obtain ⟨f,a,hf,hGside,hJside⟩ := geometric_hahn_banach_of_nonempty_interior
    (PointedCone.hull ℝ G.val).convex hconv
    (disjoint_facet_cone_interior_facetBlockCone P hc hstar hG)
    (interior_contactCoreFacet_cone_nonempty P hc hstar G.property) ⟨p,hpJ⟩
  have hzeroJ : (0 : Space 3) ∈ facetBlockCone P J := by
    simpa only [zero_smul] using smul_mem_facetBlockCone P (t := 0) le_rfl hpJ
  have ha : a = 0 := le_antisymm
    (by simpa only [map_zero] using hJside 0 hzeroJ)
    (by simpa only [map_zero] using hGside 0 (PointedCone.hull ℝ G.val).zero_mem)
  subst a
  have hp : f p = 0 := le_antisymm (hGside p (PointedCone.subset_hull (R := ℝ) hpG)) (hJside p hpJ)
  have hq : f q = 0 := le_antisymm (hGside q (PointedCone.subset_hull (R := ℝ) hqG)) (hJside q hqJ)
  have hsub : Submodule.span ℝ ({p,q} : Set (Space 3)) ≤ LinearMap.ker f.toLinearMap := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases hx with hx | hx
    · change f x = 0
      rw [hx]
      exact hp
    · have hxq : x = q := hx
      change f x = 0
      rw [hxq]
      exact hq
  have hlinear : f.toLinearMap ≠ 0 := by
    intro h
    apply hf
    ext x
    exact congrArg (fun k : Space 3 →ₗ[ℝ] ℝ => k x) h
  have hkerdim := Module.Dual.finrank_ker_add_one_of_ne_zero hlinear
  norm_num only [Space,finrank_euclideanSpace,Fintype.card_fin] at hkerdim
  obtain ⟨g,_,_,hface⟩ := contactCoreFacet_support P hc hstar G.property
  have hgp : g p = 1 := by rw [hface] at hpG; exact hpG.2
  have hgq : g q = 1 := by rw [hface] at hqG; exact hqG.2
  have hspandim := finrank_span_pair_of_common_height hpq g.toLinearMap hgp hgq
  have hker : LinearMap.ker f.toLinearMap = Submodule.span ℝ ({p,q} : Set (Space 3)) :=
    (Submodule.eq_of_le_of_finrank_eq hsub (by omega)).symm
  exact ⟨f,hf,hker,hJside,hGside⟩

end LinePackings
