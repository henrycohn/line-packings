module

public import LinePackings.Geometry.Convex.FacetSphereBoundary
public import LinePackings.Geometry.Contact.ContactFacetCircle
public import LinePackings.Geometry.Circles.CircleHulls
public import Mathlib.Analysis.Normed.Module.Connected

/-! # One local disk chart for the whole normalized facet

An open embedding of the complex plane sends its open disk, closed disk
and circle to the actual sphere-relative interior, whole facet image and
frontier. The same chart supplies connected interiors and regular closure.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem exists_contactCoreFacet_sphere_disk_chart (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃ g : ℂ → UnitSphere (Space 3), Topology.IsOpenEmbedding g ∧
      g '' Metric.ball (0 : ℂ) 1 = interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ∧
      g '' Metric.closedBall (0 : ℂ) 1 = {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ∧
      g '' Metric.sphere (0 : ℂ) 1 = frontier {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
  obtain ⟨φ,r,K,_,hK,hcard,hnorm,hrange,_,hhull⟩ := exists_contactCoreFacet_circle_chart P hc hstar hF
  obtain ⟨m,hm,_,hmimage⟩ := exists_openEmbedding_contactCoreFacet_plane P hc hstar hF
  let e : ℂ ≃ₜ affineSpan ℝ F :=
    φ.isometry.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have hevalue (z : ℂ) : (e z).val = φ z := rfl
  let f : ℂ → UnitSphere (Space 3) := fun z => m (e z)
  have hf := hm.comp e.isOpenEmbedding
  change Topology.IsOpenEmbedding f at hf
  have hehull : e '' convexHull ℝ K = {x : affineSpan ℝ F | x.val ∈ F} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      change (e z).val ∈ F
      rw [hevalue,← hhull]
      exact ⟨z,hz,rfl⟩
    · intro hx
      change x.val ∈ F at hx
      have hximage : x.val ∈ φ '' convexHull ℝ K := hhull.symm ▸ hx
      obtain ⟨z,hz,hzx⟩ := hximage
      exact ⟨z,hz,Subtype.ext ((hevalue z).trans hzx)⟩
  have hbody : f '' convexHull ℝ K = {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
    change (fun z => m (e z)) '' convexHull ℝ K = _
    rw [← Set.image_image m (⇑e),hehull,hmimage]
  have hclosed : IsClosed (f '' convexHull ℝ K) := by
    rw [hbody]
    exact (isCompact_normalize_contactCoreFacet P hc hstar hF).isClosed.preimage continuous_subtype_val
  obtain ⟨h,hi,hcbody,hfront⟩ := exists_circleHull_disk_normalization hK hcard hnorm
  have hback (S : Set ℂ) : h.symm '' (h '' S) = S := by
    simp only [Set.image_image,h.symm_apply_apply,Set.image_id']
  have hiBack : h.symm '' Metric.ball (0 : ℂ) 1 = interior (convexHull ℝ K) := by
    rw [← hi]
    exact hback _
  have hcBack : h.symm '' Metric.closedBall (0 : ℂ) 1 = convexHull ℝ K := by
    rw [← hcbody]
    exact hback _
  have hfBack : h.symm '' Metric.sphere (0 : ℂ) 1 = frontier (convexHull ℝ K) := by
    rw [← hfront]
    exact hback _
  let g : ℂ → UnitSphere (Space 3) := f ∘ h.symm
  have hg := hf.comp h.symm.isOpenEmbedding
  refine ⟨g,hg,?_,?_,?_⟩
  · change (fun z => f (h.symm z)) '' Metric.ball (0 : ℂ) 1 = _
    rw [← Set.image_image f (⇑h.symm),hiBack,image_interior_of_isOpenEmbedding hf,hbody]
  · change (fun z => f (h.symm z)) '' Metric.closedBall (0 : ℂ) 1 = _
    rw [← Set.image_image f (⇑h.symm),hcBack,hbody]
  · change (fun z => f (h.symm z)) '' Metric.sphere (0 : ℂ) 1 = _
    rw [← Set.image_image f (⇑h.symm),hfBack,image_frontier_of_isOpenEmbedding hf hclosed,hbody]

theorem isCompact_sphere_normalize_contactCoreFacet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    IsCompact {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
  obtain ⟨g,hg,_,hbody,_⟩ := exists_contactCoreFacet_sphere_disk_chart P hc hstar hF
  rw [← hbody]
  exact (isCompact_closedBall (0 : ℂ) 1).image hg.continuous

theorem isPathConnected_interior_sphere_normalize_contactCoreFacet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    IsPathConnected (interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) := by
  obtain ⟨g,hg,hint,_,_⟩ := exists_contactCoreFacet_sphere_disk_chart P hc hstar hF
  rw [← hint]
  exact (Metric.isPathConnected_ball (x := (0 : ℂ)) (by norm_num : (0 : ℝ) < 1)).image' hg.continuous.continuousOn

theorem closure_interior_sphere_normalize_contactCoreFacet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    closure (interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) =
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
  obtain ⟨g,hg,hint,hbody,_⟩ := exists_contactCoreFacet_sphere_disk_chart P hc hstar hF
  apply Set.Subset.antisymm
  · exact closure_minimal interior_subset
      (isCompact_sphere_normalize_contactCoreFacet P hc hstar hF).isClosed
  · have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := by
      exact closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)
    have h := image_closure_subset_closure_image hg.continuous (s := Metric.ball (0 : ℂ) 1)
    rwa [hcl,hbody,hint] at h

end LinePackings
