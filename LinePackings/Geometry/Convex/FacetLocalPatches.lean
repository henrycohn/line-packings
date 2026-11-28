module

public import LinePackings.Geometry.Contact.ContactFacetConeSections

/-! # Complete connected initial-facet patches at every incident unit pole

The chart preimage is a convex affine slice. Actual regular closure and an
open chart ball produce a nonempty interior patch at a boundary pole as well
as an interior pole. The local closure is exact inside that open neighborhood.
-/

public section

namespace LinePackings

theorem contactCoreFacet_local_patch {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P)
    (p : UnitSphere (Space 3)) (hp : p.val ∈ NormedSpace.normalize '' F) {η : ℝ} (hη : 0 < η) :
    let m := fun w : sphereTangentPlane p => ((gnomonicDisplacementHomeomorph p).symm w).val
    let W := m '' Metric.ball (0 : sphereTangentPlane p) η
    let U := interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}
    (U ∩ W).Nonempty ∧ IsPathConnected (U ∩ W) ∧
      W ∩ closure (U ∩ W) = W ∩ {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
  dsimp only
  let m : sphereTangentPlane p → UnitSphere (Space 3) := fun w => ((gnomonicDisplacementHomeomorph p).symm w).val
  let B := Metric.ball (0 : sphereTangentPlane p) η
  let W := m '' B
  let Q := {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}
  let U := interior Q
  have hm : Topology.IsOpenEmbedding m := isOpenEmbedding_gnomonicTangentNormalization p
  have hW : IsOpen W := hm.isOpenMap _ Metric.isOpen_ball
  have hpW : p ∈ W := by
    refine ⟨0,?_,?_⟩
    · simpa only [B,Metric.mem_ball,dist_self] using hη
    · change ((gnomonicDisplacementHomeomorph p).symm 0).val = p
      rw [gnomonicDisplacementHomeomorph_symm_zero]
  have hreg : closure U = Q := closure_interior_sphere_normalize_contactCoreFacet P hc hstar hF
  have hpcl : p ∈ closure U := hreg.symm ▸ hp
  obtain ⟨z,hzW,hzU⟩ := (mem_closure_iff.mp hpcl) W hW hpW
  have hne : (U ∩ W).Nonempty := ⟨z,hzU,hzW⟩
  let A := B ∩ m ⁻¹' U
  have hconv : Convex ℝ A := (convex_ball (0 : sphereTangentPlane p) η).inter
    (convex_gnomonicTangent_facet_interior_preimage P hF p)
  have himage : m '' A = U ∩ W := by
    change m '' (B ∩ m ⁻¹' U) = U ∩ (m '' B)
    rw [Set.image_inter_preimage,Set.inter_comm]
  have hAne : A.Nonempty := by
    have h := himage.symm ▸ hne
    obtain ⟨_,w,hw,_⟩ := h
    exact ⟨w,hw⟩
  have hpath : IsPathConnected (U ∩ W) := by
    have h := (hconv.isPathConnected hAne).image' hm.continuous.continuousOn
    rwa [himage] at h
  refine ⟨hne,hpath,?_⟩
  ext z
  constructor
  · rintro ⟨hzW,hzcl⟩
    have hzQ : z ∈ Q := hreg ▸ closure_mono Set.inter_subset_left hzcl
    exact ⟨hzW,hzQ⟩
  · rintro ⟨hzW,hzQ⟩
    have hzcl : z ∈ closure U := hreg.symm ▸ hzQ
    have h := hW.inter_closure ⟨hzW,hzcl⟩
    rw [Set.inter_comm W U] at h
    exact ⟨hzW,h⟩

end LinePackings
