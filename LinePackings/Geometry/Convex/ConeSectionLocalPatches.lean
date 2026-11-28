module

public import LinePackings.Geometry.Convex.ConeChartSlices
public import LinePackings.Geometry.Topology.OpenEmbeddingBoundaries

/-! # Local patches of regular closed cone sections

Only the complete section's regular closure is needed in addition to the
cone structure. No common hemisphere or pole-interior assumption is made.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem convex_gnomonicTangent_cone_interior_preimage (p : UnitSphere E) (C : PointedCone ℝ E) :
    Convex ℝ ((fun w : sphereTangentPlane p => ((gnomonicDisplacementHomeomorph p).symm w).val) ⁻¹'
      interior {z : UnitSphere E | z.val ∈ C}) := by
  have hm := isOpenEmbedding_gnomonicTangentNormalization p
  rw [hm.isOpenMap.preimage_interior_eq_interior_preimage hm.continuous]
  exact (convex_gnomonicTangent_cone_preimage p C).interior

theorem cone_section_local_patch (C : PointedCone ℝ E)
    (hreg : closure (interior {z : UnitSphere E | z.val ∈ C}) = {z : UnitSphere E | z.val ∈ C})
    (p : UnitSphere E) (hp : p.val ∈ C) {η : ℝ} (hη : 0 < η) :
    let m := fun w : sphereTangentPlane p => ((gnomonicDisplacementHomeomorph p).symm w).val
    let W := m '' Metric.ball (0 : sphereTangentPlane p) η
    let U := interior {z : UnitSphere E | z.val ∈ C}
    (U ∩ W).Nonempty ∧ IsPathConnected (U ∩ W) ∧
      W ∩ closure (U ∩ W) = W ∩ {z : UnitSphere E | z.val ∈ C} := by
  dsimp only
  let m : sphereTangentPlane p → UnitSphere E := fun w => ((gnomonicDisplacementHomeomorph p).symm w).val
  let B := Metric.ball (0 : sphereTangentPlane p) η
  let W := m '' B
  let Q := {z : UnitSphere E | z.val ∈ C}
  let U := interior Q
  have hm : Topology.IsOpenEmbedding m := isOpenEmbedding_gnomonicTangentNormalization p
  have hW : IsOpen W := hm.isOpenMap _ Metric.isOpen_ball
  have hpW : p ∈ W := by
    refine ⟨0,?_,?_⟩
    · simpa only [B,Metric.mem_ball,dist_self] using hη
    · change ((gnomonicDisplacementHomeomorph p).symm 0).val = p
      rw [gnomonicDisplacementHomeomorph_symm_zero]
  have hreg' : closure U = Q := hreg
  have hpQ : p ∈ Q := hp
  have hpcl : p ∈ closure U := hreg'.symm ▸ hpQ
  obtain ⟨z,hzW,hzU⟩ := (mem_closure_iff.mp hpcl) W hW hpW
  have hne : (U ∩ W).Nonempty := ⟨z,hzU,hzW⟩
  let A := B ∩ m ⁻¹' U
  have hconv : Convex ℝ A := (convex_ball (0 : sphereTangentPlane p) η).inter
    (convex_gnomonicTangent_cone_interior_preimage p C)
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
    have hzQ : z ∈ Q := hreg' ▸ closure_mono Set.inter_subset_left hzcl
    exact ⟨hzW,hzQ⟩
  · rintro ⟨hzW,hzQ⟩
    have hzcl : z ∈ closure U := hreg'.symm ▸ hzQ
    have h := hW.inter_closure ⟨hzW,hzcl⟩
    rw [Set.inter_comm W U] at h
    exact ⟨hzW,h⟩

end LinePackings
