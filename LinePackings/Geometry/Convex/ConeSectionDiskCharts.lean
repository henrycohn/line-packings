module

public import LinePackings.Geometry.Convex.ConeChartSlices
public import LinePackings.Geometry.Contact.ContactTangentDirections
public import LinePackings.Geometry.Topology.OpenEmbeddingBoundaries
public import Mathlib.Analysis.Convex.GaugeRescale

/-! # One disk chart for a compact hemispherical cone section

The complete unit section is carried into a convex affine slice by the
whole gnomonic chart. The slice need not contain its coordinate origin.
An actual interior point is supplied to the general convex-body disk theorem.
-/

public section

namespace LinePackings

theorem exists_hemispherical_cone_section_disk_chart (C : PointedCone ℝ (Space 3))
    (hcompact : IsCompact {z : UnitSphere (Space 3) | z.val ∈ C})
    (hint : (interior {z : UnitSphere (Space 3) | z.val ∈ C}).Nonempty)
    (a : UnitSphere (Space 3)) (ha : ∀ z : UnitSphere (Space 3), z.val ∈ C → 0 < inner ℝ a.val z.val) :
    ∃ g : ℂ → UnitSphere (Space 3), Topology.IsOpenEmbedding g ∧
      g '' Metric.ball (0 : ℂ) 1 = interior {z : UnitSphere (Space 3) | z.val ∈ C} ∧
      g '' Metric.closedBall (0 : ℂ) 1 = {z : UnitSphere (Space 3) | z.val ∈ C} ∧
      g '' Metric.sphere (0 : ℂ) 1 = frontier {z : UnitSphere (Space 3) | z.val ∈ C} := by
  obtain ⟨U⟩ := exists_sphereTangentPlane_complex_isometry a
  let Q := {z : UnitSphere (Space 3) | z.val ∈ C}
  let m : sphereTangentPlane a → UnitSphere (Space 3) := fun w => ((gnomonicDisplacementHomeomorph a).symm w).val
  let f : ℂ → UnitSphere (Space 3) := m ∘ U.symm
  have hm : Topology.IsOpenEmbedding m := isOpenEmbedding_gnomonicTangentNormalization a
  have hf := hm.comp U.symm.toHomeomorph.isOpenEmbedding
  change Topology.IsOpenEmbedding f at hf
  have hQrange : Q ⊆ Set.range f := by
    intro z hz
    let w := gnomonicDisplacementHomeomorph a ⟨z,ha z hz⟩
    refine ⟨U w,?_⟩
    change ((gnomonicDisplacementHomeomorph a).symm (U.symm (U w))).val = z
    rw [U.symm_apply_apply]
    exact congrArg Subtype.val ((gnomonicDisplacementHomeomorph a).symm_apply_apply ⟨z,ha z hz⟩)
  let K := f ⁻¹' Q
  have hconv : Convex ℝ K := by
    change Convex ℝ (U.symm ⁻¹' (m ⁻¹' Q))
    exact (convex_gnomonicTangent_cone_preimage a C).linear_preimage U.symm.toLinearMap
  have himage : f '' K = Q := Set.image_preimage_eq_of_subset hQrange
  have hKcompact : IsCompact K := hf.isEmbedding.isCompact_iff.mpr (himage.symm ▸ hcompact)
  have hiImage : f '' interior K = interior Q :=
    (image_interior_of_isOpenEmbedding hf K).trans (congrArg interior himage)
  have hKint : (interior K).Nonempty := by
    have h : (f '' interior K).Nonempty := hiImage.symm ▸ hint
    obtain ⟨_,w,hw,_⟩ := h
    exact ⟨w,hw⟩
  have hclosed : IsClosed (f '' K) := (hKcompact.image hf.continuous).isClosed
  obtain ⟨h,hi,hbody,hfront⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hKint hKcompact.isBounded
  rw [hKcompact.isClosed.closure_eq] at hbody
  have hback (S : Set ℂ) : h.symm '' (h '' S) = S := by
    simp only [Set.image_image,h.symm_apply_apply,Set.image_id']
  have hiBack : h.symm '' Metric.ball (0 : ℂ) 1 = interior K := by rw [← hi]; exact hback _
  have hcBack : h.symm '' Metric.closedBall (0 : ℂ) 1 = K := by rw [← hbody]; exact hback _
  have hfBack : h.symm '' Metric.sphere (0 : ℂ) 1 = frontier K := by rw [← hfront]; exact hback _
  let g := f ∘ h.symm
  have hg := hf.comp h.symm.isOpenEmbedding
  refine ⟨g,hg,?_,?_,?_⟩
  · change (fun z => f (h.symm z)) '' Metric.ball (0 : ℂ) 1 = _
    rw [← Set.image_image f (⇑h.symm),hiBack,hiImage]
  · change (fun z => f (h.symm z)) '' Metric.closedBall (0 : ℂ) 1 = _
    rw [← Set.image_image f (⇑h.symm),hcBack,himage]
  · change (fun z => f (h.symm z)) '' Metric.sphere (0 : ℂ) 1 = _
    rw [← Set.image_image f (⇑h.symm),hfBack,image_frontier_of_isOpenEmbedding hf hclosed,himage]

end LinePackings
