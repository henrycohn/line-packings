module

public import LinePackings.Geometry.OnePointDiskInversionImages
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # The whole convex cap maps onto the compactified exterior with fixed boundary

One ambient normalization and one circle inversion are retained. Conjugating
the inversion fixes every original boundary coordinate, including all corners.
-/

public section

namespace LinePackings

open scoped OnePoint

theorem onePointCongr_image_coe (h : ℂ ≃ₜ ℂ) (S : Set ℂ) :
    h.onePointCongr '' ((↑) '' S) = (↑) '' (h '' S) := by
  rw [Set.image_image,Set.image_image]
  rfl

theorem exists_convex_onePoint_cap {C : Set ℂ} (hC : IsCompact C) (hconv : Convex ℝ C)
    (hne : (interior C).Nonempty) :
    ∃ h : ℂ ≃ₜ ℂ,
      h '' interior C = Metric.ball 0 1 ∧ h '' C = Metric.closedBall 0 1 ∧
      h '' frontier C = Metric.sphere 0 1 ∧
    ∃ I : OnePoint ℂ ≃ₜ OnePoint ℂ,
      Function.Involutive I ∧ I ∞ = ((0 : ℂ) : OnePoint ℂ) ∧ I ((0 : ℂ) : OnePoint ℂ) = ∞ ∧
      (∀ z : ℂ, z ≠ 0 → I (z : OnePoint ℂ) = ↑(star (z⁻¹))) ∧
    ∃ R : C → OnePoint ℂ,
      Topology.IsClosedEmbedding R ∧
      (∀ z, R z = h.onePointCongr.symm (I ((h z.val : ℂ) : OnePoint ℂ))) ∧
      Set.range R = ((↑) '' interior C)ᶜ ∧
      R '' {z : C | z.val ∈ interior C} = ((↑) '' C)ᶜ ∧
      (∀ z : C, z.val ∈ frontier C → R z = (z.val : OnePoint ℂ)) := by
  obtain ⟨h,hi,hcl,hfr⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hC.isBounded
  rw [hC.isClosed.closure_eq] at hcl
  obtain ⟨I,hI,hIinfty,hIzero,hIfinite,hIfix⟩ := exists_complex_onePoint_disk_inversion
  obtain ⟨hIclosed,hIopen⟩ := complex_onePoint_disk_inversion_images I hI hIinfty hIzero hIfinite
  let H := h.onePointCongr
  let k (z : C) : OnePoint ℂ := ↑(h z.val)
  let R : C → OnePoint ℂ := H.symm ∘ I ∘ k
  have hkc : Continuous k := OnePoint.continuous_coe.comp (h.continuous.comp continuous_subtype_val)
  have hki : Function.Injective k := by
    intro x y heq
    exact Subtype.ext (h.injective (OnePoint.coe_injective heq))
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hRemb : Topology.IsClosedEmbedding R :=
    H.symm.isClosedEmbedding.comp (I.isClosedEmbedding.comp (hkc.isClosedEmbedding hki))
  have hk : Set.range k = (↑) '' Metric.closedBall (0 : ℂ) 1 := by
    change Set.range (((↑) : ℂ → OnePoint ℂ) ∘ h ∘ (Subtype.val : C → ℂ)) = _
    rw [Set.range_comp,Set.range_comp,Subtype.range_coe_subtype]
    change ((↑) : ℂ → OnePoint ℂ) '' (h '' C) = _
    rw [hcl]
  have htransport (S : Set ℂ) : H.symm '' ((↑) '' (h '' S)) = (↑) '' S := by
    rw [← onePointCongr_image_coe h S,Set.image_image]
    change (fun z : OnePoint ℂ => H.symm (H z)) '' ((↑) '' S) = _
    simp only [Homeomorph.symm_apply_apply,Set.image_id']
  have hRrange : Set.range R = ((↑) '' interior C)ᶜ := by
    change Set.range (H.symm ∘ I ∘ k) = _
    rw [Set.range_comp,Set.range_comp,hk,hIclosed,H.symm.image_compl,← hi,htransport]
  have hkint : k '' {z : C | z.val ∈ interior C} = (↑) '' Metric.ball (0 : ℂ) 1 := by
    have hv : (Subtype.val : C → ℂ) '' {z : C | z.val ∈ interior C} = interior C := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact hw
      · intro hz
        exact ⟨⟨z,interior_subset hz⟩,hz,rfl⟩
    change (((↑) : ℂ → OnePoint ℂ) ∘ h ∘ Subtype.val) '' _ = _
    rw [Set.image_comp,Set.image_comp,hv,hi]
  have hRint : R '' {z : C | z.val ∈ interior C} = ((↑) '' C)ᶜ := by
    change (H.symm ∘ I ∘ k) '' _ = _
    rw [Set.image_comp,Set.image_comp,hkint,hIopen,H.symm.image_compl,← hcl,htransport]
  refine ⟨h,hi,hcl,hfr,I,hI,hIinfty,hIzero,hIfinite,R,hRemb,fun _ => rfl,hRrange,hRint,?_⟩
  intro z hz
  have hnorm : ‖h z.val‖ = 1 := by
    have hm : h z.val ∈ Metric.sphere (0 : ℂ) 1 := hfr ▸ Set.mem_image_of_mem h hz
    simpa only [Metric.mem_sphere,dist_zero_right] using hm
  change H.symm (I ((h z.val : ℂ) : OnePoint ℂ)) = (z.val : OnePoint ℂ)
  rw [hIfix _ hnorm]
  exact H.symm_apply_apply (z.val : OnePoint ℂ)

end LinePackings
