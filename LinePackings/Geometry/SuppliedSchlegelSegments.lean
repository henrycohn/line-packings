module

public import LinePackings.Geometry.Convex.SchlegelSegments
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Topology.Homeomorph.Defs

/-! # Entire segment images for the same supplied affine Schlegel chart

The pointwise projection formula of the supplied chart identifies its whole
segment image. No new support, pole, patch homeomorphism or affine chart is
selected, and the full closed source segment is retained.
-/

public section

namespace LinePackings

theorem supplied_schlegel_chart_image_segment {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (C : Set ℂ) (φ : ℂ →ᵃⁱ[ℝ] E) (J : S ≃ₜ C)
    (f : E →L[ℝ] ℝ) (v : E) (hv : 1 < f v) (hbound : ∀ z ∈ S, f z ≤ 1)
    (hJ : ∀ z : S, φ (J z).val = v+((f v-1)/(f v-f z.val)) • (z.val-v))
    (x y : S) (hseg : segment ℝ x.val y.val ⊆ S) :
    (fun z : S => (J z).val) '' {z : S | z.val ∈ segment ℝ x.val y.val} =
      segment ℝ (J x).val (J y).val := by
  apply φ.injective.image_injective
  have hrestrict : φ '' ((fun z : S => (J z).val) ''
      {z : S | z.val ∈ segment ℝ x.val y.val}) =
      (fun z : E => v+((f v-1)/(f v-f z)) • (z-v)) '' segment ℝ x.val y.val := by
    rw [Set.image_image]
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,hz,(hJ z).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hseg hz⟩,hz,hJ _⟩
  rw [hrestrict,schlegel_projection_image_segment f v hv x.val y.val
    (hbound _ x.property) (hbound _ y.property),← hJ x,← hJ y]
  exact (image_segment ℝ φ.toAffineMap _ _).symm

end LinePackings
