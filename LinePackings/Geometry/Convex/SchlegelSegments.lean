module

public import LinePackings.Geometry.Convex.SchlegelProjection
public import LinePackings.Geometry.Convex.LinearSectionSegments

/-! # Full straight-segment images under the central projection

Translation to the pole reduces the map to a positive linear section,
followed by affine rescaling. The result is an exact image equality.
-/

public section

namespace LinePackings

theorem schlegel_projection_image_segment {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) (v : E) (hv : 1 < f v) (x y : E)
    (hx : f x ≤ 1) (hy : f y ≤ 1) :
    (fun z : E => v+((f v-1)/(f v-f z)) • (z-v)) '' segment ℝ x y =
      segment ℝ (v+((f v-1)/(f v-f x)) • (x-v))
        (v+((f v-1)/(f v-f y)) • (y-v)) := by
  let T : E →ᵃ[ℝ] E := AffineMap.id ℝ E-AffineMap.const ℝ E v
  let g : E →ₗ[ℝ] ℝ := (-f).toLinearMap
  let L (z : E) := (g z)⁻¹ • z
  let A : E →ᵃ[ℝ] E := AffineMap.const ℝ E v+(f v-1) • AffineMap.id ℝ E
  have hg (z : E) : g (T z) = f v-f z := by
    change -(f (z-v)) = f v-f z
    rw [map_sub,neg_sub]
  have hfun : (fun z : E => v+((f v-1)/(f v-f z)) • (z-v)) = (A ∘ L) ∘ T := by
    funext z
    change v+((f v-1)/(f v-f z)) • (z-v) = v+(f v-1) • ((g (T z))⁻¹ • (z-v))
    rw [hg,smul_smul,div_eq_mul_inv]
  have hxg : 0 < g (T x) := by rw [hg]; exact sub_pos.mpr (hx.trans_lt hv)
  have hyg : 0 < g (T y) := by rw [hg]; exact sub_pos.mpr (hy.trans_lt hv)
  have himage := linearSection_image_segment g (T x) (T y) hxg hyg
  change L '' segment ℝ (T x) (T y) = segment ℝ (L (T x)) (L (T y)) at himage
  rw [hfun,Set.image_comp,Set.image_comp,image_segment ℝ T,himage,image_segment ℝ A]
  exact congrArg₂ (segment ℝ) (congrFun hfun x).symm (congrFun hfun y).symm

end LinePackings
