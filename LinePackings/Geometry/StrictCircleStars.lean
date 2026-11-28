module

public import LinePackings.Geometry.Circles.CircleHulls
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Normalize

/-! # A strict finite circle star surrounds the origin

Three distinct unit-circle generators supply a genuine planar interior.
If the origin were outside that interior, a nonzero separating functional
would contradict the positive inner-product test in its own unit direction.
-/

public section

namespace LinePackings

theorem zero_mem_interior_circleHull_of_strict_star {K : Set ℂ}
    (hK : K.Finite) (hcard : 3 ≤ K.ncard) (hnorm : ∀ z ∈ K, ‖z‖ = 1)
    (hstar : ∀ w : ℂ, ‖w‖ = 1 → ∃ z ∈ K, 0 < inner ℝ w z) :
    (0 : ℂ) ∈ interior (convexHull ℝ K) := by
  by_contra hnot
  obtain ⟨f,hf,hbound⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ K) hnot (circleHull_interior_nonempty hK hcard hnorm)
  let ν := (InnerProductSpace.toDual ℝ ℂ).symm f
  have hrep (z : ℂ) : inner ℝ ν z = f z := InnerProductSpace.toDual_symm_apply
  have hν : ν ≠ 0 := by
    intro hzero
    apply hf
    ext z
    have h := hrep z
    rw [hzero,inner_zero_left] at h
    exact h.symm
  obtain ⟨z,hz,hpos⟩ := hstar (NormedSpace.normalize ν) (NormedSpace.norm_normalize hν)
  rw [NormedSpace.normalize,real_inner_smul_left,hrep] at hpos
  have hfpos : 0 < f z := (mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hν))).mp hpos
  have hle := hbound z (subset_convexHull ℝ K hz)
  rw [map_zero] at hle
  exact (not_lt_of_ge hle) hfpos

end LinePackings
