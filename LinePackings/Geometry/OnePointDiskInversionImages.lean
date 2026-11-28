module

public import LinePackings.Geometry.OnePointDiskInversion
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Exact whole-disk and exterior images of compactified circle inversion -/

public section

namespace LinePackings

open scoped OnePoint

theorem complex_onePoint_disk_inversion_images (I : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hI : Function.Involutive I) (hinfty : I ∞ = ((0 : ℂ) : OnePoint ℂ))
    (hzero : I ((0 : ℂ) : OnePoint ℂ) = ∞)
    (hfinite : ∀ z : ℂ, z ≠ 0 → I (z : OnePoint ℂ) = ↑(star (z⁻¹))) :
    I '' ((↑) '' Metric.closedBall (0 : ℂ) 1) = ((↑) '' Metric.ball (0 : ℂ) 1)ᶜ ∧
    I '' ((↑) '' Metric.ball (0 : ℂ) 1) = ((↑) '' Metric.closedBall (0 : ℂ) 1)ᶜ := by
  have hclosed (x : OnePoint ℂ) :
      I x ∈ ((↑) '' Metric.closedBall (0 : ℂ) 1 : Set (OnePoint ℂ)) ↔
        x ∉ ((↑) '' Metric.ball (0 : ℂ) 1 : Set (OnePoint ℂ)) := by
    induction x using OnePoint.rec with
    | infty =>
      rw [hinfty]
      constructor
      · intro _
        exact OnePoint.infty_notMem_image_coe
      · intro _
        exact ⟨0,by simp only [Metric.mem_closedBall,dist_self,zero_le_one],rfl⟩
    | coe z =>
      by_cases hz : z = 0
      · subst z
        rw [hzero]
        constructor
        · intro h
          exact False.elim (OnePoint.infty_notMem_image_coe h)
        · intro h
          exact False.elim (h ⟨0,by simp only [Metric.mem_ball,dist_self,zero_lt_one],rfl⟩)
      · rw [hfinite z hz]
        simp only [Set.mem_image,OnePoint.some_eq_iff,exists_eq_right,
          Metric.mem_closedBall,Metric.mem_ball,dist_zero_right,norm_star,norm_inv,not_lt]
        exact inv_le_one₀ (norm_pos_iff.mpr hz)
  have hopen (x : OnePoint ℂ) :
      I x ∈ ((↑) '' Metric.ball (0 : ℂ) 1 : Set (OnePoint ℂ)) ↔
        x ∉ ((↑) '' Metric.closedBall (0 : ℂ) 1 : Set (OnePoint ℂ)) := by
    have h := hclosed (I x)
    rw [hI x] at h
    classical
    constructor
    · intro hball hcl
      exact h.mp hcl hball
    · intro hn
      by_contra hball
      exact hn (h.mpr hball)
  constructor
  · ext x
    rw [Set.mem_image_iff_of_inverse hI hI]
    exact hclosed x
  · ext x
    rw [Set.mem_image_iff_of_inverse hI hI]
    exact hopen x

end LinePackings
