module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Ring

/-! # Whole-plane coordinates for a retained straight polygon mark

The middle point goes to zero and its neighbors to opposite real rays.
The coordinate change is a genuine real affine equivalence on the whole
plane; the original straight mark is retained.
-/

public section

namespace LinePackings

theorem exists_straight_corner_coordinates (a o b : ℂ) (hab : a ≠ b)
    (ho : o ∈ openSegment ℝ a b) :
    ∃ A : ℂ ≃ᵃ[ℝ] ℝ × ℝ, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      A o = (0,0) ∧ A a = (-s,0) ∧ A b = (t,0) := by
  rw [openSegment_eq_image_lineMap] at ho
  obtain ⟨θ,hθ,hval⟩ := ho
  have hoexpr : o = (1-θ) • a+θ • b :=
    hval.symm.trans (AffineMap.lineMap_apply_module a b θ)
  let d := b-a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  let L : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective (LinearMap.mulLeft ℝ d⁻¹)
    (Equiv.mulLeft₀ d⁻¹ (inv_ne_zero hd)).bijective
  let A := ((AffineEquiv.vaddConst ℝ o).symm.trans L.toAffineEquiv).trans
    Complex.equivRealProdCLM.toLinearEquiv.toAffineEquiv
  have ha : a-o = (-θ) • d := by
    rw [hoexpr]
    change a-((1-θ) • a+θ • b) = (-θ) • (b-a)
    apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,
      Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  have hb : b-o = (1-θ) • d := by
    rw [hoexpr]
    change b-((1-θ) • a+θ • b) = (1-θ) • (b-a)
    apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,
      Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  have hcoord (q : ℝ) : d⁻¹*(q • d) = (q : ℂ) := by
    rw [Complex.real_smul]
    calc
      _ = (q : ℂ)*(d⁻¹*d) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hd,mul_one]
  refine ⟨A,θ,1-θ,hθ.1,sub_pos.mpr hθ.2,?_,?_,?_⟩
  · change ((d⁻¹*(o-o)).re,(d⁻¹*(o-o)).im) = (0,0)
    rw [sub_self,mul_zero]; rfl
  · change ((d⁻¹*(a-o)).re,(d⁻¹*(a-o)).im) = (-θ,0)
    rw [ha,hcoord]; rfl
  · change ((d⁻¹*(b-o)).re,(d⁻¹*(b-o)).im) = (1-θ,0)
    rw [hb,hcoord]; rfl

end LinePackings
