module

public import LinePackings.Geometry.ExtremePolygonCorners
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # An actual generic horizontal-ray coordinate for all original marks

A single nonzero complex multiplier makes the heights of every original
vertex distinct. No perturbation or deletion of marks is used.
-/

public section

namespace LinePackings

theorem real_linearMap_complex_coordinates (f : ℂ →ₗ[ℝ] ℝ) (z : ℂ) :
    f z = z.re*f 1+z.im*f Complex.I := by
  have hz : z = z.re • (1 : ℂ)+z.im • Complex.I := by
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,
      Complex.smul_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
      smul_eq_mul,mul_one,mul_zero,add_zero,zero_add]
  calc
    _ = f (z.re • (1 : ℂ)+z.im • Complex.I) := congrArg f hz
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

theorem exists_complex_mul_im_injective {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n → ℂ) (hv : Function.Injective v) :
    ∃ α : ℂ, α ≠ 0 ∧ Function.Injective (fun i => (α*v i).im) := by
  obtain ⟨f,hf⟩ := exists_linearMap_injective_comp v hv
  let α : ℂ := ⟨f Complex.I,f 1⟩
  have hformula (z : ℂ) : (α*z).im = f z := by
    rw [real_linearMap_complex_coordinates f z,Complex.mul_im]
    change f Complex.I*z.im+f 1*z.re = z.re*f 1+z.im*f Complex.I
    ring
  refine ⟨α,?_,?_⟩
  · intro hzero
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have heq : f (v i) = f (v j) := by
      rw [← hformula,← hformula,hzero,zero_mul,zero_mul]
    have hbad := congrArg Fin.val (hf heq)
    change 0 = 1 at hbad
    exact Nat.zero_ne_one hbad
  · intro i j heq
    apply hf
    exact (hformula (v i)).symm.trans (heq.trans (hformula (v j)))

end LinePackings
