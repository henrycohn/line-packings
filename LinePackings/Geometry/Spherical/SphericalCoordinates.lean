module

public import LinePackings.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Scalar products and norms for latitude coordinates -/

public section

namespace LinePackings

theorem inner_vector3 (a b c d e f : ℝ) :
    inner ℝ (vector3 a b c) (vector3 d e f) = a*d+b*e+c*f := by
  simp [vector3, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  ring

theorem norm_vector3_eq_one {a b c : ℝ} (h : a^2+b^2+c^2 = 1) :
    ‖vector3 a b c‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, inner_vector3]
  nlinarith only [h]

theorem inner_latitude (r s t u α β : ℝ) :
    inner ℝ (vector3 (r*Real.cos α) (r*Real.sin α) t)
      (vector3 (s*Real.cos β) (s*Real.sin β) u) =
        r*s*Real.cos (α-β)+t*u := by
  rw [inner_vector3, Real.cos_sub]
  ring

theorem norm_latitude {r t : ℝ} (h : r^2+t^2 = 1) (α : ℝ) :
    ‖vector3 (r*Real.cos α) (r*Real.sin α) t‖ = 1 := by
  apply norm_vector3_eq_one
  nlinarith only [Real.sin_sq_add_cos_sq α, h]

theorem norm_polarVector (θ φ : ℝ) : ‖polarVector θ φ‖ = 1 := by
  apply norm_latitude
  exact Real.sin_sq_add_cos_sq θ

theorem inner_latitude_polar (r t α θ φ : ℝ) :
    inner ℝ (vector3 (r*Real.cos α) (r*Real.sin α) t) (polarVector θ φ) =
      r*Real.sin θ*Real.cos (φ-α)+t*Real.cos θ := by
  rw [polarVector, inner_latitude, Real.cos_sub, Real.cos_sub]
  ring

end LinePackings
