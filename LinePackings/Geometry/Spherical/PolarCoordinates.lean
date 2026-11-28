module

public import LinePackings.Geometry.Spherical.SphericalCoordinates
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Polar representation of every unit vector in the northern hemisphere -/

public section

namespace LinePackings

theorem vector3_eta (x : Space 3) : vector3 (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

theorem norm_sq_coordinates (x : Space 3) :
    ‖x‖^2 = (x 0)^2+(x 1)^2+(x 2)^2 := by
  calc
    _ = inner ℝ x x := (real_inner_self_eq_norm_sq x).symm
    _ = (x 0)^2+(x 1)^2+(x 2)^2 := by
      conv_lhs => rw [← vector3_eta x]
      rw [inner_vector3]
      ring

theorem exists_northern_polarVector (x : Space 3) (hx : ‖x‖ = 1) (hnorth : 0 ≤ x 2) :
    ∃ θ φ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi/2 ∧ x = polarVector θ φ := by
  have hsq : (x 0)^2+(x 1)^2+(x 2)^2 = 1 := by
    rw [← norm_sq_coordinates,hx]
    norm_num
  have hxlo : -1 ≤ x 2 := by linarith only [hnorth]
  have hxhi : x 2 ≤ 1 := by nlinarith only [hsq,sq_nonneg (x 0),sq_nonneg (x 1)]
  let z : ℂ := ⟨x 0,x 1⟩
  have hz : ‖z‖^2 = 1-(x 2)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp only [z]
    nlinarith only [hsq]
  have hs : Real.sin (Real.arccos (x 2)) = ‖z‖ := by
    rw [Real.sin_arccos,← hz,Real.sqrt_sq (norm_nonneg z)]
  refine ⟨Real.arccos (x 2),Complex.arg z,Real.arccos_nonneg _,
    Real.arccos_le_pi_div_two.mpr hnorth,?_⟩
  rw [polarVector,Real.cos_arccos hxlo hxhi,hs,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  exact (vector3_eta x).symm

end LinePackings
