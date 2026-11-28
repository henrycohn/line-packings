module

public import LinePackings.Geometry.Spherical.PolarCoordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Actual ambient rotations and reflections of the azimuth -/

@[expose] public section

namespace LinePackings

noncomputable def azimuthRotation (α : ℝ) : Space 3 ≃ₗᵢ[ℝ] Space 3 where
  toFun x := vector3 (Real.cos α*x 0-Real.sin α*x 1)
    (Real.sin α*x 0+Real.cos α*x 1) (x 2)
  invFun x := vector3 (Real.cos α*x 0+Real.sin α*x 1)
    (-Real.sin α*x 0+Real.cos α*x 1) (x 2)
  left_inv x := by
    have h := Real.sin_sq_add_cos_sq α
    ext i
    fin_cases i <;> simp [vector3]
    · nlinarith only [congrArg (fun t : ℝ => t*x 0) h]
    · nlinarith only [congrArg (fun t : ℝ => t*x 1) h]
  right_inv x := by
    have h := Real.sin_sq_add_cos_sq α
    ext i
    fin_cases i <;> simp [vector3]
    · nlinarith only [congrArg (fun t : ℝ => t*x 0) h]
    · nlinarith only [congrArg (fun t : ℝ => t*x 1) h]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [vector3] <;> ring
  map_smul' t x := by
    ext i
    fin_cases i <;> simp [vector3] <;> ring
  norm_map' x := by
    change ‖vector3 (Real.cos α*x 0-Real.sin α*x 1)
      (Real.sin α*x 0+Real.cos α*x 1) (x 2)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_coordinates,norm_sq_coordinates]
    simp [vector3]
    nlinarith only [congrArg (fun t : ℝ => t*((x 0)^2+(x 1)^2)) (Real.sin_sq_add_cos_sq α)]

noncomputable def azimuthReflection : Space 3 ≃ₗᵢ[ℝ] Space 3 where
  toFun x := vector3 (x 0) (-x 1) (x 2)
  invFun x := vector3 (x 0) (-x 1) (x 2)
  left_inv x := by ext i; fin_cases i <;> simp [vector3]
  right_inv x := by ext i; fin_cases i <;> simp [vector3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [vector3]
    ring
  map_smul' t x := by ext i; fin_cases i <;> simp [vector3]
  norm_map' x := by
    change ‖vector3 (x 0) (-x 1) (x 2)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_coordinates,norm_sq_coordinates]
    simp [vector3]

theorem azimuthRotation_vector3 (α x y z : ℝ) :
    azimuthRotation α (vector3 x y z) =
      vector3 (Real.cos α*x-Real.sin α*y) (Real.sin α*x+Real.cos α*y) z := rfl

theorem azimuthReflection_vector3 (x y z : ℝ) :
    azimuthReflection (vector3 x y z) = vector3 x (-y) z := rfl

theorem azimuthRotation_polarVector (α θ φ : ℝ) :
    azimuthRotation α (polarVector θ φ) = polarVector θ (φ+α) := by
  rw [polarVector,azimuthRotation_vector3,polarVector,Real.cos_add,Real.sin_add]
  congr 1 <;> ring

theorem azimuthReflection_polarVector (θ φ : ℝ) :
    azimuthReflection (polarVector θ φ) = polarVector θ (-φ) := by
  rw [polarVector,azimuthReflection_vector3,polarVector,Real.cos_neg,Real.sin_neg]
  congr 1
  ring

end LinePackings
