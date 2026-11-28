module

public import LinePackings.DimensionThree.Ten.Construction
public import LinePackings.Geometry.Spherical.AzimuthIsometries
public import LinePackings.Geometry.ConfigurationExtensions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Actual core-preserving azimuth symmetries of the complete ten-line extension -/

@[expose] public section

namespace LinePackings

def core10RotationOrder : Equiv.Perm (Fin 9) where
  toFun := ![1,2,3,4,5,0,7,8,6]
  invFun := ![5,0,1,2,3,4,8,6,7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def core10RotationSigns : Fin 9 → ℝ := ![1,1,1,1,1,1,1,1,-1]

def core10ReflectionOrder : Equiv.Perm (Fin 9) where
  toFun := ![0,5,4,3,2,1,8,7,6]
  invFun := ![0,5,4,3,2,1,8,7,6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def core10ReflectionSigns : Fin 9 → ℝ := ![1,1,1,1,1,1,-1,-1,-1]

theorem core10RotationSigns_eq (i : Fin 9) :
    core10RotationSigns i = 1 ∨ core10RotationSigns i = -1 := by
  fin_cases i <;> norm_num [core10RotationSigns]

theorem core10ReflectionSigns_eq (i : Fin 9) :
    core10ReflectionSigns i = 1 ∨ core10ReflectionSigns i = -1 := by
  fin_cases i <;> norm_num [core10ReflectionSigns]

theorem azimuthRotation_core10 (i : Fin 9) :
    azimuthRotation (Real.pi/3) (core10 i) =
      core10RotationSigns i • core10 (core10RotationOrder i) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hc : coherence10*Real.sqrt 3 = 3*radius10/2 := by
    rw [← radius10_mul_sqrt_three]
    nlinarith only [congrArg (fun t : ℝ => radius10*t) hs]
  rw [core10_eq_coordinates]
  fin_cases i <;>
    norm_num [core10Coordinates,core10RotationOrder,core10RotationSigns,azimuthRotation_vector3,
      Real.cos_pi_div_three,Real.sin_pi_div_three]
  all_goals ext k; fin_cases k <;> simp [vector3] <;>
    nlinarith only [radius10_mul_sqrt_three,hc,hs]

theorem azimuthReflection_core10 (i : Fin 9) :
    azimuthReflection (core10 i) =
      core10ReflectionSigns i • core10 (core10ReflectionOrder i) := by
  rw [core10_eq_coordinates]
  fin_cases i <;>
    norm_num [core10Coordinates,core10ReflectionOrder,core10ReflectionSigns,azimuthReflection_vector3]
  all_goals ext k; fin_cases k <;> simp [vector3]
  all_goals ring

theorem tenLines_congruent_add_pi_div_three (θ φ : ℝ) :
    Congruent (tenLines θ φ) (tenLines θ (φ+Real.pi/3)) := by
  have h := congruent_snoc_of_core_symmetry core10 (azimuthRotation (Real.pi/3))
    core10RotationOrder core10RotationSigns core10RotationSigns_eq azimuthRotation_core10
    (polarVector θ φ)
  simpa only [azimuthRotation_polarVector,tenLines] using h

theorem tenLines_congruent_neg_azimuth (θ φ : ℝ) :
    Congruent (tenLines θ φ) (tenLines θ (-φ)) := by
  have h := congruent_snoc_of_core_symmetry core10 azimuthReflection
    core10ReflectionOrder core10ReflectionSigns core10ReflectionSigns_eq azimuthReflection_core10
    (polarVector θ φ)
  simpa only [azimuthReflection_polarVector,tenLines] using h

theorem tenLines_congruent_nat_period (θ φ : ℝ) (n : ℕ) :
    Congruent (tenLines θ φ) (tenLines θ (φ+(n:ℝ)*(Real.pi/3))) := by
  induction n with
  | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using congruent_refl (tenLines θ φ)
  | succ n ih =>
    have h := ih.trans (tenLines_congruent_add_pi_div_three θ (φ+(n:ℝ)*(Real.pi/3)))
    have ha : φ+((n+1:ℕ):ℝ)*(Real.pi/3) = φ+(n:ℝ)*(Real.pi/3)+Real.pi/3 := by
      push_cast
      ring
    rw [ha]
    exact h

theorem tenLines_congruent_int_period (θ φ : ℝ) (n : ℤ) :
    Congruent (tenLines θ φ) (tenLines θ (φ+(n:ℝ)*(Real.pi/3))) := by
  cases n with
  | ofNat n => exact tenLines_congruent_nat_period θ φ n
  | negSucc n =>
    have h := (tenLines_congruent_nat_period θ (φ-((n:ℝ)+1)*(Real.pi/3)) (n+1)).symm
    have ha : φ-((n:ℝ)+1)*(Real.pi/3)+((n+1:ℕ):ℝ)*(Real.pi/3) = φ := by
      push_cast
      ring
    rw [ha] at h
    have hb : φ+((Int.negSucc n : ℤ):ℝ)*(Real.pi/3) = φ-((n:ℝ)+1)*(Real.pi/3) := by
      push_cast
      ring
    rw [hb]
    exact h

end LinePackings
