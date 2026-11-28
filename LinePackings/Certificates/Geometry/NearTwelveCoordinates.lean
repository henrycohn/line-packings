module

public import LinePackings.DimensionThree.Twelve.Stress
import LinePackings.Geometry.Spherical.SphericalCoordinates
import LinePackings.Geometry.Frames.BestAlignment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # The twelve reference lines in the frame used by the certificates

The first three unscaled representatives are `(a,-1,-1)`,
`(a,-1,1)`, `(a,1,-1)`, where `a=1+√2`. The coordinate axes of their
positive-height frame point along `(a,-1,-1)`, `(a,-1,a²+1)`, `(1,a,0)`.
-/

@[expose] public section
namespace LinePackings.Certificates
namespace TwelveFrame

def order : Equiv.Perm (Fin 12) where
  toFun := ![3,2,1,0,6,7,5,4,10,9,11,8]
  invFun := ![3,2,1,0,7,6,4,5,11,9,8,10]
  left_inv := by decide
  right_inv := by decide

def flip (i : Fin 12) : ℤ := if i = 4 ∨ i = 5 ∨ i = 8 ∨ i = 10 then -1 else 1
noncomputable def raw (i : Fin 12) : Space 3 := (flip i : ℝ) • TwelveStress.raw (order i)

noncomputable def a : ℝ := 1 + Real.sqrt 2
noncomputable def side : ℝ := Real.sqrt (a^2 + 1)
noncomputable def squareRadius : ℝ := a^2 + 2

noncomputable def inFrame (u : Space 3) : Space 3 :=
  vector3 ((a * u 0 - u 1 - u 2) / squareRadius)
    ((a * u 0 - u 1 + (a^2 + 1) * u 2) / (squareRadius * side))
    ((u 0 + a * u 1) / (TwelveStress.radius * side))

private theorem preserve (v w : Space 3) :
    inner ℝ (inFrame v) (inFrame w) = inner ℝ v w / squareRadius := by
  have hr : TwelveStress.radius ^ 2 = squareRadius := Real.sq_sqrt (by
    change 0 ≤ a^2+2
    positivity)
  have hs : side ^ 2 = a^2 + 1 := Real.sq_sqrt (by positivity)
  have hR : squareRadius ≠ 0 := (show 0 < a^2+2 by positivity).ne'
  have hS : a^2 + 1 ≠ 0 := (show 0 < a^2+1 by positivity).ne'
  have hdot : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
    simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
  rw [inFrame, inFrame, inner_vector3, hdot]
  simp only [div_mul_div_comm, ← sq, mul_pow, hr, hs]
  field_simp [hR, hS]
  dsimp only [squareRadius]
  ring

private noncomputable def ordered (i : Fin 12) : Space 3 := (flip i : ℝ) • rhombicuboctahedralLines (order i)

private theorem congruent_ordered : Congruent rhombicuboctahedralLines ordered := by
  refine (congruent_reindex _ order).trans (congruent_signs _ _ ?_)
  intro i
  unfold flip
  split <;> simp

theorem congruent_frame : Congruent rhombicuboctahedralLines (fun i => inFrame (raw i)) := by
  have hraw (i : Fin 12) : raw i = TwelveStress.radius • ordered i := by
    rw [raw, TwelveStress.raw_eq_scaled]
    exact smul_comm _ _ _
  obtain ⟨U,hU⟩ := exists_linearIsometryEquiv_of_gram_eq ordered (fun i => inFrame (raw i)) (by
    intro i j
    rw [preserve, hraw, hraw, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
    have hr : TwelveStress.radius^2 = squareRadius := Real.sq_sqrt (by
      change 0 ≤ a^2+2
      positivity)
    rw [hr, mul_div_cancel_left₀ _ (show squareRadius ≠ 0 from (show 0 < a^2+2 by positivity).ne')])
  exact congruent_ordered.trans ((funext hU) ▸ congruent_linearIsometry ordered U)

end TwelveFrame

/-- The rhombicuboctahedral reference in the labels and axes of the frame. -/
noncomputable def twelveFrame : Configuration 3 12 := fun i => TwelveFrame.inFrame (TwelveFrame.raw i)

end LinePackings.Certificates
