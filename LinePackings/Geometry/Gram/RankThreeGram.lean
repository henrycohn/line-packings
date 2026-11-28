module

public import LinePackings.Geometry.Circles.TwoCircleReconstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Gram contractions from a pair of unit reference vectors -/

public section

namespace LinePackings.RankThreeGram

/-- Projecting onto two unit vectors and their cross product relates one
Gram entry to the product of two oriented determinants. -/
theorem product_identity (p q x y : Space 3) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hd : 1-(inner ℝ p q)^2 ≠ 0) :
    (1-(inner ℝ p q)^2) * (inner ℝ x y - inner ℝ p x * inner ℝ p y) =
      (inner ℝ q x - inner ℝ p q * inner ℝ p x) *
      (inner ℝ q y - inner ℝ p q * inner ℝ p y) +
      tripleDet p q x * tripleDet p q y := by
  have e := congrArg (fun v => inner ℝ v y) (eq_plane_add_cross (x := x) hp hq hd)
  simp only [inner_add_left,real_inner_smul_left] at e
  rw [real_inner_comm y (spaceCross p q),inner_spaceCross_eq_tripleDet,
    tripleDet_cyclic x p q,tripleDet_cyclic y p q,
    real_inner_comm p x,real_inner_comm q x] at e
  field_simp [hd] at e
  linear_combination e

theorem height_sq (p q x : Space 3) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ = 1)
    (hd : 1-(inner ℝ p q)^2 ≠ 0) :
    (tripleDet p q x)^2 = (1-(inner ℝ p q)^2)*(1-(inner ℝ p x)^2) -
      (inner ℝ q x - inner ℝ p q * inner ℝ p x)^2 := by
  have h := product_identity p q x x hp hq hd
  rw [real_inner_self_eq_norm_sq,hx,one_pow] at h
  linear_combination -h

end LinePackings.RankThreeGram
