module

public import LinePackings.Geometry.Spherical.SphericalCoordinates
public import LinePackings.Geometry.Gram.GramCongruence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The positive-height frame of an independent unit seed

The public parameter carrier is exactly the positive-definite unit
three-by-three Gram locus, given by its two nontrivial leading minors.
Both square roots and both coordinate divisions are valid everywhere on
this carrier. The solution of three prescribed scalar products is admitted
only after its full existence and uniqueness theorem is proved.
-/

@[expose] public section

namespace LinePackings

abbrev SeedGram := {g : Fin 3 → ℝ //
  0 < 1-(g 0)^2 ∧ 0 < 1+2*(g 0)*(g 1)*(g 2)-(g 0)^2-(g 1)^2-(g 2)^2}

namespace SeedGram

def a (g : SeedGram) : ℝ := g.val 0
def b (g : SeedGram) : ℝ := g.val 1
def c (g : SeedGram) : ℝ := g.val 2

noncomputable def q (g : SeedGram) : ℝ := Real.sqrt (1-g.a^2)
noncomputable def h (g : SeedGram) : ℝ := (g.c-g.a*g.b)/g.q
noncomputable def t (g : SeedGram) : ℝ := Real.sqrt (1-g.b^2-g.h^2)

theorem q_pos (g : SeedGram) : 0 < g.q := Real.sqrt_pos.mpr g.property.1

theorem q_sq (g : SeedGram) : g.q^2 = 1-g.a^2 := Real.sq_sqrt g.property.1.le

theorem h_mul_q (g : SeedGram) : g.h*g.q = g.c-g.a*g.b :=
  div_mul_cancel₀ _ g.q_pos.ne'

theorem third_square_pos (g : SeedGram) : 0 < 1-g.b^2-g.h^2 := by
  have heq : (1-g.b^2-g.h^2)*g.q^2 = 1+2*g.a*g.b*g.c-g.a^2-g.b^2-g.c^2 := by
    calc
      _ = (1-g.b^2)*g.q^2-(g.h*g.q)^2 := by ring
      _ = (1-g.b^2)*(1-g.a^2)-(g.c-g.a*g.b)^2 := by rw [q_sq, h_mul_q]
      _ = _ := by ring
  have hp : 0 < (1-g.b^2-g.h^2)*g.q^2 := by rw [heq]; exact g.property.2
  by_contra hn
  exact (not_le_of_gt hp) (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (sq_nonneg _))

theorem t_pos (g : SeedGram) : 0 < g.t := Real.sqrt_pos.mpr g.third_square_pos

theorem t_sq (g : SeedGram) : g.t^2 = 1-g.b^2-g.h^2 := Real.sq_sqrt g.third_square_pos.le

noncomputable def points (g : SeedGram) : Configuration 3 3 :=
  ![vector3 1 0 0, vector3 g.a g.q 0, vector3 g.b g.h g.t]

theorem points_zero (g : SeedGram) : g.points 0 = vector3 1 0 0 := rfl
theorem points_one (g : SeedGram) : g.points 1 = vector3 g.a g.q 0 := rfl
theorem points_two (g : SeedGram) : g.points 2 = vector3 g.b g.h g.t := rfl

noncomputable def matrix (g : SeedGram) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,g.a,g.b; g.a,1,g.c; g.b,g.c,1]

theorem points_inner (g : SeedGram) (i j : Fin 3) :
    inner ℝ (g.points i) (g.points j) = g.matrix i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num only [points, matrix, Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, inner_vector3,
      mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero] <;>
    nlinarith only [g.q_sq, g.h_mul_q, g.t_sq]

theorem points_norm (g : SeedGram) (i : Fin 3) : ‖g.points i‖ = 1 := by
  have hdiag : g.matrix i i = 1 := by fin_cases i <;> rfl
  have hs := (g.points_inner i i).trans hdiag
  rw [real_inner_self_eq_norm_sq] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hs)

private theorem inner_vector3_coordinates (a b c : ℝ) (x : Space 3) :
    inner ℝ (vector3 a b c) x = a*x 0+b*x 1+c*x 2 := by
  simp [vector3, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ]
  ring

theorem inner_injective (g : SeedGram) :
    Function.Injective (fun x : Space 3 => fun i : Fin 3 => inner ℝ (g.points i) x) := by
  intro x y hxy
  have h0 := congrFun hxy 0
  have h1 := congrFun hxy 1
  have h2 := congrFun hxy 2
  dsimp only at h0 h1 h2
  rw [points_zero, inner_vector3_coordinates, inner_vector3_coordinates] at h0
  rw [points_one, inner_vector3_coordinates, inner_vector3_coordinates] at h1
  rw [points_two, inner_vector3_coordinates, inner_vector3_coordinates] at h2
  simp only [one_mul, zero_mul, add_zero] at h0 h1
  have hx1 : x 1 = y 1 := by
    rw [h0] at h1
    exact mul_left_cancel₀ g.q_pos.ne' (add_left_cancel h1)
  have hx2 : x 2 = y 2 := by
    rw [h0, hx1] at h2
    exact mul_left_cancel₀ g.t_pos.ne' (add_left_cancel h2)
  ext k
  fin_cases k
  · exact h0
  · exact hx1
  · exact hx2

private theorem formula_inner (g : SeedGram) (r : Fin 3 → ℝ) (i : Fin 3) :
    inner ℝ (g.points i)
      (vector3 (r 0) ((r 1-g.a*r 0)/g.q)
        ((r 2-g.b*r 0-g.h*((r 1-g.a*r 0)/g.q))/g.t)) = r i := by
  have hq := g.q_pos.ne'
  have ht := g.t_pos.ne'
  fin_cases i <;> norm_num only [points, Matrix.cons_val_zero', Matrix.cons_val_succ',
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, inner_vector3,
    one_mul, zero_mul, add_zero, zero_add]
  · rfl
  · change _ = r 1
    field_simp
    ring
  · change _ = r 2
    field_simp
    ring

theorem existsUnique_coordinates (g : SeedGram) (r : Fin 3 → ℝ) :
    ∃! x : Space 3, ∀ i : Fin 3, inner ℝ (g.points i) x = r i := by
  refine ⟨vector3 (r 0) ((r 1-g.a*r 0)/g.q)
    ((r 2-g.b*r 0-g.h*((r 1-g.a*r 0)/g.q))/g.t), formula_inner g r, ?_⟩
  intro y hy
  exact g.inner_injective (funext (fun i => (hy i).trans (formula_inner g r i).symm))

noncomputable def coordinates (g : SeedGram) (r : Fin 3 → ℝ) : Space 3 :=
  Classical.choose (g.existsUnique_coordinates r).exists

theorem coordinates_inner (g : SeedGram) (r : Fin 3 → ℝ) (i : Fin 3) :
    inner ℝ (g.points i) (g.coordinates r) = r i :=
  (Classical.choose_spec (g.existsUnique_coordinates r).exists) i

theorem coordinates_eq_iff (g : SeedGram) (r : Fin 3 → ℝ) (x : Space 3) :
    g.coordinates r = x ↔ ∀ i : Fin 3, inner ℝ (g.points i) x = r i := by
  constructor
  · intro hx
    rw [← hx]
    exact g.coordinates_inner r
  · intro hx
    exact g.inner_injective (funext (fun i => (g.coordinates_inner r i).trans (hx i).symm))

theorem coordinates_eq_formula (g : SeedGram) (r : Fin 3 → ℝ) :
    g.coordinates r = vector3 (r 0) ((r 1-g.a*r 0)/g.q)
      ((r 2-g.b*r 0-g.h*((r 1-g.a*r 0)/g.q))/g.t) :=
  (g.coordinates_eq_iff r _).mpr (formula_inner g r)

end SeedGram
end LinePackings
