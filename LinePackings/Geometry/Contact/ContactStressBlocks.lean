module

public import LinePackings.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stress bounds for a principal block induced by a matching -/

public section

namespace LinePackings

/-- A nonnegative equilibrium of unit directions gives each individual
weight at most half the total weight. This applies to the common-radius
contact tangents after normalization. -/
theorem twice_weight_le_sum_of_unit_equilibrium {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : ι → E) (a : ι → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 ≤ a i) (hzero : ∑ i, a i • u i = 0) (i : ι) :
    2 * a i ≤ ∑ j, a j := by
  classical
  have hz := congrArg (fun v => inner ℝ (u i) v) hzero
  simp only [inner_sum,real_inner_smul_right,inner_zero_right] at hz
  have hn (j : ι) : 0 ≤ a j * (1+inner ℝ (u i) (u j)) :=
    mul_nonneg (ha j) (by linarith only [neg_one_le_real_inner_of_norm_eq_one (hu i) (hu j)])
  have hle := Finset.single_le_sum (f := fun j => a j * (1+inner ℝ (u i) (u j)))
    (fun j _ => hn j) (Finset.mem_univ i)
  simp only [mul_add,mul_one,Finset.sum_add_distrib,hz,add_zero,real_inner_self_eq_norm_sq,hu,one_pow]
    at hle
  linarith only [hle]

/-- The two-vertex block of a stress matrix is positive definite when both
diagonal entries strictly dominate the common off-diagonal magnitude. -/
theorem stress_edge_block_pos {c a b w x y : ℝ} (hc : 1/2 < c) (ha : 0 < a) (hb : 0 < b)
    (hw : 0 ≤ w) (hwa : 2*w ≤ a) (hwb : 2*w ≤ b) (negative : Bool)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < c*a*x^2 + c*b*y^2 - (if negative then -2 else 2)*w*x*y := by
  have hpa : 0 < c*a-w := by
    linarith only [mul_pos (show 0 < c-1/2 by linarith only [hc]) ha,hwa]
  have hpb : 0 < c*b-w := by
    linarith only [mul_pos (show 0 < c-1/2 by linarith only [hc]) hb,hwb]
  have hdiag : 0 < (c*a-w)*x^2 + (c*b-w)*y^2 := by
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (mul_pos hpa (sq_pos_of_ne_zero hx)) (mul_nonneg hpb.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hpa.le (sq_nonneg _)) (mul_pos hpb (sq_pos_of_ne_zero hy))
  cases negative
  · have heq : c*a*x^2+c*b*y^2-2*w*x*y = (c*a-w)*x^2+(c*b-w)*y^2+w*(x-y)^2 := by ring
    exact heq.symm ▸ (add_pos_of_pos_of_nonneg hdiag (mul_nonneg hw (sq_nonneg _)))
  · have heq : c*a*x^2+c*b*y^2-(-2)*w*x*y = (c*a-w)*x^2+(c*b-w)*y^2+w*(x+y)^2 := by ring
    exact heq.symm ▸ (add_pos_of_pos_of_nonneg hdiag (mul_nonneg hw (sq_nonneg _)))

end LinePackings
