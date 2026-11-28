module

public import LinePackings.Geometry.PositiveStress
import Mathlib.Tactic.Ring

/-!
# Equilibrium identities with nonconstant weighted degrees

The actual stress at a vertex is tested against every reference vector.
These tests imply vector equilibrium without a spanning hypothesis: the
residual itself is a linear combination of the reference vectors. The
displacement identities retain each vertex's own weighted degree.
-/

public section

namespace LinePackings

theorem stressNeighbor_inner {d N E : ℕ} (p : Configuration d N)
    (u v : Fin E → Fin N) (s w : Fin E → ℝ) (i : Fin N) (z : Space d) :
    inner ℝ (stressNeighbor p u v s w i) z =
      ∑ e, (w e*s e)*((if i = u e then inner ℝ (p (v e)) z else 0)+
        (if i = v e then inner ℝ (p (u e)) z else 0)) := by
  have hif (b : Prop) [Decidable b] (q : Space d) :
      inner ℝ (if b then q else 0) z = if b then inner ℝ q z else 0 := by
    split_ifs <;> simp
  simp only [stressNeighbor, sum_inner, real_inner_smul_left, inner_add_left, hif]

theorem stress_equilibrium_of_inner {d N E : ℕ} (p : Configuration d N)
    (u v : Fin E → Fin N) (s w : Fin E → ℝ) (c : ℝ)
    (hgram : ∀ i j, ∑ e, (w e*s e)*
      ((if i = u e then inner ℝ (p (v e)) (p j) else 0)+
       (if i = v e then inner ℝ (p (u e)) (p j) else 0)) =
      c*stressDegree u v w i*inner ℝ (p i) (p j)) :
    ∀ i, stressNeighbor p u v s w i = (c*stressDegree u v w i) • p i := by
  intro i
  let r := stressNeighbor p u v s w i - (c*stressDegree u v w i) • p i
  have hr (j : Fin N) : inner ℝ r (p j) = 0 := by
    dsimp only [r]
    rw [inner_sub_left, stressNeighbor_inner, real_inner_smul_left, hgram, sub_self]
  have hself : inner ℝ r r = 0 := by
    have hif (b : Prop) [Decidable b] (j : Fin N) :
        inner ℝ r (if b then p j else 0) = 0 := by
      split_ifs <;> simp only [hr, inner_zero_right]
    change inner ℝ r (stressNeighbor p u v s w i - (c*stressDegree u v w i) • p i) = 0
    simp only [inner_sub_right, real_inner_smul_right, hr, mul_zero,
      stressNeighbor, inner_sum, inner_add_right, hif, add_zero, Finset.sum_const_zero, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

theorem stress_linear_identity {d N E : ℕ} (p η : Configuration d N)
    (u v : Fin E → Fin N) (s w : Fin E → ℝ) (c : ℝ)
    (heq : ∀ i, stressNeighbor p u v s w i = (c*stressDegree u v w i) • p i) :
    (∑ e, w e*(s e*(inner ℝ (p (u e)) (η (v e))+inner ℝ (p (v e)) (η (u e))))) =
      c*∑ i, stressDegree u v w i*inner ℝ (p i) (η i) := by
  rw [stressNeighbor_sum]
  simp only [heq, real_inner_smul_left, Finset.mul_sum, mul_assoc]

theorem weighted_contact_slack_sum_variable {d N E : ℕ} (p η : Configuration d N)
    (u v : Fin E → Fin N) (s w : Fin E → ℝ) (c : ℝ)
    (heq : ∀ i, stressNeighbor p u v s w i = (c*stressDegree u v w i) • p i)
    (hnorm : ∀ i, inner ℝ (p i) (η i) = -(‖η i‖^2)/2) :
    (∑ e, w e*((‖η (u e)‖^2+‖η (v e)‖^2)/2 -
      s e*(inner ℝ (p (u e)) (η (v e))+inner ℝ (p (v e)) (η (u e))))) =
      ((1+c)/2)*∑ i, stressDegree u v w i*‖η i‖^2 := by
  have hlin := stress_linear_identity p η u v s w c heq
  have hn : (∑ i, stressDegree u v w i*inner ℝ (p i) (η i)) =
      -(∑ i, stressDegree u v w i*‖η i‖^2)/2 := by
    calc
      _ = ∑ i, -(stressDegree u v w i*‖η i‖^2)/2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hnorm]
        ring
      _ = _ := by rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hu : (∑ e, w e*((‖η (u e)‖^2+‖η (v e)‖^2)/2)) =
      (∑ i, stressDegree u v w i*‖η i‖^2)/2 := by
    calc
      _ = (∑ e, w e*(‖η (u e)‖^2+‖η (v e)‖^2))/2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro e he
        ring
      _ = _ := congrArg (fun t : ℝ => t/2) (stressDegree_sum u v w (fun i => ‖η i‖^2))
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hu, hlin, hn]
  ring

end LinePackings
