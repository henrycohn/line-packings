module

public import LinePackings.Optimality.PackingDisplacements
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! # Finite positive-stress identities -/

@[expose] public section

namespace LinePackings

noncomputable def stressDegree {N E : ℕ} (u v : Fin E → Fin N) (w : Fin E → ℝ)
    (i : Fin N) : ℝ := ∑ e, w e*((if i = u e then 1 else 0)+(if i = v e then 1 else 0))

noncomputable def stressNeighbor {d N E : ℕ} (p : Configuration d N)
    (u v : Fin E → Fin N) (s w : Fin E → ℝ) (i : Fin N) : Space d :=
  ∑ e, (w e*s e) • ((if i = u e then p (v e) else 0)+(if i = v e then p (u e) else 0))

theorem stressDegree_sum {N E : ℕ} (u v : Fin E → Fin N) (w : Fin E → ℝ)
    (f : Fin N → ℝ) :
    ∑ e, w e*(f (u e)+f (v e)) = ∑ i, stressDegree u v w i*f i := by
  simp only [stressDegree, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem stressNeighbor_sum {d N E : ℕ} (p η : Configuration d N)
    (u v : Fin E → Fin N) (s w : Fin E → ℝ) :
    ∑ e, w e*(s e*(inner ℝ (p (u e)) (η (v e))+inner ℝ (p (v e)) (η (u e)))) =
      ∑ i, inner ℝ (stressNeighbor p u v s w i) (η i) := by
  simp only [stressNeighbor, sum_inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have hint (b : Prop) [Decidable b] (q z : Space d) :
      inner ℝ (if b then q else 0) z = if b then inner ℝ q z else 0 := by
    split_ifs <;> simp
  simp only [real_inner_smul_left, inner_add_left, hint, mul_add, mul_ite,
    mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem weighted_contact_slack_sum {d N E : ℕ} (p η : Configuration d N)
    (u v : Fin E → Fin N) (s w : Fin E → ℝ) {D lam : ℝ}
    (hdegree : ∀ i, stressDegree u v w i = D)
    (hequilibrium : ∀ i, stressNeighbor p u v s w i = lam • p i)
    (hnorm : ∀ i, inner ℝ (p i) (η i) = -(‖η i‖^2)/2) :
    ∑ e, w e*((‖η (u e)‖^2+‖η (v e)‖^2)/2 -
      s e*(inner ℝ (p (u e)) (η (v e))+inner ℝ (p (v e)) (η (u e)))) =
      ((D+lam)/2)*displacementEnergy η := by
  have hdeg := stressDegree_sum u v w (fun i => ‖η i‖^2)
  simp only [hdegree] at hdeg
  have hu : (∑ e, w e*((‖η (u e)‖^2+‖η (v e)‖^2)/2)) =
      (D/2)*displacementEnergy η := by
    simp only [← mul_div_assoc, ← Finset.sum_div, hdeg, displacementEnergy]
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hn : (∑ i, lam*(-(‖η i‖^2)/2)) = -(lam/2)*displacementEnergy η := by
    rw [displacementEnergy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [mul_sub, Finset.sum_sub_distrib, stressNeighbor_sum,
    hequilibrium, real_inner_smul_left, hnorm, hu, hn]
  ring

end LinePackings
