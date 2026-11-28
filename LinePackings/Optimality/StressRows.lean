module

public import LinePackings.Optimality.VariableStress
import Mathlib.Tactic.Ring

/-!
# Signed inverse-row bounds from a positive stress

Adding a multiple of equilibrium makes all contact-row coefficients
nonnegative. The norm rows and contact inequalities then give the exact
vertexwise coefficient bound used in the quantitative isolation certificate.
Weighted degrees need not be constant.
-/

public section

namespace LinePackings

theorem stressDegree_add_mul {N E : ℕ} (u v : Fin E → Fin N)
    (a w : Fin E → ℝ) (t : ℝ) (i : Fin N) :
    stressDegree u v (fun e => a e+t*w e) i =
      stressDegree u v a i+t*stressDegree u v w i := by
  simp only [stressDegree, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem stress_row_le {N E : ℕ} (u v : Fin E → Fin N) (w : Fin E → ℝ)
    (c : ℝ) (q ν : Fin N → ℝ) (L : Fin E → ℝ)
    (bn : Fin N → ℝ) (be : Fin E → ℝ) (t D : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hnorm : ∀ i, ν i = -(q i)/2)
    (hcontact : ∀ e, L e ≤ (q (u e)+q (v e))/2)
    (heq : (∑ e, w e*L e) = c*∑ i, stressDegree u v w i*ν i)
    (hshift : ∀ e, 0 ≤ be e+t*w e)
    (hrow : ∀ i, (stressDegree u v be i-bn i+t*(1+c)*stressDegree u v w i)/2 ≤ D) :
    (∑ i, bn i*ν i)+(∑ e, be e*L e) ≤ D*∑ i, q i := by
  have hidentity : (∑ i, bn i*ν i)+(∑ e, be e*L e) =
      (∑ i, (bn i-t*c*stressDegree u v w i)*ν i)+(∑ e, (be e+t*w e)*L e) := by
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    rw [heq]
    ring
  have hupper : (∑ e, (be e+t*w e)*L e) ≤
      ∑ e, (be e+t*w e)*((q (u e)+q (v e))/2) :=
    Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hcontact e) (hshift e))
  have hinc : (∑ e, (be e+t*w e)*((q (u e)+q (v e))/2)) =
      (∑ i, stressDegree u v (fun e => be e+t*w e) i*q i)/2 := by
    calc
      _ = (∑ e, (be e+t*w e)*(q (u e)+q (v e)))/2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro e he
        ring
      _ = _ := congrArg (fun x : ℝ => x/2) (stressDegree_sum u v (fun e => be e+t*w e) q)
  rw [hidentity]
  calc
    _ ≤ (∑ i, (bn i-t*c*stressDegree u v w i)*ν i)+
        ∑ e, (be e+t*w e)*((q (u e)+q (v e))/2) := add_le_add le_rfl hupper
    _ = ∑ i, ((stressDegree u v be i-bn i+t*(1+c)*stressDegree u v w i)/2)*q i := by
      rw [hinc, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hnorm, stressDegree_add_mul]
      ring
    _ ≤ ∑ i, D*q i := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hrow i) (hq i))
    _ = _ := (Finset.mul_sum ..).symm

theorem stress_displacement_row_le {N E : ℕ} (p Q : Configuration 3 N)
    (hp : ∀ i, ‖p i‖ = 1) (hQ : ∀ i, ‖Q i‖ = 1)
    (u v : Fin E → Fin N) (s w : Fin E → ℝ) (c : ℝ)
    (hs : ∀ e, s e = 1 ∨ s e = -1)
    (hcontact : ∀ e, s e*inner ℝ (p (u e)) (p (v e)) = c)
    (hbound : ∀ e, |inner ℝ (Q (u e)) (Q (v e))| ≤ c)
    (heq : ∀ i, stressNeighbor p u v s w i = (c*stressDegree u v w i) • p i)
    (bn : Fin N → ℝ) (be : Fin E → ℝ) (t D : ℝ)
    (hshift : ∀ e, 0 ≤ be e+t*w e)
    (hrow : ∀ i, (stressDegree u v be i-bn i+t*(1+c)*stressDegree u v w i)/2 ≤ D) :
    (∑ i, bn i*inner ℝ (p i) (Q i-p i))+
      (∑ e, be e*(s e*(inner ℝ (p (u e)) (Q (v e)-p (v e))+
        inner ℝ (p (v e)) (Q (u e)-p (u e))))) ≤ D*displacementEnergy (Q-p) := by
  let η := Q-p
  have hnorm (i : Fin N) : inner ℝ (p i) (η i) = -(‖η i‖^2)/2 := by
    apply inner_displacement_of_equal_norm
    simpa only [η, Pi.sub_apply, ← add_sub_assoc, add_sub_cancel_left, hp] using hQ i
  have hlin (e : Fin E) : s e*(inner ℝ (p (u e)) (η (v e))+
      inner ℝ (p (v e)) (η (u e))) ≤ (‖η (u e)‖^2+‖η (v e)‖^2)/2 := by
    apply signed_contact_displacement_le (hs e) (hcontact e)
    simpa only [η, Pi.sub_apply, ← add_sub_assoc, add_sub_cancel_left] using hbound e
  exact stress_row_le u v w c (fun i => ‖η i‖^2) (fun i => inner ℝ (p i) (η i))
    (fun e => s e*(inner ℝ (p (u e)) (η (v e))+inner ℝ (p (v e)) (η (u e))))
    bn be t D (fun i => sq_nonneg _) hnorm hlin (stress_linear_identity p η u v s w c heq)
    hshift hrow

end LinePackings
