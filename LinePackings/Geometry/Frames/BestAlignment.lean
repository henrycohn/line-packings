module

public import LinePackings.Geometry.CompactCongruence
public import LinePackings.Optimality.PackingDisplacements
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Best orthogonal alignment and its algebraic stationarity equations

The compact congruence class supplies a minimizing representative. Composing
two line reflections gives a rational family of plane rotations. Comparing
alignment errors along this family proves stationarity without differentiation.
-/

@[expose] public section

namespace LinePackings

theorem congruent_linearIsometry {d N : ℕ} (X : Configuration d N)
    (U : Space d ≃ₗᵢ[ℝ] Space d) : Congruent X (fun i => U (X i)) := by
  refine ⟨U, Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, ?_⟩
  intro i
  simp only [Equiv.refl_apply, one_smul]

theorem isCompact_congruent_all {d N : ℕ} (X : Configuration d N) :
    IsCompact {Y : Configuration d N | Congruent Y X} := by
  apply (isCompact_closedBall (0 : Configuration d N) ‖X‖).of_isClosed_subset
    (isClosed_congruent X)
  intro Y hY
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg X)).mpr
  obtain ⟨U, e, ε, hε, heq⟩ := hY.symm
  intro i
  rw [heq i, norm_smul, U.norm_map]
  rcases hε i with hi | hi <;> simp only [hi, norm_one, norm_neg, one_mul]
  all_goals exact norm_le_pi_norm X (e i)

theorem exists_best_alignment {d N : ℕ} (P X : Configuration d N) :
    ∃ Q : Configuration d N, Congruent Q X ∧
      displacementEnergy (Q-P) ≤ displacementEnergy (X-P) ∧
      ∀ U : Space d ≃ₗᵢ[ℝ] Space d,
        displacementEnergy (Q-P) ≤ displacementEnergy (fun i => U (Q i)-P i) := by
  have hcont : Continuous (fun Q : Configuration d N => displacementEnergy (Q-P)) := by
    unfold displacementEnergy
    fun_prop
  obtain ⟨Q, hQ, hmin⟩ := (isCompact_congruent_all X).exists_isMinOn
    ⟨X, congruent_refl X⟩ hcont.continuousOn
  refine ⟨Q, hQ, hmin (congruent_refl X), ?_⟩
  intro U
  exact hmin ((congruent_linearIsometry Q U).symm.trans hQ)

noncomputable def planeRotation {d : ℕ} (u v : Space d) (t : ℝ) :
    Space d ≃ₗᵢ[ℝ] Space d :=
  (Submodule.span ℝ {u}).reflection.trans
    (Submodule.span ℝ {u+t • v}).reflection

theorem inner_planeRotation {d : ℕ} (u v p q : Space d) (t : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    inner ℝ p (planeRotation u v t q) = inner ℝ p q +
      (2*t/(1+t^2))*(inner ℝ p v*inner ℝ u q-inner ℝ p u*inner ℝ v q) -
      (2*t^2/(1+t^2))*(inner ℝ p u*inner ℝ u q+inner ℝ p v*inner ℝ v q) := by
  have hnorm : ‖u+t • v‖^2 = 1+t^2 := by
    rw [norm_add_sq_real, real_inner_smul_right, huv, hu, norm_smul, hv,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm u v, huv]
  have hden : 1+t^2 ≠ 0 := by positivity
  have hreflect (w x : Space d) : (Submodule.span ℝ {w}).reflection x =
      (2*inner ℝ w x/‖w‖^2) • w-x := by
    simpa [two_smul, ← add_smul, ← two_mul, mul_div_assoc] using
      Submodule.reflection_singleton_apply (𝕜 := ℝ) w x
  simp only [planeRotation, LinearIsometryEquiv.trans_apply,
    hreflect, hnorm, hu, one_pow, div_one,
    inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    inner_add_right, huu, hvu]
  field_simp
  ring

theorem eq_zero_of_linear_le_quadratic {a b : ℝ}
    (h : ∀ t : ℝ, t*b ≤ t^2*a) : b = 0 := by
  have h1 := h 1
  have hm1 := h (-1)
  have ha : 0 ≤ a := by nlinarith only [h1, hm1]
  have hden : 0 < a+1 := by linarith only [ha]
  have ht := h (b/(a+1))
  have hscaled := mul_le_mul_of_nonneg_right ht (sq_nonneg (a+1))
  have hcalc : (b/(a+1))*b*(a+1)^2 - (b/(a+1))^2*a*(a+1)^2 = b^2 := by
    field_simp
    ring
  nlinarith only [hscaled, hcalc, sq_nonneg b]

theorem best_alignment_stationarity {d N : ℕ} (P Q : Configuration d N)
    (hmin : ∀ U : Space d ≃ₗᵢ[ℝ] Space d,
      displacementEnergy (Q-P) ≤ displacementEnergy (fun i => U (Q i)-P i))
    (u v : Space d) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    ∑ i, (inner ℝ (P i) v*inner ℝ u (Q i) -
      inner ℝ (P i) u*inner ℝ v (Q i)) = 0 := by
  apply eq_zero_of_linear_le_quadratic (a :=
    ∑ i, (inner ℝ (P i) u*inner ℝ u (Q i)+inner ℝ (P i) v*inner ℝ v (Q i)))
  intro t
  let R := planeRotation u v t
  have he := hmin R
  have heq : displacementEnergy (fun i => R (Q i)-P i) =
      displacementEnergy (Q-P) - 2*(2*t/(1+t^2)) *
        (∑ i, (inner ℝ (P i) v*inner ℝ u (Q i)-inner ℝ (P i) u*inner ℝ v (Q i))) +
      2*(2*t^2/(1+t^2)) *
        (∑ i, (inner ℝ (P i) u*inner ℝ u (Q i)+inner ℝ (P i) v*inner ℝ v (Q i))) := by
    simp only [displacementEnergy, Pi.sub_apply, norm_sub_sq_real, R.norm_map,
      real_inner_comm (P _), R, inner_planeRotation u v _ _ t hu hv huv]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq] at he
  have hden : 0 < 1+t^2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_right he hden.le
  field_simp at hscaled
  nlinarith only [hscaled]

end LinePackings
