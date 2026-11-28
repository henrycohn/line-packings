module

public import LinePackings.Congruence
public import LinePackings.Optimality.PackingDisplacements
public import LinePackings.Optimality.RigidityMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Scaling and uniform geometric bounds under congruence -/

public section

namespace LinePackings

theorem Congruent.smul {d N : ℕ} {X Y : Configuration d N} (h : Congruent X Y) (a : ℝ) :
    Congruent (a • X) (a • Y) := by
  obtain ⟨U, e, ε, hε, heq⟩ := h
  refine ⟨U, e, ε, hε, ?_⟩
  intro i
  simp only [Pi.smul_apply, heq, map_smul]
  exact smul_comm a (ε i) (U (X (e i)))

theorem congruent_smul_iff {d N : ℕ} (X Y : Configuration d N) {a : ℝ} (ha : a ≠ 0) :
    Congruent (a • X) (a • Y) ↔ Congruent X Y := by
  constructor
  · intro h
    simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h.smul a⁻¹
  · intro h
    exact h.smul a

theorem Congruent.uniform_norm {d N : ℕ} {X Y : Configuration d N}
    (h : Congruent X Y) {r : ℝ} (hX : ∀ i, ‖X i‖ = r) : ∀ i, ‖Y i‖ = r := by
  obtain ⟨U, e, ε, hε, heq⟩ := h
  intro i
  rw [heq i, norm_smul, U.norm_map, hX]
  rcases hε i with hi | hi <;> simp only [hi, norm_one, norm_neg, one_mul]

theorem Congruent.uniform_inner_bound {d N : ℕ} {X Y : Configuration d N}
    (h : Congruent X Y) {c : ℝ}
    (hX : ∀ i j, i ≠ j → |inner ℝ (X i) (X j)| ≤ c) :
    ∀ i j, i ≠ j → |inner ℝ (Y i) (Y j)| ≤ c := by
  obtain ⟨U, e, ε, hε, heq⟩ := h
  intro i j hij
  rw [heq i, heq j, real_inner_smul_left, real_inner_smul_right, U.inner_map_map]
  rcases hε i with hi | hi <;> rcases hε j with hj | hj <;>
    simpa only [hi, hj, one_mul, neg_one_mul, neg_neg, abs_neg] using
      hX (e i) (e j) (e.injective.ne hij)

theorem displacementEnergy_smul {d N : ℕ} (η : Configuration d N) (a : ℝ) :
    displacementEnergy (a • η) = a^2*displacementEnergy η := by
  simp only [displacementEnergy, Pi.smul_apply, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, Finset.mul_sum]

theorem displacementEnergy_le_flatten_norm_sq {N : ℕ} (η : Configuration 3 N) :
    displacementEnergy η ≤ (3*N : ℝ)*‖flattenConfiguration η‖^2 := by
  have hterm (i : Fin N) (k : Fin 3) : (η i k)^2 ≤ ‖flattenConfiguration η‖^2 := by
    have h := norm_le_pi_norm (flattenConfiguration η) (i, k)
    have ha : |η i k| ≤ ‖flattenConfiguration η‖ := by
      simpa only [Real.norm_eq_abs, flattenConfiguration] using h
    nlinarith only [ha, abs_nonneg (η i k), norm_nonneg (flattenConfiguration η),
      sq_abs (η i k)]
  calc
    displacementEnergy η = ∑ i, ∑ k, (η i k)^2 := by
      simp only [displacementEnergy, EuclideanSpace.real_norm_sq_eq]
    _ ≤ ∑ _ : Fin N, ∑ _ : Fin 3, ‖flattenConfiguration η‖^2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hterm i k))
    _ = _ := by simp; ring

end LinePackings
