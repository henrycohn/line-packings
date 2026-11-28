module

public import LinePackings.Arithmetic.LegendrePolynomials
public import LinePackings.Coherence
public import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-! # Linear programming bounds from the nonzero Legendre coefficients -/

public section

namespace LinePackings

theorem legendre_sum_lower_bound_of_terms {N : ℕ} (X : Configuration 3 N)
    (a : Fin 8 → ℝ)
    (hterms : ∀ m, 0 ≤ a m * ∑ i, ∑ j, legendreValue (2*m.val) (inner ℝ (X i) (X j)))
    (f : ℝ → ℝ) (hf : ∀ t, f t = ∑ m : Fin 8, a m*legendreValue (2*m.val) t) :
    a 0*(N:ℝ)^2 ≤ ∑ i, ∑ j, f (inner ℝ (X i) (X j)) := by
  have heq : (∑ i, ∑ j, f (inner ℝ (X i) (X j))) =
      ∑ m : Fin 8, a m*(∑ i, ∑ j, legendreValue (2*m.val) (inner ℝ (X i) (X j))) := by
    simp_rw [hf]
    calc
      _ = ∑ i, ∑ m : Fin 8, ∑ j, a m*legendreValue (2*m.val) (inner ℝ (X i) (X j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = ∑ m : Fin 8, ∑ i, ∑ j, a m*legendreValue (2*m.val) (inner ℝ (X i) (X j)) :=
        Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  rw [heq]
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun m : Fin 8 => a m*(∑ i, ∑ j,
      legendreValue (2*m.val) (inner ℝ (X i) (X j))))
    (fun m _ => hterms m) (Finset.mem_univ 0)
  simpa [legendreValue_zero, pow_two, mul_assoc] using h

private theorem coherence_gt_of_sum_lower_bound {N : ℕ} (hN : 0 < N)
    (X : Configuration 3 N) (hX : ∀ i, ‖X i‖ = 1) (a : ℝ) (f : ℝ → ℝ)
    (hlo : a*(N:ℝ)^2 ≤ ∑ i, ∑ j, f (inner ℝ (X i) (X j)))
    (s : ℝ) (hneg : ∀ t, |t| ≤ s → f t ≤ 0) (hstrict : f 1 < N*a) :
    s < coherence X := by
  classical
  by_contra h
  have hcoh : coherence X ≤ s := le_of_not_gt h
  have hhi : (∑ i, ∑ j, f (inner ℝ (X i) (X j))) ≤ (N:ℝ)*f 1 := by
    calc
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, if i = j then f 1 else 0 := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        by_cases hij : i = j
        · subst j
          simp only [ite_true, real_inner_self_eq_norm_sq, hX, one_pow, le_refl]
        · rw [ite_eq_right hij]
          exact hneg _ ((abs_inner_le_coherence X hij).trans hcoh)
      _ = _ := by simp
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hbad := lt_of_le_of_lt (hlo.trans hhi) (mul_lt_mul_of_pos_left hstrict hN')
  have heq : (N:ℝ)*(N*a) = a*(N:ℝ)^2 := by ring
  rw [heq] at hbad
  exact (lt_irrefl _ hbad)

theorem coherence_gt_of_legendre_terms {N : ℕ} (hN : 0 < N)
    (X : Configuration 3 N) (hX : ∀ i, ‖X i‖ = 1)
    (a : Fin 8 → ℝ)
    (hterms : ∀ m, 0 ≤ a m * ∑ i, ∑ j, legendreValue (2*m.val) (inner ℝ (X i) (X j)))
    (f : ℝ → ℝ) (hf : ∀ t, f t = ∑ m : Fin 8, a m*legendreValue (2*m.val) t)
    (s : ℝ) (hneg : ∀ t, |t| ≤ s → f t ≤ 0) (hstrict : f 1 < N*a 0) :
    s < coherence X :=
  coherence_gt_of_sum_lower_bound hN X hX (a 0) f
    (legendre_sum_lower_bound_of_terms X a hterms f hf) s hneg hstrict

/-- Evaluate the weighted terms above the constant in a sparse Legendre expansion. -/
@[expose] noncomputable def legendreTermSum : List (ℕ × ℚ) → ℝ → ℝ
  | [], _ => 0
  | (k,a) :: l, t => (a : ℝ)*legendreValue k t + legendreTermSum l t

/-- Positivity of the sampled Legendre kernel for a fixed configuration and degree. -/
@[expose] def LegendreKernelNonneg {N : ℕ} (X : Configuration 3 N) (k : ℕ) : Prop :=
  ∀ w : Fin N → ℝ, 0 ≤ ∑ i, ∑ j, w i*w j*legendreValue k (inner ℝ (X i) (X j))

private theorem termSum_nonneg {N : ℕ} (X : Configuration 3 N) (terms : List (ℕ × ℚ))
    (hw : terms.Forall (fun a => 0 ≤ a.2))
    (hk : terms.Forall (fun a => LegendreKernelNonneg X a.1)) :
    0 ≤ ∑ i, ∑ j, legendreTermSum terms (inner ℝ (X i) (X j)) := by
  induction terms with
  | nil => simp [legendreTermSum]
  | cons a l ih =>
    obtain ⟨hw,hl⟩ := (List.forall_cons _ _ _).mp hw
    obtain ⟨hk,hk'⟩ := (List.forall_cons _ _ _).mp hk
    simp only [legendreTermSum, Finset.sum_add_distrib, ← Finset.mul_sum]
    apply add_nonneg _ (ih hl hk')
    apply mul_nonneg (Rat.cast_nonneg.mpr hw)
    simpa only [one_mul] using hk (fun _ => 1)

/-- With constant term one, only the degrees present in the certificate need a kernel proof. -/
theorem coherence_gt_of_sparse_legendre {N : ℕ} (hN : 0 < N)
    (X : Configuration 3 N) (hX : ∀ i, ‖X i‖ = 1) (terms : List (ℕ × ℚ))
    (hw : terms.Forall (fun a => 0 ≤ a.2))
    (hk : terms.Forall (fun a => LegendreKernelNonneg X a.1)) (s : ℝ)
    (hneg : ∀ t, |t| ≤ s → 1 + legendreTermSum terms t ≤ 0)
    (hdiag : 1 + legendreTermSum terms 1 < N) : s < coherence X := by
  apply coherence_gt_of_sum_lower_bound hN X hX 1 (fun t => 1 + legendreTermSum terms t) ?_
    s hneg (by simpa only [mul_one] using hdiag)
  calc
    _ = ∑ _i : Fin N, ∑ _j : Fin N, (1:ℝ) := by simp [pow_two]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      exact le_add_of_nonneg_right (termSum_nonneg X terms hw hk)

end LinePackings
