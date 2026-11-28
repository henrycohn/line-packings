module

public import LinePackings.Arithmetic.LegendrePositive
public import LinePackings.Arithmetic.SparseLegendreBounds

/-!
# The finite Legendre linear-programming inequality

All eight kernel inequalities are supplied by proved concrete certificates.
This generic polynomial lemma retains only the source's scalar coefficient,
interval, and diagonal conditions. Concrete packing bounds discharge them.
-/

public section

namespace LinePackings

theorem legendre_sum_lower_bound {N : ℕ} (X : Configuration 3 N)
    (hX : ∀ i, ‖X i‖ = 1) (a : Fin 8 → ℝ) (ha : ∀ m, 0 ≤ a m)
    (f : ℝ → ℝ) (hf : ∀ t, f t = ∑ m : Fin 8, a m*legendreValue (2*m.val) t) :
    a 0*(N:ℝ)^2 ≤ ∑ i, ∑ j, f (inner ℝ (X i) (X j)) :=
  legendre_sum_lower_bound_of_terms X a (fun m => mul_nonneg (ha m) (sum_legendre_even_nonneg m X hX)) f hf

theorem coherence_gt_of_legendre_bound {N : ℕ} (hN : 0 < N)
    (X : Configuration 3 N) (hX : ∀ i, ‖X i‖ = 1)
    (a : Fin 8 → ℝ) (ha : ∀ m, 0 ≤ a m) (_ha0 : 0 < a 0)
    (f : ℝ → ℝ) (hf : ∀ t, f t = ∑ m : Fin 8, a m*legendreValue (2*m.val) t)
    (s : ℝ) (hneg : ∀ t, |t| ≤ s → f t ≤ 0) (hstrict : f 1 < N*a 0) :
    s < coherence X :=
  coherence_gt_of_legendre_terms hN X hX a
    (fun m => mul_nonneg (ha m) (sum_legendre_even_nonneg m X hX)) f hf s hneg hstrict

end LinePackings
