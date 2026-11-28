module

public import LinePackings.Geometry.Gram.GramStatistics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gram moments of one-point extensions of a fixed configuration -/

public section

namespace LinePackings

theorem Congruent.sum_even_inner {d N : ℕ} {X Y : Configuration d N}
    (h : Congruent X Y) (n : ℕ) :
    (∑ i, ∑ j, (inner ℝ (X i) (X j))^(2*n)) =
      ∑ i, ∑ j, (inner ℝ (Y i) (Y j))^(2*n) := by
  simpa only [pow_abs_two_mul] using h.sum_abs_inner (fun x : ℝ => x^(2*n))

theorem sum_inner_power_snoc {d N : ℕ} (X : Configuration d N) (z : Space d)
    (hz : ‖z‖ = 1) (n : ℕ) :
    (∑ i : Fin (N+1), ∑ j : Fin (N+1), (inner ℝ ((Fin.snoc X z : Configuration d (N+1)) i) ((Fin.snoc X z : Configuration d (N+1)) j))^n) =
      (∑ i, ∑ j, (inner ℝ (X i) (X j))^n)+2*(∑ i, (inner ℝ (X i) z)^n)+1 := by
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Finset.sum_add_distrib, real_inner_self_eq_norm_sq, hz, one_pow]
  have hsym : (∑ i, (inner ℝ z (X i))^n) = ∑ i, (inner ℝ (X i) z)^n := by
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm]
  rw [hsym]
  ring

theorem Congruent.snoc_sum_even_inner {d N : ℕ} (X : Configuration d N)
    {z w : Space d} (h : Congruent (Fin.snoc X z) (Fin.snoc X w))
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ) :
    (∑ i, (inner ℝ (X i) z)^(2*n)) = ∑ i, (inner ℝ (X i) w)^(2*n) := by
  have hm := h.sum_even_inner n
  rw [sum_inner_power_snoc X z hz, sum_inner_power_snoc X w hw] at hm
  linarith only [hm]

end LinePackings
