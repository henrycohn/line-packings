module

public import LinePackings.Geometry.CodimensionOne
public import LinePackings.Coherence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! The complement of a distinct codimension-one weighted frame has at least
three nonzero coordinates. -/

public section
namespace LinePackings
open scoped Classical

/-- One nonzero complement coordinate would give a zero frame weight; two
would give a repeated line. Both are excluded by the actual frame hypotheses. -/
theorem weighted_frame_complement_support {d : ℕ} (X : Configuration d (d + 1))
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1)
    (a : Fin (d + 1) → ℝ) (ha : ∀ i, 0 < a i)
    (hframe : ∀ p q, ∑ i, a i * X i p * X i q = if p = q then 1 else 0) :
    ∃ z : Space (d + 1), ‖z‖ = 1 ∧
      (∀ i, a i = 1 - (z i)^2) ∧
      (∀ i j, Real.sqrt (a i) * Real.sqrt (a j) * inner ℝ (X i) (X j) + z i * z j =
        if i = j then 1 else 0) ∧ 3 ≤ Fintype.card {i // z i ≠ 0} := by
  classical
  obtain ⟨z, hz, hdiag, hgram⟩ := weighted_frame_gram_complement X hX a
    (fun i => (ha i).le) hframe
  refine ⟨z, hz, hdiag, hgram, ?_⟩
  let S : Finset (Fin (d + 1)) := Finset.univ.filter (fun i => z i ≠ 0)
  have hcard : Fintype.card {i // z i ≠ 0} = S.card := Fintype.card_subtype _
  have hsum : (∑ i ∈ S, (z i)^2) = 1 := by
    calc
      (∑ i ∈ S, (z i)^2) = ∑ i, (z i)^2 := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have hzi : z i = 0 := by simpa only [S, Finset.mem_filter, Finset.mem_univ,
          true_and, not_not] using hi
        rw [hzi, zero_pow (by decide : 2 ≠ 0)]
      _ = inner ℝ z z := by simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two]
      _ = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
  rw [hcard]
  by_contra hn
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum
    norm_num at hsum
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    rw [hi, Finset.sum_singleton] at hsum
    have hiw := ha i
    rw [hdiag i, hsum] at hiw
    norm_num at hiw
  · obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp h2
    rw [hS, Finset.sum_pair hij] at hsum
    have hai : a i = (z j)^2 := by linarith only [hdiag i, hsum]
    have haj : a j = (z i)^2 := by linarith only [hdiag j, hsum]
    have hg := hgram i j
    rw [ite_eq_right hij] at hg
    have he : Real.sqrt (a i) * Real.sqrt (a j) * inner ℝ (X i) (X j) = -(z i * z j) :=
      eq_neg_of_add_eq_zero_left hg
    have hsquare : a i * a j * (inner ℝ (X i) (X j))^2 = (z i)^2 * (z j)^2 := by
      have h := congrArg (fun t : ℝ => t^2) he
      simpa only [mul_pow, neg_sq, Real.sq_sqrt (ha i).le, Real.sq_sqrt (ha j).le] using h
    rw [hai, haj, mul_comm ((z j)^2) ((z i)^2)] at hsquare
    have hp : (z i)^2 * (z j)^2 ≠ 0 := by
      rw [← haj, ← hai]
      exact mul_ne_zero (ne_of_gt (ha j)) (ne_of_gt (ha i))
    have hv : (inner ℝ (X i) (X j))^2 = 1 :=
      mul_left_cancel₀ hp (by simpa only [mul_one] using hsquare)
    have habs : |inner ℝ (X i) (X j)| = 1 :=
      (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs, one_pow] using hv)
    have hlt := (abs_inner_le_coherence X hij).trans_lt hc
    rw [habs] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt

end LinePackings
