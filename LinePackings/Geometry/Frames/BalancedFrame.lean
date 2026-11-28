module

public import LinePackings.Geometry.Frames.FrameRelations
public import LinePackings.Geometry.BalancedSubsets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Unbiased lines produce distinct balanced subsets of a frame relation. -/

public section
namespace LinePackings
open scoped Classical

/-- Both representatives of distinct unit lines are distinct vectors. -/
theorem signed_representatives_injective {d M : ℕ} (Y : Configuration d M)
    (hY : IsLinePacking Y) :
    Function.Injective (fun p : Fin M × Bool => if p.2 then Y p.1 else -Y p.1) := by
  intro ⟨i, b⟩ ⟨j, c⟩ h
  have hself (k : Fin M) : Y k ≠ -Y k := by
    intro hk
    have hh := congrArg (fun v => inner ℝ (Y k) v) hk
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hY.1 k] at hh
    norm_num at hh
  cases b <;> cases c
  · simp only [Bool.false_eq_true, ite_false, neg_inj] at h
    have hij : i = j := by by_contra hn; exact (hY.2 i j hn).1 h
    exact Prod.ext hij rfl
  · simp only [Bool.false_eq_true, ite_false, ite_true] at h
    have hij : i = j := by
      by_contra hn
      exact (hY.2 j i (Ne.symm hn)).2 h.symm
    subst j
    exact (hself i h.symm).elim
  · simp only [Bool.false_eq_true, ite_false, ite_true] at h
    have hij : i = j := by by_contra hn; exact (hY.2 i j hn).2 h
    subst j
    exact (hself i h).elim
  · simp only [ite_true] at h
    have hij : i = j := by by_contra hn; exact (hY.2 i j hn).1 h
    exact Prod.ext hij rfl

/-- The signs of a vector unbiased to a weighted frame select a balanced
subset of any linear relation among that frame. Reconstruction distinguishes
the patterns from all two representatives of each outside line. -/
theorem balancedSubsets_card_of_unbiased_frame {d N M : ℕ}
    (X : Configuration d N) (a : Fin N → ℝ)
    (hframe : ∀ p q, ∑ i, a i * X i p * X i q = if p = q then 1 else 0)
    (w : Fin N → ℝ) (hrel : (∑ i, w i • X i) = 0)
    (Y : Configuration d M) (hY : IsLinePacking Y)
    (q : ℝ) (hq : 0 < q)
    (hunbiased : ∀ i j, |inner ℝ (X i) (Y j)| = q) :
    2 * M ≤ (balancedSubsets w).card := by
  classical
  let V : Fin M × Bool → Space d := fun p => if p.2 then Y p.1 else -Y p.1
  have hV : Function.Injective V := signed_representatives_injective Y hY
  have habs (p : Fin M × Bool) (i : Fin N) : |inner ℝ (X i) (V p)| = q := by
    dsimp only [V]
    split <;> simp only [inner_neg_right, abs_neg, hunbiased]
  let S : Fin M × Bool → Finset (Fin N) := fun p =>
    Finset.univ.filter (fun i => inner ℝ (X i) (V p) = q)
  have hsign (p : Fin M × Bool) (i : Fin N) :
      inner ℝ (X i) (V p) = if i ∈ S p then q else -q := by
    have hcases := (abs_eq (le_of_lt hq)).mp (habs p i)
    by_cases hi : inner ℝ (X i) (V p) = q
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hi, ite_true]
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hi, ite_false]
      exact hcases.resolve_left hi
  have hbal (p : Fin M × Bool) : S p ∈ balancedSubsets w := by
    apply (mem_balancedSubsets w (S p)).mpr
    have hzero : (∑ i, w i * inner ℝ (X i) (V p)) = 0 := by
      simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using
        congrArg (fun v => inner ℝ v (V p)) hrel
    have hsum : (∑ i, w i * inner ℝ (X i) (V p)) =
        2 * q * (∑ i ∈ S p, w i) - q * (∑ i, w i) := by
      calc
        (∑ i, w i * inner ℝ (X i) (V p)) =
            ∑ i, (2 * q * (if i ∈ S p then w i else 0) - q * w i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hsign]
          split <;> ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have heq : q * (2 * (∑ i ∈ S p, w i) - (∑ i, w i)) = 0 := by
      nlinarith only [hzero, hsum]
    have hh := (mul_eq_zero.mp heq).resolve_left (ne_of_gt hq)
    linarith only [hh]
  let f : Fin M × Bool → {s // s ∈ balancedSubsets w} := fun p => ⟨S p, hbal p⟩
  have hf : Function.Injective f := by
    intro p r hpr
    have hs : S p = S r := congrArg Subtype.val hpr
    apply hV
    apply weighted_frame_ext X a hframe
    intro i
    rw [hsign, hsign, hs]
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_coe, Nat.mul_comm] using hc

/-- Switching each frame representative makes its kernel coefficient
nonnegative. Consequently M unbiased lines give at least 2M balanced subsets
of the absolute Gram-complement coefficients. -/
theorem balancedSubsets_card_frame_complement {d N M : ℕ}
    (X : Configuration d N) (a : Fin N → ℝ)
    (hframe : ∀ p q, ∑ i, a i * X i p * X i q = if p = q then 1 else 0)
    (z : Space N) (hz : ‖z‖ = 1)
    (hgram : ∀ i j, Real.sqrt (a i) * Real.sqrt (a j) * inner ℝ (X i) (X j) + z i * z j =
      if i = j then 1 else 0)
    (Y : Configuration d M) (hY : IsLinePacking Y)
    (q : ℝ) (hq : 0 < q) (hunbiased : ∀ i j, |inner ℝ (X i) (Y j)| = q) :
    2 * M ≤ (balancedSubsets (fun i => |z i * Real.sqrt (a i)|)).card := by
  classical
  let k : Fin N → ℝ := fun i => z i * Real.sqrt (a i)
  let ε : Fin N → ℝ := fun i => if k i < 0 then -1 else 1
  let Z : Configuration d N := fun i => ε i • X i
  have hZframe : ∀ p q, ∑ i, a i * Z i p * Z i q = if p = q then 1 else 0 := by
    intro p q
    rw [← hframe p q]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Z, PiLp.smul_apply, smul_eq_mul, ε]
    split <;> ring
  have hcoef (i : Fin N) : |k i| * ε i = k i := by
    by_cases hi : k i < 0
    · simp only [ε, hi, ite_true, abs_of_neg hi, neg_mul_neg, mul_one]
    · simp only [ε, hi, ite_false, abs_of_nonneg (le_of_not_gt hi), mul_one]
  have hrel : (∑ i, |k i| • Z i) = 0 := by
    simpa only [Z, smul_smul, hcoef, k] using
      weighted_frame_complement_relation X a z hz hgram
  apply balancedSubsets_card_of_unbiased_frame Z a hZframe (fun i => |k i|) hrel Y hY q hq
  intro i j
  simp only [Z, real_inner_smul_left, ε]
  split <;> simp only [neg_one_mul, one_mul, abs_neg, hunbiased]

end LinePackings
