module

public import LinePackings.Geometry.Frames.BalancedFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Six unbiased lines determine the complement of a five-vector frame. -/

public section
namespace LinePackings
open scoped Classical

/-- Four equal nonzero relation weights and one zero force the four nonzero
squared complement coordinates to equal 1/4. -/
theorem five_frame_squares (z : Space 5) (hz : ‖z‖ = 1)
    (a : Fin 5 → ℝ) (ha : ∀ i, 0 < a i) (hdiag : ∀ i, a i = 1 - (z i)^2)
    (k : Fin 5) (hk : z k = 0) (hunique : ∀ i, z i = 0 → i = k)
    (hequal : ∀ i j, i ≠ k → j ≠ k →
      |z i * Real.sqrt (a i)| = |z j * Real.sqrt (a j)|) :
    ∀ i, i ≠ k → (z i)^2 = 1 / 4 := by
  classical
  have hsum : (∑ i, (z i)^2) = 1 := by
    calc
      (∑ i, (z i)^2) = inner ℝ z z := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two]
      _ = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
  have hpos (i : Fin 5) (hi : i ≠ k) : 0 < (z i)^2 :=
    sq_pos_of_ne_zero (fun h => hi (hunique i h))
  have hsquares (i j : Fin 5) (hi : i ≠ k) (hj : j ≠ k) : (z i)^2 = (z j)^2 := by
    have he := congrArg (fun t : ℝ => t^2) (hequal i j hi hj)
    simp only [sq_abs, mul_pow, Real.sq_sqrt (ha i).le, Real.sq_sqrt (ha j).le] at he
    rw [hdiag i, hdiag j] at he
    have hfactor : ((z i)^2 - (z j)^2) * (1 - (z i)^2 - (z j)^2) = 0 := by
      nlinarith only [he]
    by_contra hn
    have hpair : (z i)^2 + (z j)^2 = 1 := by
      have hzero := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hn)
      linarith only [hzero]
    have hij : i ≠ j := fun h => hn (congrArg (fun t => (z t)^2) h)
    have hlt : ({k, i, j} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
      have hb : ({k, i, j} : Finset (Fin 5)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      norm_num only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hlk : l ≠ k := by intro h; subst l; exact hl (by simp)
    have hil : i ≠ l := by intro h; subst l; exact hl (by simp)
    have hjl : j ≠ l := by intro h; subst l; exact hl (by simp)
    have hbound := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j, l} : Finset (Fin 5)))
      (fun t _ _ => sq_nonneg (z t))
    rw [Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl, hsum] at hbound
    linarith only [hpair, hbound, hpos l hlk]
  intro i hi
  have hs : (∑ j, (z j)^2) = (4 : ℝ) * (z i)^2 := by
    calc
      (∑ j, (z j)^2) = ∑ j, (if j = k then 0 else (z i)^2) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = k
        · simp only [hj, hk, zero_pow (by decide : 2 ≠ 0), ite_true]
        · rw [ite_eq_right hj, hsquares j i hj hi]
      _ = (4 : ℝ) * (z i)^2 := by
        simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem]
  linarith only [hs, hsum]

/-- A positive five-vector frame in four dimensions admitting six distinct
unbiased lines has exactly one zero complement coordinate and four of squared
magnitude 1/4. The needed twelve balanced subsets are derived, not assumed. -/
theorem weighted_frame_five_shape (X : Configuration 4 5)
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1)
    (a : Fin 5 → ℝ) (ha : ∀ i, 0 < a i)
    (hframe : ∀ p q, ∑ i, a i * X i p * X i q = if p = q then 1 else 0)
    (Y : Configuration 4 6) (hY : IsLinePacking Y)
    (hunbiased : ∀ i j, |inner ℝ (X i) (Y j)| = 1 / 2) :
    ∃ z : Space 5, ‖z‖ = 1 ∧ (∀ i, a i = 1 - (z i)^2) ∧
      (∀ i j, Real.sqrt (a i) * Real.sqrt (a j) * inner ℝ (X i) (X j) + z i * z j =
        if i = j then 1 else 0) ∧
      ∃ k, z k = 0 ∧ ∀ i, i ≠ k → (z i)^2 = 1 / 4 := by
  obtain ⟨z, hz, hdiag, hgram, hsupport⟩ :=
    weighted_frame_complement_support X hX hc a ha hframe
  let w : Fin 5 → ℝ := fun i => |z i * Real.sqrt (a i)|
  have hwzero (i : Fin 5) : w i = 0 ↔ z i = 0 := by
    simp only [w, abs_eq_zero, mul_eq_zero,
      ne_of_gt (Real.sqrt_pos.mpr (ha i)), or_false]
  have hwsupport : 3 ≤ Fintype.card {i // w i ≠ 0} := by
    simpa only [ne_eq, hwzero] using hsupport
  have hsize : 12 ≤ (balancedSubsets w).card :=
    balancedSubsets_card_frame_complement X a hframe z hz hgram Y hY (1 / 2)
      (by norm_num) hunbiased
  obtain ⟨k, hk, huni, heq⟩ := balancedSubsets_five_shape w (fun i => abs_nonneg _)
    (Fintype.card_fin 5) hwsupport hsize
  refine ⟨z, hz, hdiag, hgram, k, (hwzero k).mp hk, ?_⟩
  exact five_frame_squares z hz a ha hdiag k ((hwzero k).mp hk)
    (fun i hi => huni i ((hwzero i).mpr hi)) heq

end LinePackings
