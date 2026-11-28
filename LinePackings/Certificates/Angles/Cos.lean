module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Enclosures of the cosine by partial sums of its series

For `x² ≤ 12` the terms `x^(2i+2) / (2i+2)!` of the series of `1 - cos x` decrease, and the series alternates.
Its partial sums therefore enclose `1 - cos x` (`cos_bracket`): an even number of terms gives an upper bound of
`cos x` and an odd number a lower bound. The range `x² ≤ 12` contains
`[-π, π]`. The angle certificates combine this enclosure with monotonicity
on `[0, π]` and Mathlib's bounds on `π` to compare cosines at rational
multiples of `π`.

-/

public section

namespace LinePackings.Certificates.Angles

open Finset Filter Topology

/-- The term `x^(2i+2) / (2i+2)!` of the series of `1 - cos x`. -/
@[expose] noncomputable def cosTerm (x : ℝ) (i : ℕ) : ℝ := x ^ (2 * i + 2) / ((2 * i + 2).factorial : ℝ)

theorem cosTerm_antitone {x : ℝ} (hx : x ^ 2 ≤ 12) : Antitone (cosTerm x) := by
  refine antitone_nat_of_succ_le fun i => ?_
  unfold cosTerm
  have hfac : (((2 * (i + 1) + 2).factorial : ℕ) : ℝ)
      = ((2 * i + 4 : ℕ) : ℝ) * ((2 * i + 3 : ℕ) : ℝ) * ((2 * i + 2).factorial : ℝ) := by
    have e : 2 * (i + 1) + 2 = (2 * i + 3) + 1 := by ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hpow : x ^ (2 * (i + 1) + 2) = x ^ 2 * x ^ (2 * i + 2) := by
    rw [← pow_add]; congr 1; ring
  have hpos : (0 : ℝ) < ((2 * i + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hx0 : (0 : ℝ) ≤ x ^ (2 * i + 2) := by
    have e : 2 * i + 2 = 2 * (i + 1) := by ring
    rw [e, pow_mul]; positivity
  have h43 : (12 : ℝ) ≤ ((2 * i + 4 : ℕ) : ℝ) * ((2 * i + 3 : ℕ) : ℝ) := by
    push_cast
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    nlinarith
  rw [hfac, hpow, div_le_div_iff₀ (by positivity) hpos]
  have key : x ^ 2 * x ^ (2 * i + 2) ≤ ((2 * i + 4 : ℕ) : ℝ) * ((2 * i + 3 : ℕ) : ℝ) * x ^ (2 * i + 2) :=
    mul_le_mul_of_nonneg_right (le_trans hx h43) hx0
  calc x ^ 2 * x ^ (2 * i + 2) * ((2 * i + 2).factorial : ℝ)
      ≤ ((2 * i + 4 : ℕ) : ℝ) * ((2 * i + 3 : ℕ) : ℝ) * x ^ (2 * i + 2) * ((2 * i + 2).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right key hpos.le
    _ = x ^ (2 * i + 2) * (((2 * i + 4 : ℕ) : ℝ) * ((2 * i + 3 : ℕ) : ℝ) * ((2 * i + 2).factorial : ℝ)) := by ring

/-- The partial sums of the alternating series tend to `1 - cos x`. -/
theorem cosTerm_tendsto (x : ℝ) :
    Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * cosTerm x i) atTop (𝓝 (1 - Real.cos x)) := by
  have h := Real.hasSum_cos x
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  have e : (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ))
      = fun n => -((-1 : ℝ) ^ n * cosTerm x n) := by
    funext n
    unfold cosTerm
    have e2 : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [e2, pow_succ]
    ring
  rw [e] at h1
  have h2 := h1.neg
  simp only [neg_neg] at h2
  have e3 : -(Real.cos x - ∑ i ∈ range 1, (-1 : ℝ) ^ i * x ^ (2 * i) / ((2 * i).factorial : ℝ)) = 1 - Real.cos x := by
    simp
  rw [e3] at h2
  exact h2.tendsto_sum_nat

/-- **The enclosure of the cosine.** For `x² ≤ 12`, an odd number of terms of the series of `1 - cos x` gives a
lower bound of `cos x`, and an even number an upper bound. -/
theorem cos_bracket {x : ℝ} (hx : x ^ 2 ≤ 12) (k : ℕ) :
    1 - ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * cosTerm x i ≤ Real.cos x ∧
      Real.cos x ≤ 1 - ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * cosTerm x i := by
  have ha := cosTerm_antitone hx
  have ht := cosTerm_tendsto x
  have up := ha.tendsto_le_alternating_series ht k
  have lo := ha.alternating_series_le_tendsto ht k
  constructor <;> linarith

end LinePackings.Certificates.Angles
