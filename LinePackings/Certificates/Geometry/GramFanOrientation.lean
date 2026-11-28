module

public import LinePackings.Certificates.Geometry.GramFanRule
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Determinant signs across a fan of contact triangles

Writing `k = 2c/(1+c)`, the determinants with the first spoke are the
first turn determinant times `0, 1, k, k²−1, k(k²−2)`. This is the same
reflection recurrence as for the endpoint inner products.
-/

public section
namespace LinePackings

private noncomputable def fanFactor (k : ℝ) (i : Fin 5) : ℝ := ![0,1,k,k^2-1,k*(k^2-2)] i

private theorem factor_step (k : ℝ) (i : Fin 3) :
    fanFactor k ⟨i.val+2, by omega⟩ = k*fanFactor k ⟨i.val+1, by omega⟩ -
      fanFactor k ⟨i.val, by omega⟩ := by
  fin_cases i <;> norm_num [fanFactor] <;> ring

theorem TriangleFanGeometry.determinant_sign {c : ℝ} {p : Space 3} {u : ℕ → Space 3} {j : Fin 5}
    (G : TriangleFanGeometry c p u j.val) (hc : 0 < c) (hc₁ : c < 1) (hj : 0 < j.val)
    {orientation : ℝ} (first : 0 < orientation * tripleDet p (u 0) (u 1)) :
    if j.val ≤ 2 then 0 < orientation * tripleDet p (u 0) (u j.val)
      else orientation * tripleDet p (u 0) (u j.val) < 0 := by
  let k := 2*c/(1+c)
  let D (i : ℕ) := tripleDet p (u 0) (u i)
  have hd : 0 < 1+c := by linarith only [hc]
  have hk : 0 < k := div_pos (by linarith only [hc]) hd
  have hk₁ : k < 1 := (div_lt_one hd).mpr (by linarith only [hc₁])
  have hmul : k*(1+c) = 2*c := div_mul_cancel₀ _ hd.ne'
  have step (i : ℕ) (hi : i+2 ≤ j.val) : D (i+2) = k*D (i+1) - D i := by
    have h := congrArg (tripleDetForm p (u 0)) (G.reflection hc₁ hi)
    simp only [map_smul, map_add, tripleDetForm_apply, smul_eq_mul, tripleDet_self_left,
      zero_add] at h
    change (1+c)*(D i+D (i+2)) = (2*c)*D (i+1) at h
    apply mul_left_cancel₀ hd.ne' (a := 1+c)
    rw [← hmul] at h
    linear_combination h
  have value (i : ℕ) : ∀ hi : i ≤ j.val, D i = fanFactor k ⟨i, by omega⟩ * D 1 := by
    induction i using Nat.twoStepInduction with
    | zero =>
      intro _
      change tripleDet p (u 0) (u 0) = 0 * _
      rw [tripleDet_self_right, zero_mul]
    | one => intro _; exact (one_mul _).symm
    | more i h₀ h₁ =>
      intro hi
      rw [step i hi, h₀ (by omega), h₁ (by omega), factor_step k ⟨i, by omega⟩]
      ring
  change (if j.val ≤ 2 then 0 < orientation * D j.val else orientation * D j.val < 0)
  rw [value j.val le_rfl, mul_left_comm]
  have hk₂ := (sq_lt_one_iff₀ hk.le).mpr hk₁
  have hn : 0 < orientation * D 1 := first
  fin_cases j
  · exact (Nat.not_lt_zero _ hj).elim
  · exact (one_mul (orientation * D 1)).symm ▸ hn
  · exact mul_pos hk hn
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr hk₂) hn
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk (by linarith only [hk₂])) hn

end LinePackings
