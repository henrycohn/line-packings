module

public import LinePackings.Geometry.Contact.LiftedContacts
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The determinant of three neighbors on the same contact circle -/

public section

namespace LinePackings

open scoped Matrix

private theorem gram_det_four_eq_zero (X : Configuration 3 4) : (gram X).det = 0 := by
  by_contra hne
  have h := (Matrix.linearIndependent_of_det_gram_ne_zero hne).fintype_card_le_finrank
  simp [Space] at h

/-- The three equal center products give a polynomial equation for the
three neighbor products. It also holds when the neighbors are dependent. -/
theorem contact_neighbor_gram_det_mul {p : Space 3} (Y : Configuration 3 3) {c : ℝ}
    (hp : ‖p‖ = 1) (hY : ∀ i, ‖Y i‖ = 1) (hcontact : ∀ i, inner ℝ p (Y i) = c) :
    (1-c^2)*(gram Y).det = 2*c^2*(1-gram Y 0 1)*(1-gram Y 0 2)*(1-gram Y 1 2) := by
  let x := gram Y 0 1
  let y := gram Y 0 2
  let z := gram Y 1 2
  let X : Configuration 3 4 := ![p,Y 0,Y 1,Y 2]
  have hpc (i : Fin 3) : inner ℝ (Y i) p = c := (real_inner_comm _ _).trans (hcontact i)
  have h₁₀ : inner ℝ (Y 1) (Y 0) = x := real_inner_comm _ _
  have h₂₀ : inner ℝ (Y 2) (Y 0) = y := real_inner_comm _ _
  have h₂₁ : inner ℝ (Y 2) (Y 1) = z := real_inner_comm _ _
  have hX : gram X = (!![1,c,c,c; c,1,x,y; c,x,1,z; c,y,z,1] : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gram,Matrix.gram_apply,X,hp,hY,hpc,hcontact,h₁₀,h₂₀,h₂₁,x,y,z]
  have hy : gram Y = (!![1,x,y; x,1,z; y,z,1] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gram,Matrix.gram_apply,hY,h₁₀,h₂₀,h₂₁,x,y,z]
  have hzero := gram_det_four_eq_zero X
  rw [hX,Matrix.det_succ_row_zero] at hzero
  norm_num [Matrix.det_fin_three,Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove] at hzero
  change (1-c^2)*(gram Y).det = 2*c^2*(1-x)*(1-y)*(1-z)
  rw [hy]
  norm_num [Matrix.det_fin_three]
  linear_combination hzero

/-- Distinct unit contact neighbors have a uniformly nondegenerate Gram
matrix throughout the competitive coherence range for eight lines. -/
theorem nine_div_224_le_contact_neighbor_gram_det {p : Space 3} (Y : Configuration 3 3)
    {c : ℝ} (hlo : 1/2 ≤ c) (hhi : c ≤ 3/4)
    (hp : ‖p‖ = 1) (hY : ∀ i, ‖Y i‖ = 1) (hcontact : ∀ i, inner ℝ p (Y i) = c)
    (hpack : ∀ i j, i ≠ j → gram Y i j ≤ c) :
    (9/224 : ℝ) ≤ (gram Y).det := by
  let x := gram Y 0 1
  let y := gram Y 0 2
  let z := gram Y 1 2
  let d := (gram Y).det
  have hc : 0 < 1-c := by linarith only [hhi]
  have hx : 1-c ≤ 1-x := sub_le_sub_left (hpack 0 1 (by decide)) _
  have hy : 1-c ≤ 1-y := sub_le_sub_left (hpack 0 2 (by decide)) _
  have hz : 1-c ≤ 1-z := sub_le_sub_left (hpack 1 2 (by decide)) _
  have hmul := mul_le_mul (mul_le_mul hx hy hc.le (hc.le.trans hx)) hz hc.le
    (mul_nonneg (hc.le.trans hx) (hc.le.trans hy))
  have hscale := mul_le_mul_of_nonneg_left hmul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg c))
  have hdet : (1-c^2)*d = 2*c^2*(1-x)*(1-y)*(1-z) := contact_neighbor_gram_det_mul Y hp hY hcontact
  have hratio : 2*(c*(1-c))^2 ≤ (1+c)*d := by
    apply (mul_le_mul_iff_of_pos_left hc).mp
    calc
      _ = 2*c^2*((1-c)*(1-c)*(1-c)) := by ring
      _ ≤ 2*c^2*((1-x)*(1-y)*(1-z)) := hscale
      _ = 2*c^2*(1-x)*(1-y)*(1-z) := by ring
      _ = (1-c^2)*d := hdet.symm
      _ = _ := by ring
  have hbase : 3/16 ≤ c*(1-c) := by
    have hq := mul_nonneg (show 0 ≤ c-1/4 by linarith only [hlo]) (sub_nonneg.mpr hhi)
    linarith only [hq]
  have hs := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3/16) ((by norm_num : (0 : ℝ) ≤ 3/16).trans hbase)).mpr hbase
  have hd : 0 ≤ d := by
    by_contra! hd
    have h := mul_neg_of_pos_of_neg (show 0 < 1+c by linarith only [hlo]) hd
    linarith only [hratio,h,sq_nonneg (c*(1-c))]
  have hd' := mul_le_mul_of_nonneg_right (show 1+c ≤ 7/4 by linarith only [hhi]) hd
  linarith only [hd',hratio,hs]

end LinePackings
