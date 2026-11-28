module

public import LinePackings.Arithmetic.AlgebraicParameters
public import LinePackings.Geometry.Gram.GramRealization
public import LinePackings.Geometry.Gram.GramStatistics
public import LinePackings.Geometry.Gram.GramThree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact realization and separation of the two nine-line constructions -/

public section

namespace LinePackings

open Matrix

theorem root9_bounds {c : ℝ} (hc : IsRoot9 c) : (2/3 : ℝ) < c ∧ c < 67/100 := by
  constructor <;> linarith only [hc.1, hc.2.1]

theorem nine_parameter_bounds {c : ℝ} (hc : IsRoot9 c) :
    let a := (13*c^2-4*c-3)/2
    let b := (13*c^2-6*c-1)/2
    0 < a ∧ a < b ∧ b < 21/50 ∧ 0 < 1+a-2*c^2 := by
  obtain ⟨hlo, hhi⟩ := root9_bounds hc
  have hlo2 : (4/9 : ℝ) < c^2 := by nlinarith only [hlo, sq_nonneg (c-2/3)]
  have hhi2 : c^2 < (4489/10000 : ℝ) := by
    nlinarith only [hlo, hhi, mul_pos (by linarith : 0 < c + 67/100) (sub_pos.mpr hhi)]
  dsimp only
  constructor
  · nlinarith only [hlo2, hhi]
  constructor
  · linarith only [hhi]
  constructor
  · nlinarith only [hhi2, hlo]
  · nlinarith only [hlo2, hhi]

private noncomputable def nineBlockA (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := (13*c^2-4*c-3)/2
  !![1,-c,-a; -c,1,c; -a,c,1]

private noncomputable def nineBlockB (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := (13*c^2-4*c-3)/2
  !![1,c,c; c,1,a; c,a,1]

private def nineRows (G : Matrix (Fin 9) (Fin 9) ℝ) : Matrix (Fin 3) (Fin 9) ℝ :=
  G.submatrix (Fin.castLE (by decide : 3 ≤ 9)) id

private theorem nine_blocks_posDef {c : ℝ} (hc : IsRoot9 c) :
    (nineBlockA c).PosDef ∧ (nineBlockB c).PosDef := by
  obtain ⟨hlo, hhi⟩ := root9_bounds hc
  obtain ⟨ha, hab, hb, hD⟩ := nine_parameter_bounds hc
  have hprod1 : 0 < (1+c)*(1-c) :=
    mul_pos (by linarith only [hlo]) (by linarith only [hhi])
  have hc2 : 0 < 1-c^2 := by nlinarith only [hprod1]
  have hprod : 0 < (1-(13*c^2-4*c-3)/2) * (1+(13*c^2-4*c-3)/2-2*c^2) :=
    mul_pos (by linarith only [hab, hb]) hD
  constructor
  · apply posDef_three_unit_diagonal
    · simpa only [neg_sq] using hc2
    · nlinarith only [hprod]
  · apply posDef_three_unit_diagonal
    · exact hc2
    · nlinarith only [hprod]

private theorem nine_factorA_row0 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockA c).det • gram9a c) 0 j =
      ((nineRows (gram9a c))ᵀ * (nineBlockA c).adjugate * nineRows (gram9a c)) 0 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockA, nineRows, gram9a, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorA_row1 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockA c).det • gram9a c) 1 j =
      ((nineRows (gram9a c))ᵀ * (nineBlockA c).adjugate * nineRows (gram9a c)) 1 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockA, nineRows, gram9a, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorA_row2 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockA c).det • gram9a c) 2 j =
      ((nineRows (gram9a c))ᵀ * (nineBlockA c).adjugate * nineRows (gram9a c)) 2 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockA, nineRows, gram9a, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorA_row3 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockA c).det • gram9a c) 3 j =
      ((nineRows (gram9a c))ᵀ * (nineBlockA c).adjugate * nineRows (gram9a c)) 3 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockA, nineRows, gram9a, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorA_row4 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockA c).det • gram9a c) 4 j =
      ((nineRows (gram9a c))ᵀ * (nineBlockA c).adjugate * nineRows (gram9a c)) 4 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockA, nineRows, gram9a, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorA_row5 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockA c).det • gram9a c) 5 j =
      ((nineRows (gram9a c))ᵀ * (nineBlockA c).adjugate * nineRows (gram9a c)) 5 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockA, nineRows, gram9a, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorA_row6 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockA c).det • gram9a c) 6 j =
      ((nineRows (gram9a c))ᵀ * (nineBlockA c).adjugate * nineRows (gram9a c)) 6 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockA, nineRows, gram9a, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorA_row7 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockA c).det • gram9a c) 7 j =
      ((nineRows (gram9a c))ᵀ * (nineBlockA c).adjugate * nineRows (gram9a c)) 7 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockA, nineRows, gram9a, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorA_row8 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockA c).det • gram9a c) 8 j =
      ((nineRows (gram9a c))ᵀ * (nineBlockA c).adjugate * nineRows (gram9a c)) 8 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockA, nineRows, gram9a, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorA {c : ℝ} (hc : IsRoot9 c) :
    (nineBlockA c).det • gram9a c =
      (nineRows (gram9a c))ᵀ * (nineBlockA c).adjugate * nineRows (gram9a c) := by
  ext i j
  fin_cases i
  · exact nine_factorA_row0 hc j
  · exact nine_factorA_row1 hc j
  · exact nine_factorA_row2 hc j
  · exact nine_factorA_row3 hc j
  · exact nine_factorA_row4 hc j
  · exact nine_factorA_row5 hc j
  · exact nine_factorA_row6 hc j
  · exact nine_factorA_row7 hc j
  · exact nine_factorA_row8 hc j

private theorem nine_factorB_row0 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockB c).det • gram9b c) 0 j =
      ((nineRows (gram9b c))ᵀ * (nineBlockB c).adjugate * nineRows (gram9b c)) 0 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockB, nineRows, gram9b, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorB_row1 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockB c).det • gram9b c) 1 j =
      ((nineRows (gram9b c))ᵀ * (nineBlockB c).adjugate * nineRows (gram9b c)) 1 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockB, nineRows, gram9b, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorB_row2 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockB c).det • gram9b c) 2 j =
      ((nineRows (gram9b c))ᵀ * (nineBlockB c).adjugate * nineRows (gram9b c)) 2 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockB, nineRows, gram9b, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorB_row3 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockB c).det • gram9b c) 3 j =
      ((nineRows (gram9b c))ᵀ * (nineBlockB c).adjugate * nineRows (gram9b c)) 3 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockB, nineRows, gram9b, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorB_row4 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockB c).det • gram9b c) 4 j =
      ((nineRows (gram9b c))ᵀ * (nineBlockB c).adjugate * nineRows (gram9b c)) 4 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockB, nineRows, gram9b, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorB_row5 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockB c).det • gram9b c) 5 j =
      ((nineRows (gram9b c))ᵀ * (nineBlockB c).adjugate * nineRows (gram9b c)) 5 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockB, nineRows, gram9b, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorB_row6 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockB c).det • gram9b c) 6 j =
      ((nineRows (gram9b c))ᵀ * (nineBlockB c).adjugate * nineRows (gram9b c)) 6 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockB, nineRows, gram9b, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorB_row7 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockB c).det • gram9b c) 7 j =
      ((nineRows (gram9b c))ᵀ * (nineBlockB c).adjugate * nineRows (gram9b c)) 7 j := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;>
    norm_num [nineBlockB, nineRows, gram9b, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap] <;>
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorB_entry88 {c : ℝ} (hc : IsRoot9 c) :
    ((nineBlockB c).det • gram9b c) 8 8 =
      ((nineRows (gram9b c))ᵀ * (nineBlockB c).adjugate * nineRows (gram9b c)) 8 8 := by
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  norm_num [nineBlockB, nineRows, gram9b, det_fin_three, adjugate_fin_three,
    Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap]
  nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorB_row8 {c : ℝ} (hc : IsRoot9 c) (j : Fin 9) :
    ((nineBlockB c).det • gram9b c) 8 j =
      ((nineRows (gram9b c))ᵀ * (nineBlockB c).adjugate * nineRows (gram9b c)) 8 j := by
  by_cases hj : j = 8
  · subst j
    exact nine_factorB_entry88 hc
  have h0 : 13*c^3+c^2-5*c-1 = 0 := hc.2.2
  have hk (k : ℕ) : (13*c^3+c^2-5*c-1)*c^k = 0 := by rw [h0]; ring
  fin_cases j <;> try exact (hj rfl).elim
  all_goals
    norm_num [nineBlockB, nineRows, gram9b, det_fin_three, adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.transpose_apply, Function.swap]
    nlinarith only [h0, hk 1, hk 2, hk 3, hk 4, hk 5]

private theorem nine_factorB {c : ℝ} (hc : IsRoot9 c) :
    (nineBlockB c).det • gram9b c =
      (nineRows (gram9b c))ᵀ * (nineBlockB c).adjugate * nineRows (gram9b c) := by
  ext i j
  fin_cases i
  · exact nine_factorB_row0 hc j
  · exact nine_factorB_row1 hc j
  · exact nine_factorB_row2 hc j
  · exact nine_factorB_row3 hc j
  · exact nine_factorB_row4 hc j
  · exact nine_factorB_row5 hc j
  · exact nine_factorB_row6 hc j
  · exact nine_factorB_row7 hc j
  · exact nine_factorB_row8 hc j

private theorem nine_entriesA {c : ℝ} (hc : IsRoot9 c) :
    (∀ i, gram9a c i i = 1) ∧
    (∀ i j, i ≠ j → |gram9a c i j| ≤ c) ∧
    (∃ i j, i ≠ j ∧ |gram9a c i j| = c) := by
  obtain ⟨hlo, hhi⟩ := root9_bounds hc
  obtain ⟨ha, hab, hb, _⟩ := nine_parameter_bounds hc
  refine ⟨?_, ?_, 0, 1, by decide, ?_⟩
  · intro i
    fin_cases i <;> norm_num [gram9a]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      rw [abs_le]
      constructor <;> norm_num [gram9a] <;> linarith only [hlo, hhi, ha, hab, hb]
  · norm_num [gram9a, abs_of_pos (by linarith : 0 < c)]

private theorem nine_entriesB {c : ℝ} (hc : IsRoot9 c) :
    (∀ i, gram9b c i i = 1) ∧
    (∀ i j, i ≠ j → |gram9b c i j| ≤ c) ∧
    (∃ i j, i ≠ j ∧ |gram9b c i j| = c) := by
  obtain ⟨hlo, hhi⟩ := root9_bounds hc
  obtain ⟨ha, hab, hb, _⟩ := nine_parameter_bounds hc
  refine ⟨?_, ?_, 0, 1, by decide, ?_⟩
  · intro i
    fin_cases i <;> norm_num [gram9b]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      rw [abs_le]
      constructor <;> norm_num [gram9b] <;> linarith only [hlo, hhi, ha, hab, hb]
  · norm_num [gram9b, abs_of_pos (by linarith : 0 < c)]

theorem exists_nineLinesA {c : ℝ} (hc : IsRoot9 c) :
    ∃ A : Configuration 3 9, IsLinePacking A ∧ gram A = gram9a c ∧ coherence A = c := by
  obtain ⟨A, hA⟩ := exists_configuration_gram_of_adjugate_block _
    (nine_blocks_posDef hc).1 _ _ (nine_factorA hc)
  obtain ⟨hdiag, hbound, hattain⟩ := nine_entriesA hc
  have hr := root9_bounds hc
  obtain ⟨hpacking, hcoh⟩ := packing_and_coherence_of_gram A hA
    (by linarith only [hr.1]) (by linarith only [hr.2]) hdiag hbound hattain
  exact ⟨A, hpacking, hA, hcoh⟩

theorem exists_nineLinesB {c : ℝ} (hc : IsRoot9 c) :
    ∃ B : Configuration 3 9, IsLinePacking B ∧ gram B = gram9b c ∧ coherence B = c := by
  obtain ⟨B, hB⟩ := exists_configuration_gram_of_adjugate_block _
    (nine_blocks_posDef hc).2 _ _ (nine_factorB hc)
  obtain ⟨hdiag, hbound, hattain⟩ := nine_entriesB hc
  have hr := root9_bounds hc
  obtain ⟨hpacking, hcoh⟩ := packing_and_coherence_of_gram B hB
    (by linarith only [hr.1]) (by linarith only [hr.2]) hdiag hbound hattain
  exact ⟨B, hpacking, hB, hcoh⟩

private theorem nine_gram_sumA (c : ℝ) :
    (∑ i, ∑ j, (gram9a c i j)^2) =
      9 + 38*c^2 + 26*((13*c^2-4*c-3)/2)^2 + 8*((13*c^2-6*c-1)/2)^2 := by
  norm_num [gram9a, Fin.sum_univ_succ]
  ring

private theorem nine_gram_sumB (c : ℝ) :
    (∑ i, ∑ j, (gram9b c i j)^2) =
      9 + 36*c^2 + 24*((13*c^2-4*c-3)/2)^2 + 12*((13*c^2-6*c-1)/2)^2 := by
  norm_num [gram9b, Fin.sum_univ_succ]
  ring

theorem not_congruent_nine_grams {c : ℝ} (hc : IsRoot9 c)
    {A B : Configuration 3 9} (hA : gram A = gram9a c) (hB : gram B = gram9b c) :
    ¬Congruent A B := by
  intro h
  have hs := h.sum_sq_gram
  rw [hA, hB, nine_gram_sumA, nine_gram_sumB] at hs
  obtain ⟨hlo, _⟩ := root9_bounds hc
  obtain ⟨ha, hab, hb, _⟩ := nine_parameter_bounds hc
  have hc2 : (4/9 : ℝ) < c^2 := by nlinarith only [hlo, sq_nonneg (c-2/3)]
  have hb2 : ((13*c^2-6*c-1)/2)^2 < (441/2500 : ℝ) := by
    nlinarith only [ha, hab, hb,
      mul_pos (by linarith : 0 < 21/50+(13*c^2-6*c-1)/2) (sub_pos.mpr hb)]
  nlinarith only [hs, hc2, hb2, sq_nonneg ((13*c^2-4*c-3)/2)]

end LinePackings
