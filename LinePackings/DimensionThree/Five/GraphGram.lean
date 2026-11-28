module

public import LinePackings.Geometry.Contact.SignedContacts
public import LinePackings.DimensionThree.Five.Gram
public import LinePackings.Census.FiveGraphWitnesses
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gram obstructions for the ordinary five-vertex graph census -/

@[expose] public section

namespace LinePackings

open Census

noncomputable section

def extraFiveMatrix (which : Fin 2) (c x y : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ![!![1,c,c,c,c; c,1,x,-c,-c; c,x,1,-c,-c; c,-c,-c,1,y; c,-c,-c,y,1],
    !![1,c,c,c,c; c,1,x,-c,c; c,x,1,c,-c; c,-c,c,1,y; c,c,-c,y,1]] which

theorem extraFiveMatrix_zero_minor (c x y : ℝ) :
    minor4 (extraFiveMatrix 0 c x y) 1 3 = c*(c+1)*(x-1)*(y-1) := by
  norm_num [extraFiveMatrix, minor4, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_unique, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem extraFiveMatrix_one_minor (c x y : ℝ) :
    minor4 (extraFiveMatrix 1 c x y) 3 3 = (c-1)*(c+1)*(4*c^2+x^2-1) := by
  norm_num [extraFiveMatrix, minor4, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_unique, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem gram_eq_extraFiveMatrix {X : Configuration 3 5} {c : ℝ} (which : Fin 2)
    (hunit : ∀ i, ‖X i‖ = 1) (hreal : RealizesSignedGraph X c (extraFivePattern which)) :
    gram X = extraFiveMatrix which c (gram X 1 2) (gram X 3 4) := by
  ext i j
  have h := realizesSignedGraph_entry hunit hreal i j
  fin_cases which <;> fin_cases i <;> fin_cases j <;>
    norm_num [extraFivePattern, extraFiveMatrix] at h ⊢ <;>
    first | exact h | exact real_inner_comm _ _

theorem extraFivePattern_impossible {X : Configuration 3 5} {c : ℝ} (which : Fin 2)
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < c) (hc1 : c < 1) (hc5 : 5*c^2 ≤ 1)
    (hreal : RealizesSignedGraph X c (extraFivePattern which)) : False := by
  have hG := gram_eq_extraFiveMatrix which hunit hreal
  have hm (i j : Fin 5) :
      minor4 (extraFiveMatrix which c (gram X 1 2) (gram X 3 4)) i j = 0 := by
    rw [← hG]
    exact gram_submatrix_det_eq_zero (by decide : 3 < 4) X i.succAbove j.succAbove
  have hx := hreal 1 2 (by decide)
  have hy := hreal 3 4 (by decide)
  fin_cases which
  · norm_num [extraFivePattern, SignedEntry] at hx hy
    change |gram X 1 2| < c at hx
    change |gram X 3 4| < c at hy
    have hzero := hm 1 3
    change minor4 (extraFiveMatrix 0 c (gram X 1 2) (gram X 3 4)) 1 3 = 0 at hzero
    rw [extraFiveMatrix_zero_minor c (gram X 1 2) (gram X 3 4)] at hzero
    have hx1 : gram X 1 2 < 1 := (le_abs_self _).trans_lt (hx.trans hc1)
    have hy1 : gram X 3 4 < 1 := (le_abs_self _).trans_lt (hy.trans hc1)
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt hc) (by linarith))
      (by linarith)) (by linarith)) hzero
  · norm_num [extraFivePattern, SignedEntry] at hx hy
    change |gram X 1 2| < c at hx
    change |gram X 3 4| < c at hy
    have hzero := hm 3 3
    change minor4 (extraFiveMatrix 1 c (gram X 1 2) (gram X 3 4)) 3 3 = 0 at hzero
    rw [extraFiveMatrix_one_minor c (gram X 1 2) (gram X 3 4)] at hzero
    have hsq := (mul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero (by linarith : c-1 ≠ 0) (by linarith : c+1 ≠ 0))
    have hxlo := (abs_lt.mp hx).1
    have hxhi := (abs_lt.mp hx).2
    nlinarith [mul_pos (sub_pos.mpr hxhi) (by linarith : 0 < c + gram X 1 2)]

theorem negative_tetrahedron_impossible {X : Configuration 3 5} {c : ℝ}
    (hpos : 0 < c) (hlower : 1/6 ≤ c^2) (e : Fin 4 → Fin 5)
    (hG : (gram X).submatrix e e = tetraMatrix c) : False := by
  have hzero := gram_submatrix_det_eq_zero (by decide : 3 < 4) X e e
  rw [hG, tetraMatrix_det] at hzero
  have hc := (mul_eq_zero.mp hzero).resolve_left
    (neg_ne_zero.mpr (pow_ne_zero _ (by linarith : c+1 ≠ 0)))
  nlinarith

theorem resolve_graphPattern {X : Configuration 3 5} {c : ℝ} (which : Fin 5)
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < c) (hc1 : c < 1)
    (hlower : 1/6 ≤ c^2) (hc5 : 5*c^2 ≤ 1)
    (hreal : RealizesSignedGraph X c (graphPattern which)) :
    c = 1 / Real.sqrt 5 ∧ Congruent X fiveLines := by
  fin_cases which
  · exact resolve_five_pattern 3 hunit hc hc1 hlower hreal
  · exact resolve_five_pattern 4 hunit hc hc1 hlower hreal
  · exact resolve_five_pattern 5 hunit hc hc1 hlower hreal
  · exact (extraFivePattern_impossible 0 hunit hc hc1 hc5 hreal).elim
  · exact (extraFivePattern_impossible 1 hunit hc hc1 hc5 hreal).elim

theorem resolve_graphWitness {X : Configuration 3 5} {c : ℝ}
    {S : Fin 5 → Fin 5 → Option Bool} (w : GraphWitness)
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < c) (hc1 : c < 1)
    (hlower : 1/6 ≤ c^2) (hc5 : 5*c^2 ≤ 1)
    (hreal : RealizesSignedGraph X c S) (hw : w.Matches S) :
    c = 1 / Real.sqrt 5 ∧ Congruent X fiveLines := by
  let Z : Configuration 3 5 := fun i => signValue (w.switches i) • X (w.permutation i)
  have hZ (i : Fin 5) : ‖Z i‖ = 1 := by
    rcases signValue_unit (w.switches i) with hi | hi <;> simp [Z, hi, hunit]
  have hXZ : Congruent X Z := (congruent_reindex X w.permutation).trans
    (congruent_signs (X ∘ w.permutation) (fun i => signValue (w.switches i))
      (fun i => signValue_unit (w.switches i)))
  cases hp : w.pattern with
  | none =>
    have hmatches : ∀ i j : Fin 4, i ≠ j →
        S (w.permutation i.castSucc) (w.permutation j.castSucc) =
          (fivePattern 0 i.castSucc j.castSucc).map
            (fun b => (b.xor (w.switches i.castSucc)).xor (w.switches j.castSucc)) := by
      simpa only [GraphWitness.Matches, hp] using hw
    have hentry (i j : Fin 4) (hij : i ≠ j) :
        SignedEntry (gram Z i.castSucc j.castSucc) c (fivePattern 0 i.castSucc j.castSucc) := by
      have hbase := hreal (w.permutation i.castSucc) (w.permutation j.castSucc)
        (w.permutation.injective.ne ((Fin.castSucc_injective 4).ne hij))
      have hmatch : S (w.permutation i.castSucc) (w.permutation j.castSucc) =
          (fivePattern 0 i.castSucc j.castSucc).map
            (fun b => (b.xor (w.switches i.castSucc)).xor (w.switches j.castSucc)) := by
        exact hmatches i j hij
      rw [hmatch] at hbase
      have hs := signedEntry_switch (fivePattern 0 i.castSucc j.castSucc)
        (w.switches i.castSucc) (w.switches j.castSucc) hbase
      simpa only [Z, gram, Matrix.gram_apply, real_inner_smul_left, real_inner_smul_right,
        mul_assoc, mul_left_comm] using hs
    have hG : (gram Z).submatrix Fin.castSucc Fin.castSucc = tetraMatrix c := by
      ext i j
      by_cases hij : i = j
      · subst j
        fin_cases i <;>
          simp [Matrix.submatrix_apply, gram, Matrix.gram_apply, hZ, tetraMatrix]
      · have hs := hentry i j hij
        fin_cases i <;> fin_cases j <;>
          norm_num [fivePattern, SignedEntry, tetraMatrix, Matrix.submatrix_apply] at hs ⊢ <;>
          first | exact hs | contradiction
    exact (negative_tetrahedron_impossible hc hlower Fin.castSucc hG).elim
  | some which =>
    have hmatch : ∀ i j, S (w.permutation i) (w.permutation j) =
        (graphPattern which i j).map (fun b => (b.xor (w.switches i)).xor (w.switches j)) := by
      simpa only [GraphWitness.Matches, hp] using hw
    have hZreal := realizesSignedGraph_signs_reindex hreal w.permutation w.switches hmatch
    obtain ⟨hvalue, hclass⟩ := resolve_graphPattern which hZ hc hc1 hlower hc5 hZreal
    exact ⟨hvalue, hXZ.trans hclass⟩

end
end LinePackings
