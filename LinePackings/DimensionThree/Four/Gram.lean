module

public import LinePackings.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Integral Gram numerators for the three four-dimensional constructions

All scalar products have denominator twelve. For the Cohn–Woo code the
first three coordinates are integer multiples of √3/6 and the last is a
multiple of 1/2. For the 24-cell all four coordinates are multiples of 1/2.
-/

@[expose] public section
namespace LinePackings.FourGram

def cellCoords : Fin 12 → Fin 4 → ℤ :=
  ![![2,0,0,0], ![0,2,0,0], ![0,0,2,0], ![0,0,0,2],
    ![1,1,1,1], ![1,1,1,-1], ![1,1,-1,1], ![1,1,-1,-1],
    ![1,-1,1,1], ![1,-1,1,-1], ![1,-1,-1,1], ![1,-1,-1,-1]]

def cohnWooCoords : Fin 11 → Fin 4 → ℤ :=
  ![![2,2,2,0], ![2,2,-2,0], ![2,-2,2,0], ![2,-2,-2,0], ![0,0,0,2],
    ![3,0,0,1], ![-3,0,0,1], ![0,3,0,1], ![0,-3,0,1], ![0,0,3,1], ![0,0,-3,1]]

def numerator {N : ℕ} (w : Fin 4 → ℤ) (a : Fin N → Fin 4 → ℤ) (i j : Fin N) : ℤ :=
  ∑ k, w k * a i k * a j k

def cellEntry := numerator (fun _ => 3) cellCoords
def deletionEntry (i j : Fin 11) : ℤ := cellEntry i.castSucc j.castSucc
def cohnWooEntry := numerator ![1,1,1,3] cohnWooCoords

private theorem inner_eq_numerator {N : ℕ} (X : Configuration 4 N) (s : Fin 4 → ℝ)
    (w : Fin 4 → ℤ) (a : Fin N → Fin 4 → ℤ)
    (hs : ∀ k, 12 * s k ^ 2 = (w k : ℝ))
    (hx : ∀ i k, X i k = s k * a i k) (i j) :
    inner ℝ (X i) (X j) = (numerator w a i j : ℝ) / 12 := by
  apply (eq_div_iff (by norm_num : (12 : ℝ) ≠ 0)).mpr
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul, hx,
    numerator, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← hs k]
  ring

theorem inner_cell24 (i j) : inner ℝ (cell24 i) (cell24 j) = (cellEntry i j : ℝ) / 12 := by
  apply inner_eq_numerator cell24 (fun _ => 1/2)
  · intro k
    norm_num
  · intro i k
    fin_cases i <;> fin_cases k <;>
      norm_num [cell24, Fin.append, Fin.addCases, coordinateAxes, flatLines4, vector4, cellCoords]

theorem inner_cell24Deletion (i j) :
    inner ℝ (cell24Deletion i) (cell24Deletion j) = (deletionEntry i j : ℝ) / 12 := by
  have same (a : Fin 11) : cell24Deletion a = cell24 a.castSucc := by fin_cases a <;> rfl
  rw [same, same, inner_cell24]
  rfl

theorem inner_cohnWoo (i j) :
    inner ℝ (cohnWoo i) (cohnWoo j) = (cohnWooEntry i j : ℝ) / 12 := by
  let s : Fin 4 → ℝ := ![Real.sqrt 3 / 6, Real.sqrt 3 / 6, Real.sqrt 3 / 6, 1/2]
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hq : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
    rw [inv_eq_one_div]
    apply (div_eq_div_iff (by positivity : Real.sqrt 3 ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)).mpr
    simpa only [one_mul] using hs.symm
  apply inner_eq_numerator cohnWoo s ![1,1,1,3] cohnWooCoords
  · intro k
    fin_cases k <;> norm_num [s, div_pow, Real.sq_sqrt]
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [s, cohnWoo, vector4, cohnWooCoords, hq] <;> ring

end LinePackings.FourGram
