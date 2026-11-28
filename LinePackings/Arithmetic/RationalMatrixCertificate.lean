module

public import LinePackings.Geometry.MatrixResidualBounds
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integer certificates for an affine real matrix

The data comprise integer matrices `A₀,A₁,B`. The real matrix is
`A₀+x A₁` and its approximate left inverse is `B/D`. Two endpoint
evaluations bound every residual entry throughout an interval for `x`.
-/

@[expose] public section

namespace LinePackings
namespace RationalMatrixCertificate

open Matrix

def residual0 {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (D : ℤ) (A₀ : Matrix κ ι ℤ) (B : Matrix ι κ ℤ) : Matrix ι ι ℤ :=
  fun i j => (if i = j then D else 0) - ∑ k, B i k*A₀ k j

def residual1 {ι κ : Type*} [Fintype κ] (A₁ : Matrix κ ι ℤ)
    (B : Matrix ι κ ℤ) : Matrix ι ι ℤ :=
  fun i j => -∑ k, B i k*A₁ k j

def endpointBound (r s : ℤ) : ℤ := max |60*r+84*s| |60*r+85*s|

theorem abs_affine_le_endpoints {x : ℝ} (hx0 : 84 ≤ x) (hx1 : x ≤ 85)
    (a b : ℝ) : |a+b*x| ≤ max |a+b*84| |a+b*85| := by
  rw [abs_le]
  have h0 := abs_le.mp (le_max_left |a+b*84| |a+b*85|)
  have h1 := abs_le.mp (le_max_right |a+b*84| |a+b*85|)
  by_cases hb : 0 ≤ b
  · have hlow := mul_le_mul_of_nonneg_left hx0 hb
    have hhigh := mul_le_mul_of_nonneg_left hx1 hb
    constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2, hlow, hhigh]
  · have hlow := mul_le_mul_of_nonpos_left hx0 (le_of_not_ge hb)
    have hhigh := mul_le_mul_of_nonpos_left hx1 (le_of_not_ge hb)
    constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2, hlow, hhigh]

theorem scaled_abs_le_endpointBound {x : ℝ} (hx0 : (7/5 : ℝ) ≤ x)
    (hx1 : x ≤ (17/12 : ℝ)) (r s : ℤ) :
    60*|(r : ℝ)+(s : ℝ)*x| ≤ (endpointBound r s : ℝ) := by
  have h := abs_affine_le_endpoints (x := 60*x) (by linarith) (by linarith)
    (60*(r : ℝ)) (s : ℝ)
  have heq : 60*(r : ℝ)+(s : ℝ)*(60*x) = 60*((r : ℝ)+(s : ℝ)*x) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60)] at h
  simpa only [endpointBound, Int.cast_max, Int.cast_abs, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat, mul_comm (s : ℝ)] using h

theorem inverse_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A₀ A₁ : Matrix κ ι ℤ) (B : Matrix ι κ ℤ) {D : ℤ} (hD : 0 < D)
    (hB : ∀ i, ∑ k, |B i k| ≤ 3*D)
    (hR : ∀ i, 4*(∑ j, endpointBound (residual0 D A₀ B i j)
      (residual1 A₁ B i j)) ≤ 60*D)
    {x : ℝ} (hx0 : (7/5 : ℝ) ≤ x) (hx1 : x ≤ (17/12 : ℝ))
    (v : ι → ℝ) :
    ‖v‖ ≤ 4*‖(fun i j => (A₀ i j : ℝ)+(A₁ i j : ℝ)*x) *ᵥ v‖ := by
  let A : Matrix κ ι ℝ := fun i j => (A₀ i j : ℝ)+(A₁ i j : ℝ)*x
  let C : Matrix ι κ ℝ := fun i k => (B i k : ℝ)/(D : ℝ)
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  apply norm_le_of_inverse_residual A C (β := 3) (ε := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro i
    have hb : (∑ k, |(B i k : ℝ)|) ≤ 3*(D : ℝ) := by exact_mod_cast hB i
    simp only [C, abs_div, abs_of_pos hd, ← Finset.sum_div]
    exact (div_le_iff₀ hd).mpr hb
  · intro i
    have hentry (j : ι) : ((1 : Matrix ι ι ℝ)-C*A) i j =
        ((residual0 D A₀ B i j : ℝ)+(residual1 A₁ B i j : ℝ)*x)/(D : ℝ) := by
      change (if i = j then 1 else 0) -
        (∑ k, (B i k : ℝ)/(D : ℝ)*((A₀ k j : ℝ)+(A₁ k j : ℝ)*x)) = _
      simp only [
        residual0, residual1, Int.cast_sub, Int.cast_ite, Int.cast_zero,
        Int.cast_sum, Int.cast_mul, Int.cast_neg, Finset.sum_add_distrib,
        div_mul_eq_mul_div, mul_add, ← Finset.sum_div]
      split_ifs <;> field_simp <;> rw [← Finset.sum_mul] <;> ring
    have he (j : ι) := scaled_abs_le_endpointBound hx0 hx1
      (residual0 D A₀ B i j) (residual1 A₁ B i j)
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => he j)
    have hr : 4*(∑ j, (endpointBound (residual0 D A₀ B i j)
        (residual1 A₁ B i j) : ℝ)) ≤ 60*(D : ℝ) := by exact_mod_cast hR i
    simp only [hentry, abs_div, abs_of_pos hd, ← Finset.sum_div]
    apply (div_le_iff₀ hd).mpr
    rw [← Finset.mul_sum] at hsum
    linarith only [hsum, hr]

end RationalMatrixCertificate
end LinePackings
