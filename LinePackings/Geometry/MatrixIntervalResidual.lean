module

public import LinePackings.Geometry.MatrixResidualBounds
public import LinePackings.Arithmetic.RationalBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer residual certificates for an entrywise enclosed real matrix

`L ≤ F A ≤ U` and an integer matrix `B` certify the residual of `(B/D) A`.
Every endpoint computation is integer arithmetic; the real enclosure and
positive scales are explicit premises of this generic soundness theorem.
-/

@[expose] public section

namespace LinePackings.MatrixIntervalResidual

open Matrix

/-- Literal rational scaling of integer matrix data; no inverse property is asserted. -/
noncomputable def scaled {ι κ : Type*} (B : Matrix ι κ ℤ) (D : ℤ) : Matrix ι κ ℝ :=
  fun i k => (B i k:ℝ)/(D:ℝ)

def lower {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (D F : ℤ) (L U : Matrix κ ι ℤ) (B : Matrix ι κ ℤ) (i j : ι) : ℤ :=
  (if i=j then D*F else 0)-∑ k, max (B i k*L k j) (B i k*U k j)

def upper {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (D F : ℤ) (L U : Matrix κ ι ℤ) (B : Matrix ι κ ℤ) (i j : ι) : ℤ :=
  (if i=j then D*F else 0)-∑ k, min (B i k*L k j) (B i k*U k j)

def radius {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (D F : ℤ) (L U : Matrix κ ι ℤ) (B : Matrix ι κ ℤ) (i j : ι) : ℤ :=
  max |lower D F L U B i j| |upper D F L U B i j|

theorem entry_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (L U : Matrix κ ι ℤ) (B : Matrix ι κ ℤ)
    {D F : ℤ} (hD : 0 < D) (hF : 0 < F)
    (hA : ∀ k j, (L k j:ℝ) ≤ (F:ℝ)*A k j ∧ (F:ℝ)*A k j ≤ (U k j:ℝ))
    (i j : ι) :
    (D:ℝ)*F*|((1:Matrix ι ι ℝ)-scaled B D*A) i j| ≤
      (radius D F L U B i j:ℝ) := by
  let C : Matrix ι κ ℝ := scaled B D
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hf : (0:ℝ) < F := by exact_mod_cast hF
  have hid : (D:ℝ)*F*(((1 : Matrix ι ι ℝ)-C*A) i j) =
      (if i=j then (D:ℝ)*F else 0)-∑ k, (B i k:ℝ)*((F:ℝ)*A k j) := by
    change (D:ℝ)*F*((if i=j then 1 else 0)-∑ k, ((B i k:ℝ)/(D:ℝ))*A k j) = _
    rw [mul_sub, Finset.mul_sum]
    have ht (k : κ) : (D:ℝ)*F*((B i k:ℝ)/(D:ℝ)*A k j) = (B i k:ℝ)*((F:ℝ)*A k j) := by
      field_simp
    simp only [ht]
    split_ifs <;> simp
  have hlo : (lower D F L U B i j:ℝ) ≤ (D:ℝ)*F*(((1 : Matrix ι ι ℝ)-C*A) i j) := by
    rw [hid]
    simp only [lower, Int.cast_sub, Int.cast_ite, Int.cast_mul, Int.cast_zero,
      Int.cast_sum, Int.cast_max]
    apply sub_le_sub_left
    exact Finset.sum_le_sum (fun k _ =>
      (RationalBounds.mul_constant_bounds (hA k j).1 (hA k j).2 (B i k:ℝ)).2)
  have hhi : (D:ℝ)*F*(((1 : Matrix ι ι ℝ)-C*A) i j) ≤ (upper D F L U B i j:ℝ) := by
    rw [hid]
    simp only [upper, Int.cast_sub, Int.cast_ite, Int.cast_mul, Int.cast_zero,
      Int.cast_sum, Int.cast_min]
    apply sub_le_sub_left
    exact Finset.sum_le_sum (fun k _ =>
      (RationalBounds.mul_constant_bounds (hA k j).1 (hA k j).2 (B i k:ℝ)).1)
  have ha : |(D:ℝ)*F*(((1 : Matrix ι ι ℝ)-C*A) i j)| ≤
      max |(lower D F L U B i j:ℝ)| |(upper D F L U B i j:ℝ)| := by
    rw [abs_le]
    constructor
    · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlo)
    · exact hhi.trans ((le_abs_self _).trans (le_max_right _ _))
  simpa only [radius, Int.cast_max, Int.cast_abs, abs_mul, abs_of_pos hd, abs_of_pos hf, C] using ha

theorem row_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (L U : Matrix κ ι ℤ) (B : Matrix ι κ ℤ)
    {D F R : ℤ} (hD : 0 < D) (hF : 0 < F) (hR : 0 < R)
    (hA : ∀ k j, (L k j:ℝ) ≤ (F:ℝ)*A k j ∧ (F:ℝ)*A k j ≤ (U k j:ℝ))
    (hcheck : ∀ i, R*(∑ j, radius D F L U B i j) ≤ D*F) (i : ι) :
    (∑ j, |((1:Matrix ι ι ℝ)-scaled B D*A) i j|) ≤ 1/(R:ℝ) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hf : (0:ℝ) < F := by exact_mod_cast hF
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => entry_bound A L U B hD hF hA i j)
  rw [← Finset.mul_sum] at hsum
  have hc : (R:ℝ)*(∑ j, (radius D F L U B i j:ℝ)) ≤ (D:ℝ)*F := by exact_mod_cast hcheck i
  have hb := mul_le_mul_of_nonneg_left hsum hr.le
  have hscaled : ((D:ℝ)*F)*((R:ℝ)*(∑ j,
      |((1:Matrix ι ι ℝ)-scaled B D*A) i j|)) ≤ ((D:ℝ)*F)*1 := by
    calc
      _ = (R:ℝ)*((D:ℝ)*F*(∑ j, |((1:Matrix ι ι ℝ)-scaled B D*A) i j|)) := by ring
      _ ≤ _ := by simpa only [mul_one] using hb.trans hc
  have hsmall := (mul_le_mul_iff_of_pos_left (mul_pos hd hf)).mp hscaled
  exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hsmall)

theorem row_bound_strict {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (L U : Matrix κ ι ℤ) (B : Matrix ι κ ℤ)
    {D F R : ℤ} (hD : 0 < D) (hF : 0 < F) (hR : 0 < R)
    (hA : ∀ k j, (L k j:ℝ) ≤ (F:ℝ)*A k j ∧ (F:ℝ)*A k j ≤ (U k j:ℝ))
    (hcheck : ∀ i, R*(∑ j, radius D F L U B i j) < D*F) (i : ι) :
    (∑ j, |((1:Matrix ι ι ℝ)-scaled B D*A) i j|) < 1/(R:ℝ) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hf : (0:ℝ) < F := by exact_mod_cast hF
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => entry_bound A L U B hD hF hA i j)
  rw [← Finset.mul_sum] at hsum
  have hc : (R:ℝ)*(∑ j, (radius D F L U B i j:ℝ)) < (D:ℝ)*F := by exact_mod_cast hcheck i
  have hb := mul_le_mul_of_nonneg_left hsum hr.le
  have hscaled : ((D:ℝ)*F)*((R:ℝ)*(∑ j, |((1:Matrix ι ι ℝ)-scaled B D*A) i j|)) <
      ((D:ℝ)*F)*1 := by
    calc
      _ = (R:ℝ)*((D:ℝ)*F*(∑ j, |((1:Matrix ι ι ℝ)-scaled B D*A) i j|)) := by ring
      _ < _ := by simpa only [mul_one] using hb.trans_lt hc
  have hsmall := (mul_lt_mul_iff_of_pos_left (mul_pos hd hf)).mp hscaled
  exact (lt_div_iff₀ hr).mpr (by simpa only [mul_comm] using hsmall)

end LinePackings.MatrixIntervalResidual
