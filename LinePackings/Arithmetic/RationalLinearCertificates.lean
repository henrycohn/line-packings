module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Exact certificates for finite rational strict and weak inequalities

Rows mean their literal rational linear inequalities over real variables.
A certificate lists distinct rows with positive rational weights. Its checked
column sums vanish, and its bound sum is negative, or zero with a strict row.
This is only the algebraic certificate theorem: deriving rows from geometry is
a separate obligation, never a field of the system or certificate.
-/

@[expose] public section

namespace LinePackings.RationalLinearCertificate

/-- A finite rational system, including its original strictness flags. -/
structure System where
  variableCount : ℕ
  constraints : ℕ
  coefficient : Fin constraints → Fin variableCount → ℚ
  bound : Fin constraints → ℚ
  strict : Fin constraints → Bool

/-- The real linear form of the indicated row, with no constant term. -/
noncomputable def System.value (S : System) (x : Fin S.variableCount → ℝ)
    (i : Fin S.constraints) : ℝ := ∑ j, (S.coefficient i j : ℝ) * x j

/-- Literal satisfaction of every original strict or weak inequality. -/
def System.Satisfies (S : System) (x : Fin S.variableCount → ℝ) : Prop :=
  ∀ i, if S.strict i then S.value x i < (S.bound i : ℝ)
    else S.value x i ≤ (S.bound i : ℝ)

/-- The original finite list of indexed rational multipliers. -/
structure Certificate (S : System) where
  size : ℕ
  row : Fin size → Fin S.constraints
  weight : Fin size → ℚ

def Certificate.columnSum {S : System} (C : Certificate S) (j : Fin S.variableCount) : ℚ :=
  ∑ i, C.weight i * S.coefficient (C.row i) j

def Certificate.boundSum {S : System} (C : Certificate S) : ℚ :=
  ∑ i, C.weight i * S.bound (C.row i)

/-- The exact finite test, including row uniqueness and the zero-bound strict case. -/
def Certificate.check {S : System} (C : Certificate S) : Bool :=
  decide ((∀ i, 0 < C.weight i) ∧ Function.Injective C.row ∧
    (∀ j, C.columnSum j = 0) ∧
    (C.boundSum < 0 ∨ (C.boundSum = 0 ∧ ∃ i, S.strict (C.row i) = true)))

theorem Certificate.check_iff {S : System} (C : Certificate S) :
    C.check = true ↔ (∀ i, 0 < C.weight i) ∧ Function.Injective C.row ∧
      (∀ j, C.columnSum j = 0) ∧
      (C.boundSum < 0 ∨ (C.boundSum = 0 ∧ ∃ i, S.strict (C.row i) = true)) := by
  simp only [Certificate.check, decide_eq_true_eq]

theorem System.Satisfies.le {S : System} {x : Fin S.variableCount → ℝ}
    (h : S.Satisfies x) (i : Fin S.constraints) : S.value x i ≤ (S.bound i : ℝ) := by
  cases hi : S.strict i with
  | false => simpa only [System.Satisfies, hi, Bool.false_eq_true, ite_false] using h i
  | true => exact (by simpa only [hi, ite_true] using h i : S.value x i < (S.bound i : ℝ)).le

theorem Certificate.weighted_value {S : System} (C : Certificate S)
    (x : Fin S.variableCount → ℝ) :
    (∑ i, (C.weight i : ℝ) * S.value x (C.row i)) =
      ∑ j, (C.columnSum j : ℝ) * x j := by
  simp only [System.value, Certificate.columnSum, Rat.cast_sum, Rat.cast_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- A successful finite certificate rules out every real assignment to the rows. -/
theorem Certificate.not_satisfies {S : System} {C : Certificate S}
    (hcheck : C.check = true) (x : Fin S.variableCount → ℝ) : ¬ S.Satisfies x := by
  obtain ⟨hweight, _, hcolumn, hbound⟩ := C.check_iff.mp hcheck
  intro hx
  have hweight' (i) : (0 : ℝ) < C.weight i := Rat.cast_pos.mpr (hweight i)
  have hzero : (∑ i, (C.weight i : ℝ) * S.value x (C.row i)) = 0 := by
    rw [C.weighted_value]
    simp only [hcolumn, Rat.cast_zero, zero_mul, Finset.sum_const_zero]
  have hle (i) : (C.weight i : ℝ) * S.value x (C.row i) ≤
      (C.weight i : ℝ) * (S.bound (C.row i) : ℝ) :=
    mul_le_mul_of_nonneg_left (hx.le (C.row i)) (hweight' i).le
  have hcast : (∑ i, (C.weight i : ℝ) * (S.bound (C.row i) : ℝ)) = C.boundSum := by
    simp only [Certificate.boundSum, Rat.cast_sum, Rat.cast_mul]
  rcases hbound with hneg | ⟨heq, i, hstrict⟩
  · have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
    rw [hzero, hcast] at hsum
    exact (not_lt_of_ge hsum) (Rat.cast_lt_zero.mpr hneg)
  · have hlt : (C.weight i : ℝ) * S.value x (C.row i) <
        (C.weight i : ℝ) * (S.bound (C.row i) : ℝ) := by
      have hi : S.value x (C.row i) < (S.bound (C.row i) : ℝ) := by
        simpa only [hstrict, ite_true] using hx (C.row i)
      exact mul_lt_mul_of_pos_left hi (hweight' i)
    have hsum := Finset.sum_lt_sum (s := Finset.univ)
      (fun i _ => hle i) ⟨i, Finset.mem_univ i, hlt⟩
    rw [hzero, hcast, heq, Rat.cast_zero] at hsum
    exact (lt_irrefl 0) hsum

/-- With a negative bound, even the selected weak inequalities are inconsistent.
Unselected rows and all strictness flags are unnecessary for this conclusion. -/
theorem Certificate.not_supported_weakly_satisfies {S : System} {C : Certificate S}
    (hcheck : C.check = true) (hbound : C.boundSum < 0)
    (x : Fin S.variableCount → ℝ) :
    ¬ ∀ i, S.value x (C.row i) ≤ (S.bound (C.row i) : ℝ) := by
  obtain ⟨hweight, _, hcolumn, _⟩ := C.check_iff.mp hcheck
  intro hx
  have hzero : (∑ i, (C.weight i : ℝ) * S.value x (C.row i)) = 0 := by
    rw [C.weighted_value]
    simp only [hcolumn, Rat.cast_zero, zero_mul, Finset.sum_const_zero]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hx i) (Rat.cast_pos.mpr (hweight i)).le)
  rw [hzero] at hsum
  have hcast : (∑ i, (C.weight i : ℝ) * (S.bound (C.row i) : ℝ)) = C.boundSum := by
    simp only [Certificate.boundSum, Rat.cast_sum, Rat.cast_mul]
  rw [hcast] at hsum
  exact (not_lt_of_ge hsum) (Rat.cast_lt_zero.mpr hbound)

end LinePackings.RationalLinearCertificate
