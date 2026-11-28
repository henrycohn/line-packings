module

public import LinePackings.Arithmetic.PolynomialCertificates
public import Mathlib.Algebra.BigOperators.Fin

/-! # Finite sums of exact coefficient lists -/

@[expose] public section

namespace LinePackings.PolynomialCertificate

def sumCoefficients : {n : ℕ} → (Fin n → List ℚ) → List ℚ
  | 0, _ => []
  | n+1, p => add (p 0) (sumCoefficients (fun i : Fin n => p i.succ))

theorem value_sumCoefficients {n : ℕ} (p : Fin n → List ℚ) (x : ℝ) :
    value (sumCoefficients p) x = ∑ i, value (p i) x := by
  induction n with
  | zero => simp only [sumCoefficients, value_nil, Fin.sum_univ_zero]
  | succ n ih => rw [sumCoefficients, value_add, Fin.sum_univ_succ, ih]

end LinePackings.PolynomialCertificate
