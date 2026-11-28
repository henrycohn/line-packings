module

public import LinePackings.Geometry.Contact.LiftedContacts
import LinePackings.Geometry.Contact.NegativeContactCycles
import LinePackings.Geometry.SignedQuadrilateralIdentities
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The mixed-sign common-neighbor obstruction

Two length-two paths with the same sign form an equilateral quadrilateral.
A third path with the opposite sign bounds the same diagonal from the other
side. Above coherence `69/100` these bounds contradict each other.
-/

public section

namespace LinePackings

/-- If there is a two-step contact path to each lift of the second endpoint,
the common neighbor on either specified sheet is unique. -/
theorem eq_of_mixed_contact_paths {N : ℕ} {X : Configuration 3 N}
    (hX : IsLinePacking X) (hc : 69/100 < coherence X) {u v a b z : LiftedVertex N}
    (hua : (liftedContactGraph X).Adj u a) (hav : (liftedContactGraph X).Adj a v)
    (hub : (liftedContactGraph X).Adj u b) (hbv : (liftedContactGraph X).Adj b v)
    (huz : (liftedContactGraph X).Adj u z)
    (hzv : (liftedContactGraph X).Adj z (liftedAntipode v)) : a = b := by
  have huv : u ≠ v := by
    rintro rfl
    exact lifted_contact_two_step_not_antipode (by linarith only [hc]) huz hzv
  by_contra hab
  let Q : Configuration 3 4 := ![liftedPoint X u, liftedPoint X a, liftedPoint X v, liftedPoint X b]
  have hu (i : Fin 4) : ‖Q i‖ = 1 := by
    fin_cases i <;> exact norm_liftedPoint hX.1 _
  let c := coherence X
  let A := inner ℝ (liftedPoint X u) (liftedPoint X v)
  let B := inner ℝ (liftedPoint X a) (liftedPoint X b)
  have diag : (1+A)*(1+B) = 4*c^2 :=
    equilateral_quadrilateral_diagonal_identity Q hu hua.2 hav.2 hbv.symm.2 hub.symm.2
      ((liftedPoint_injective hX).ne huv) ((liftedPoint_injective hX).ne hab)
  have lower : 2*c^2-1 ≤ A := two_contacts_inner_ge
    (norm_liftedPoint hX.1 a) (norm_liftedPoint hX.1 u) (norm_liftedPoint hX.1 v)
    hua.symm.2 hav.2
  have opposite := two_contacts_inner_ge (norm_liftedPoint hX.1 z) (norm_liftedPoint hX.1 u)
    (norm_liftedPoint hX.1 (liftedAntipode v)) huz.symm.2 hzv.2
  rw [liftedPoint_antipode, inner_neg_right] at opposite
  have upper : 1+A ≤ 2-2*c^2 := by linarith only [opposite]
  have hB : B ≤ c := liftedPoint_inner_le_coherence hX.1 hab
  have hc' : 69/100 < c := hc
  have bound : 4*c^2 ≤ (2-2*c^2)*(1+c) := calc
    _ = (1+A)*(1+B) := diag.symm
    _ ≤ (1+A)*(1+c) := mul_le_mul_of_nonneg_left (by linarith only [hB])
      (by linarith only [lower, sq_nonneg c])
    _ ≤ _ := mul_le_mul_of_nonneg_right upper (by linarith only [hc'])
  -- Subtract the value of c³ + 3c² − c − 1 at 69/100.
  have factor : 0 ≤ c^2 + (369/100)*c + 15461/10000 := by
    linarith only [sq_nonneg c, hc']
  nlinarith only [bound, mul_nonneg (sub_nonneg.mpr hc'.le) factor]

end LinePackings
