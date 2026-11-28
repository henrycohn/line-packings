module

public import LinePackings.Certificates.Terminal.TwelveData
public import Mathlib.Algebra.BigOperators.Fin

/-! # The signed vertex–quadrilateral incidence matrix of the terminal map -/

@[expose] public section
namespace LinePackings.Certificates.Terminal.Twelve

/-- Sign records which opposite pair of quadrilateral `j` contains vertex `v`. -/
def B (v : Fin 12) (j : Fin 9) : ℤ :=
  if (quadWord j 0).val / 2 = v.val ∨ (quadWord j 2).val / 2 = v.val then 1
  else if (quadWord j 1).val / 2 = v.val ∨ (quadWord j 3).val / 2 = v.val then -1
  else 0

theorem bsum : ∀ v, ∑ j, |B v j| = 3 := by decide +kernel

theorem rB : ∀ i j, ∑ v, R i v * B v j = if i = j then 4 else 0 := by decide +kernel

theorem rsum : ∀ i, ∑ v, R i v = 0 := by decide +kernel

theorem convex : ∀ i, (∑ j, max (∑ v, R i v * |B v j|) 0) = 4 ∧
    (∑ j, max (-(∑ v, R i v * |B v j|)) 0) = 4 := by decide +kernel

end LinePackings.Certificates.Terminal.Twelve
