module

public import LinePackings.Arithmetic.DyadicBounds
import Mathlib.Data.Nat.Sqrt

/-! # Outward square-root enclosures for the circle evaluator -/

@[expose] public section

namespace LinePackings.RationalBounds

private theorem scale_pos : 0 < dyadicScale := by decide

def scaledRootFloor (x : ℚ) : ℕ := Nat.sqrt (Nat.floor (x*dyadicScale^2))

def rootDown (x : ℚ) : ℚ := (scaledRootFloor x : ℚ)/dyadicScale

def rootUp (x : ℚ) : ℚ := ((scaledRootFloor x : ℚ)+1)/dyadicScale

theorem rootDown_nonneg (x : ℚ) : 0 ≤ rootDown x :=
  div_nonneg (Nat.cast_nonneg _) scale_pos.le

theorem rootUp_nonneg (x : ℚ) : 0 ≤ rootUp x :=
  div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) scale_pos.le

theorem rootDown_sq_le {x : ℚ} (hx : 0 ≤ x) : (rootDown x)^2 ≤ x := by
  rw [rootDown,div_pow]
  apply (div_le_iff₀ (pow_pos scale_pos _)).mpr
  have h := Nat.sqrt_le' (Nat.floor (x*dyadicScale^2))
  exact (by exact_mod_cast h : (scaledRootFloor x : ℚ)^2 ≤ (Nat.floor (x*dyadicScale^2) : ℚ)).trans
    (Nat.floor_le (mul_nonneg hx (sq_nonneg _)))

theorem le_rootUp_sq (x : ℚ) : x ≤ (rootUp x)^2 := by
  rw [rootUp,div_pow]
  apply (le_div_iff₀ (pow_pos scale_pos _)).mpr
  have h := Nat.succ_le_iff.mpr (Nat.lt_succ_sqrt' (Nat.floor (x*dyadicScale^2)))
  exact (Nat.lt_floor_add_one (x*dyadicScale^2)).le.trans
    (by exact_mod_cast h : (Nat.floor (x*dyadicScale^2) : ℚ)+1 ≤ ((scaledRootFloor x : ℚ)+1)^2)

def rootInterval (I : Interval) : Interval := (rootDown (max 0 I.1),rootUp I.2)

theorem mem_rootInterval {I : Interval} {x : ℝ} (hx : Mem I x) (h0 : 0 ≤ x) :
    Mem (rootInterval I) (Real.sqrt x) := by
  have hi : Mem (max 0 I.1,I.2) x := ⟨by rw [Rat.cast_max,Rat.cast_zero]; exact max_le h0 hx.1,hx.2⟩
  exact sqrt hi (rootDown_nonneg _) (rootUp_nonneg _) (rootDown_sq_le (le_max_left _ _)) (le_rootUp_sq _)

end LinePackings.RationalBounds
