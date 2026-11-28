module

public import LinePackings.Arithmetic.ScaledIntervals
public import LinePackings.Arithmetic.DyadicRoots

/-! # Outward square roots on the integer grid -/

@[expose] public section

namespace LinePackings.ScaledIntervals

open RationalBounds

/-- Clamp the lower endpoint at zero. Use the rational checker's extra grid
step at the upper endpoint, including when that endpoint has an exact root. -/
def root (a : Bounds) : Option Bounds :=
  if a.1 ≤ a.2 then
    if 0 ≤ a.2 then
      some (Int.ofNat (Nat.sqrt (a.1.toNat * scale)),
        Int.ofNat (Nat.sqrt (a.2.toNat * scale) + 1))
    else none
  else none

private theorem scale_eq_dyadic : (scale : ℚ) = dyadicScale := by decide

private theorem scaledRootFloor_value (n : ℕ) :
    scaledRootFloor (value (n : ℤ)) = Nat.sqrt (n * scale) := by
  have hnz : (scale : ℚ) ≠ 0 := by decide
  unfold scaledRootFloor value
  have h : ((n : ℤ) : ℚ) / scale * dyadicScale ^ 2 = (↑(n * scale) : ℚ) := by
    rw [← scale_eq_dyadic, pow_two, ← mul_assoc, div_mul_cancel₀ _ hnz, Nat.cast_mul,
      Int.cast_natCast]
  rw [h, Nat.floor_natCast]

private theorem value_toNat (a : ℤ) : value (a.toNat : ℤ) = max 0 (value a) := by
  by_cases ha : 0 ≤ a
  · have hv : 0 ≤ value a := value_zero ▸ value_le.mpr ha
    rw [Int.toNat_of_nonneg ha, max_eq_right hv]
  · have hn : a ≤ 0 := by omega
    have hv : value a ≤ 0 := value_zero ▸ value_le.mpr hn
    have hz : a.toNat = 0 := by omega
    rw [hz, max_eq_left hv]
    exact value_zero

/-- A successful integer square root decodes to the existing rational interval. -/
theorem interval_root {a result : Bounds} (h : root a = some result) :
    interval result = rootInterval (interval a) := by
  unfold root at h
  split at h
  · split at h
    next hnonneg =>
      obtain rfl := Option.some.inj h
      unfold interval rootInterval rootDown rootUp
      dsimp only
      have hu : scaledRootFloor (value a.2) = Nat.sqrt (a.2.toNat * scale) := by
        have he := congrArg value (Int.toNat_of_nonneg hnonneg)
        rw [← he, scaledRootFloor_value]
      rw [← value_toNat, scaledRootFloor_value, hu]
      simp [value, scale_eq_dyadic]
    next => contradiction
  · contradiction

theorem mem_root {a result : Bounds} {x : ℝ} (h : root a = some result)
    (hx : Mem (interval a) x) (h0 : 0 ≤ x) : Mem (interval result) (Real.sqrt x) := by
  rw [interval_root h]
  exact mem_rootInterval hx h0

end LinePackings.ScaledIntervals
