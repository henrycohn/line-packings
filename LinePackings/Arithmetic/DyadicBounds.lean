module

public import LinePackings.Arithmetic.RationalBounds
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum

/-! # Executable dyadic enclosures for the case certificates

The interpretation is `RationalBounds.Mem`. Multiplication, squaring and
reciprocals round outwards. The reciprocal rule requires a positive lower
endpoint. Intersections may be empty, which certifies a contradiction.
-/

@[expose] public section

namespace LinePackings.RationalBounds

abbrev Interval := ℚ × ℚ

def dyadicScale : ℚ := 281474976710656

def roundDown (x : ℚ) : ℚ := (Int.floor (x * dyadicScale) : ℚ) / dyadicScale

def roundUp (x : ℚ) : ℚ := (Int.ceil (x * dyadicScale) : ℚ) / dyadicScale

private theorem dyadicScale_pos : 0 < dyadicScale := by decide

theorem roundDown_le (x : ℚ) : roundDown x ≤ x :=
  (div_le_iff₀ dyadicScale_pos).mpr (Int.floor_le _)

theorem le_roundUp (x : ℚ) : x ≤ roundUp x :=
  (le_div_iff₀ dyadicScale_pos).mpr (Int.le_ceil _)

def rounded (I : Interval) : Interval := (roundDown I.1, roundUp I.2)

theorem mem_rounded {I : Interval} {x : ℝ} (hx : Mem I x) : Mem (rounded I) x :=
  weaken hx (roundDown_le _) (le_roundUp _)

def negInterval (I : Interval) : Interval := (-I.2, -I.1)

def addInterval (I J : Interval) : Interval := (I.1+J.1, I.2+J.2)

def subInterval (I J : Interval) : Interval := (I.1-J.2, I.2-J.1)

def mulInterval (I J : Interval) : Interval := rounded
  (min (min (I.1*J.1) (I.1*J.2)) (min (I.2*J.1) (I.2*J.2)),
   max (max (I.1*J.1) (I.1*J.2)) (max (I.2*J.1) (I.2*J.2)))

def squareInterval (I : Interval) : Interval := rounded <|
  if 0 ≤ I.1 then (I.1^2,I.2^2)
  else if I.2 ≤ 0 then (I.2^2,I.1^2)
  else (0,max (I.1^2) (I.2^2))

def reciprocalInterval (I : Interval) : Interval := rounded (1/I.2, 1/I.1)

def intersectInterval (I J : Interval) : Interval := (max I.1 J.1, min I.2 J.2)

theorem mem_negInterval {I : Interval} {x : ℝ} (hx : Mem I x) : Mem (negInterval I) (-x) := by
  exact ⟨by simpa only [negInterval,Rat.cast_neg] using neg_le_neg hx.2,
    by simpa only [negInterval,Rat.cast_neg] using neg_le_neg hx.1⟩

theorem mem_addInterval {I J : Interval} {x y : ℝ} (hx : Mem I x) (hy : Mem J y) :
    Mem (addInterval I J) (x+y) := add hx hy le_rfl le_rfl

theorem mem_subInterval {I J : Interval} {x y : ℝ} (hx : Mem I x) (hy : Mem J y) :
    Mem (subInterval I J) (x-y) := sub hx hy le_rfl le_rfl

theorem mem_mulInterval {I J : Interval} {x y : ℝ} (hx : Mem I x) (hy : Mem J y) :
    Mem (mulInterval I J) (x*y) := mem_rounded (mul hx hy le_rfl le_rfl)

theorem mem_squareInterval {I : Interval} {x : ℝ} (hx : Mem I x) :
    Mem (squareInterval I) (x^2) := by
  apply mem_rounded
  split
  · rename_i h
    have h0 : (0:ℝ) ≤ I.1 := Rat.cast_nonneg.mpr h
    exact ⟨by simpa only [Rat.cast_pow] using pow_le_pow_left₀ h0 hx.1 2,
      by simpa only [Rat.cast_pow] using pow_le_pow_left₀ (h0.trans hx.1) hx.2 2⟩
  · split
    · rename_i h
      have h0 : (I.2:ℝ) ≤ 0 := Rat.cast_nonpos.mpr h
      have hL := pow_le_pow_left₀ (neg_nonneg.mpr h0) (neg_le_neg hx.2) 2
      have hU := pow_le_pow_left₀ (neg_nonneg.mpr (hx.2.trans h0)) (neg_le_neg hx.1) 2
      exact ⟨by simpa only [Even.neg_pow (by decide : Even 2),Rat.cast_pow] using hL,
        by simpa only [Even.neg_pow (by decide : Even 2),Rat.cast_pow] using hU⟩
    · refine ⟨by simpa only [Rat.cast_zero] using sq_nonneg x,?_⟩
      rw [Rat.cast_max,Rat.cast_pow,Rat.cast_pow]
      rcases le_total 0 x with h | h
      · exact (pow_le_pow_left₀ h hx.2 2).trans (le_max_right _ _)
      · have hl := pow_le_pow_left₀ (neg_nonneg.mpr h) (neg_le_neg hx.1) 2
        rw [Even.neg_pow (by decide : Even 2),Even.neg_pow (by decide : Even 2)] at hl
        exact hl.trans (le_max_left _ _)

theorem mem_reciprocalInterval {I : Interval} {x : ℝ} (hx : Mem I x) (hpos : 0 < I.1) :
    Mem (reciprocalInterval I) (1/x) := mem_rounded (inv_pos hx hpos le_rfl le_rfl)

theorem mem_intersectInterval {I J : Interval} {x : ℝ} (hx : Mem I x) (hy : Mem J x) :
    Mem (intersectInterval I J) x := by
  exact ⟨by simpa only [intersectInterval,Rat.cast_max] using max_le hx.1 hy.1,
    by simpa only [intersectInterval,Rat.cast_min] using le_min hx.2 hy.2⟩

theorem not_mem_of_width_neg {I : Interval} (h : I.2 < I.1) {x : ℝ} (hx : Mem I x) : False :=
  (not_le_of_gt (Rat.cast_lt.mpr h)) (hx.1.trans hx.2)

end LinePackings.RationalBounds
