module

public import LinePackings.Arithmetic.DyadicBounds
import Mathlib.Data.Rat.Floor

/-! # Integer arithmetic on the certificate grid

An endpoint is its signed numerator over the fixed denominator `2^48`.
The conversion theorems identify the results with the existing rational checker,
including its outward rounding at negative endpoints.
-/

@[expose] public section

namespace LinePackings.ScaledIntervals

open RationalBounds

def scale : ℕ := 281474976710656

def value (a : ℤ) : ℚ := a / (scale : ℚ)

abbrev Bounds := ℤ × ℤ

def interval (a : Bounds) : Interval := (value a.1, value a.2)

private theorem scale_pos : (0 : ℚ) < scale := by decide

private theorem scale_eq : (scale : ℚ) = dyadicScale := by decide

theorem value_le {a b : ℤ} : value a ≤ value b ↔ a ≤ b := by
  simp only [value, div_le_div_iff_of_pos_right scale_pos, Int.cast_le]

theorem value_lt {a b : ℤ} : value a < value b ↔ a < b := by
  simp only [value, div_lt_div_iff_of_pos_right scale_pos, Int.cast_lt]

theorem value_neg (a : ℤ) : value (-a) = - value a := by simp [value, neg_div]

private theorem product (a b : ℤ) :
    value a * value b = (↑(a*b) : ℚ) / ((scale : ℚ) * scale) := by
  simp only [value, div_mul_div_comm, Int.cast_mul]

private theorem down (a : ℤ) :
    roundDown ((a : ℚ) / ((scale : ℚ) * scale)) = value (a / (scale : ℤ)) := by
  rw [roundDown, ← scale_eq, value, ← div_div, div_mul_cancel₀ _ scale_pos.ne',
    Rat.floor_intCast_div_natCast]

private theorem up (a : ℤ) :
    roundUp ((a : ℚ) / ((scale : ℚ) * scale)) = value (-(-a / (scale : ℤ))) := by
  rw [roundUp, ← scale_eq, value, ← div_div, div_mul_cancel₀ _ scale_pos.ne',
    Rat.ceil_intCast_div_natCast]

/-- The extrema are taken before either division by the grid denominator. -/
def mul (a b : Bounds) : Bounds :=
  let ll := a.1 * b.1
  let lu := a.1 * b.2
  let ul := a.2 * b.1
  let uu := a.2 * b.2
  (min (min ll lu) (min ul uu) / (scale : ℤ),
   -(-(max (max ll lu) (max ul uu)) / (scale : ℤ)))

theorem interval_mul (a b : Bounds) :
    interval (mul a b) = mulInterval (interval a) (interval b) := by
  have h := (mul_pos scale_pos scale_pos).le
  simp only [mul, interval, mulInterval, rounded, product, min_div_div_right h,
    max_div_div_right h, ← Int.cast_min, ← Int.cast_max, down, up]

theorem value_zero : value 0 = 0 := by simp [value]

theorem value_scale : value (scale : ℤ) = 1 := by
  simp [value, scale_pos.ne']

def point (n : ℤ) : Bounds := (n * scale, n * scale)

theorem interval_point (n : ℤ) : interval (point n) = ((n : ℚ), (n : ℚ)) := by
  simp only [interval, point, value, Int.cast_mul, Int.cast_natCast, mul_div_cancel_right₀ _ scale_pos.ne']

def neg (a : Bounds) : Bounds := (-a.2, -a.1)
def add (a b : Bounds) : Bounds := (a.1+b.1, a.2+b.2)
def sub (a b : Bounds) : Bounds := (a.1-b.2, a.2-b.1)
def inter (a b : Bounds) : Bounds := (max a.1 b.1, min a.2 b.2)

theorem interval_neg (a : Bounds) : interval (neg a) = negInterval (interval a) := by
  simp only [interval, neg, negInterval, value_neg]

theorem interval_add (a b : Bounds) : interval (add a b) = addInterval (interval a) (interval b) := by
  simp only [interval, add, addInterval, value, Int.cast_add, add_div]

theorem interval_sub (a b : Bounds) : interval (sub a b) = subInterval (interval a) (interval b) := by
  simp only [interval, sub, subInterval, value, Int.cast_sub, sub_div]

theorem interval_inter (a b : Bounds) :
    interval (inter a b) = intersectInterval (interval a) (interval b) := by
  simp only [interval, inter, intersectInterval, value, Int.cast_max, Int.cast_min,
    max_div_div_right scale_pos.le, min_div_div_right scale_pos.le]

/-- Floor division, also with a negative denominator. Rational division is total at zero. -/
def floorQuot (a : ℤ) : ℤ → ℤ
  | .ofNat n => a / (n : ℤ)
  | .negSucc n => (-a) / ((n+1 : ℕ) : ℤ)

private theorem floor_ratio (a b : ℤ) : ⌊(a : ℚ) / (b : ℚ)⌋ = floorQuot a b := by
  cases b with
  | ofNat n => exact Rat.floor_intCast_div_natCast a n
  | negSucc n =>
    change ⌊(a : ℚ) / ((Int.negSucc n : ℤ) : ℚ)⌋ = (-a) / ((n+1 : ℕ) : ℤ)
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) from rfl, Int.cast_neg, div_neg, ← neg_div,
      ← Int.cast_neg, Int.cast_natCast, Rat.floor_intCast_div_natCast]

private theorem ceil_ratio (a b : ℤ) : ⌈(a : ℚ) / (b : ℚ)⌉ = -floorQuot (-a) b := by
  conv_lhs => rw [← neg_neg ⌈_⌉, ← Int.floor_neg, ← neg_div, ← Int.cast_neg, floor_ratio]

def recip (a : Bounds) : Bounds :=
  let s : ℤ := scale
  (floorQuot (s*s) a.2, -floorQuot (-(s*s)) a.1)

theorem interval_recip (a : Bounds) : interval (recip a) = reciprocalInterval (interval a) := by
  have h (b : ℤ) : (1 / value b) * dyadicScale = (↑((scale : ℤ) * scale) : ℚ) / b := by
    rw [value, ← scale_eq, one_div_div, Int.cast_mul, Int.cast_natCast, div_mul_eq_mul_div]
  simp only [recip, interval, reciprocalInterval, rounded, roundDown, roundUp, h, floor_ratio, ceil_ratio]
  simp only [value, scale_eq]

def square (a : Bounds) : Bounds :=
  let (lo,hi) := if 0 ≤ a.1 then (a.1*a.1, a.2*a.2)
    else if a.2 ≤ 0 then (a.2*a.2, a.1*a.1) else (0, max (a.1*a.1) (a.2*a.2))
  (lo / (scale : ℤ), -(-hi / (scale : ℤ)))

theorem interval_square (a : Bounds) : interval (square a) = squareInterval (interval a) := by
  have h := (mul_pos scale_pos scale_pos).le
  have h₁ : 0 ≤ value a.1 ↔ 0 ≤ a.1 := value_zero ▸ value_le
  have h₂ : value a.2 ≤ 0 ↔ a.2 ≤ 0 := value_zero ▸ value_le
  have hz : roundDown 0 = 0 := by simp [roundDown]
  simp only [square, squareInterval, interval, h₁, h₂, sq]
  split <;> (try split) <;>
    simp only [rounded, product, max_div_div_right h, ← Int.cast_max, up, down,
      Int.zero_ediv, value_zero, hz]

end LinePackings.ScaledIntervals
