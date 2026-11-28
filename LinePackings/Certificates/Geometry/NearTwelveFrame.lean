module

public import LinePackings.Certificates.Geometry.NearTwelveCoordinates
public import LinePackings.Certificates.Cases.Order12.NearData
public import LinePackings.Certificates.Cases.FrameBounds
import Mathlib.Tactic.FinCases

/-! # The twelve-line certificate boxes enclose the actual framed construction

Only three square roots need bounds. All 36 rational coordinate comparisons
are then checked at once. The three zero coordinates and the initial one of
the triangular frame are exact.
-/

@[expose] public section
namespace LinePackings.Certificates
namespace TwelveFrame
open RationalBounds

private abbrev Box := ℚ × ℚ
private def point (v : ℤ) : Box := (v, v)
private def plus (I J : Box) : Box := (I.1 + J.1, I.2 + J.2)
private def minus (I J : Box) : Box := (I.1 - J.2, I.2 - J.1)
private def times (I J : Box) : Box :=
  (min (min (I.1*J.1) (I.1*J.2)) (min (I.2*J.1) (I.2*J.2)),
   max (max (I.1*J.1) (I.1*J.2)) (max (I.2*J.1) (I.2*J.2)))
private def divide (I J : Box) : Box := times I (1/J.2, 1/J.1)
private theorem point_mem (v : ℤ) : Mem (point v) (v : ℝ) := by simp [point, Mem]
private theorem plus_mem {I J : Box} {x y : ℝ} (hx : Mem I x) (hy : Mem J y) :
    Mem (plus I J) (x+y) := add hx hy le_rfl le_rfl
private theorem minus_mem {I J : Box} {x y : ℝ} (hx : Mem I x) (hy : Mem J y) :
    Mem (minus I J) (x-y) := sub hx hy le_rfl le_rfl
private theorem times_mem {I J : Box} {x y : ℝ} (hx : Mem I x) (hy : Mem J y) :
    Mem (times I J) (x*y) := mul hx hy le_rfl le_rfl
private theorem divide_mem {I J : Box} {x y : ℝ} (hx : Mem I x) (hy : Mem J y) (hp : 0 < J.1) :
    Mem (divide I J) (x/y) := by
  rw [show x / y = x * (1 / y) by ring]
  exact times_mem hx (inv_pos hy hp le_rfl le_rfl)

private def decimal (z digits : ℕ) : Box := (z / 10^digits, (z+1) / 10^digits)
private def sqrtTwoBox := decimal 14142135623730950488016887242096980785696718753769480731 55
private def rootRadiusBox := decimal 279793265193181340406308107886399752934704512773 47
private def sideBox := decimal 261312592975275305571328634685437430716752237669 47
private def aBox := plus (point 1) sqrtTwoBox
private def sideSquareBox := plus (times aBox aBox) (point 1)
private def radiusBox := plus (times aBox aBox) (point 2)

private theorem sqrtTwo_mem : Mem sqrtTwoBox (Real.sqrt 2) :=
  RationalBounds.sqrt (I := point 2) ⟨by norm_num [point], by norm_num [point]⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem a_mem : Mem aBox a := by
  exact plus_mem (by simpa using point_mem 1) sqrtTwo_mem
private theorem sideSquare_mem : Mem sideSquareBox (a^2 + 1) := by
  rw [sq]
  exact plus_mem (times_mem a_mem a_mem) (by simpa using point_mem 1)
private theorem radius_mem : Mem radiusBox squareRadius := by
  rw [squareRadius, sq]
  exact plus_mem (times_mem a_mem a_mem) (by simpa using point_mem 2)
private theorem rootRadius_mem : Mem rootRadiusBox TwelveStress.radius :=
  RationalBounds.sqrt radius_mem (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
private theorem side_mem : Mem sideBox side :=
  RationalBounds.sqrt sideSquare_mem (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def rawBox (i : Fin 12) (k : Fin 3) : Box :=
  times (point (flip i)) (plus (point (TwelveIsolationData.points0 (order i) k))
    (times (point (TwelveIsolationData.points1 (order i) k)) sqrtTwoBox))

private theorem raw_mem (i : Fin 12) (k : Fin 3) : Mem (rawBox i k) (raw i k) :=
  times_mem (point_mem _) (plus_mem (point_mem _) (times_mem (point_mem _) sqrtTwo_mem))

private def coordinateBoxes (i : Fin 12) : Fin 3 → Box :=
  let p := rawBox i 0
  let q := rawBox i 1
  let s := rawBox i 2
  let b := minus (times aBox p) q
  ![divide (minus b s) radiusBox,
    divide (plus b (times sideSquareBox s)) (times radiusBox sideBox),
    divide (plus p (times aBox q)) (times rootRadiusBox sideBox)]

private theorem coord_mem (i : Fin 12) (k : Fin 3) : Mem (coordinateBoxes i k) (twelveFrame i k) := by
  have h := minus_mem (times_mem a_mem (raw_mem i 0)) (raw_mem i 1)
  fin_cases k
  · exact divide_mem (minus_mem h (raw_mem i 2)) radius_mem (by decide +kernel)
  · exact divide_mem (plus_mem h (times_mem sideSquare_mem (raw_mem i 2)))
      (times_mem radius_mem side_mem) (by decide +kernel)
  · exact divide_mem (plus_mem (raw_mem i 0) (times_mem a_mem (raw_mem i 1)))
      (times_mem rootRadius_mem side_mem) (by decide +kernel)

private theorem raw_zero : raw 0 = vector3 a (-1) (-1) := by
  ext k
  fin_cases k <;>
    norm_num [raw, order, flip, TwelveStress.raw, TwelveIsolationData.points0,
      TwelveIsolationData.points1, a, vector3, PiLp.smul_apply]

private theorem raw_one : raw 1 = vector3 a (-1) 1 := by
  ext k
  fin_cases k <;>
    norm_num [raw, order, flip, TwelveStress.raw, TwelveIsolationData.points0,
      TwelveIsolationData.points1, a, vector3, PiLp.smul_apply]

private theorem frame_zero : twelveFrame 0 = vector3 1 0 0 := by
  change inFrame (raw 0) = _
  rw [raw_zero]
  ext k
  fin_cases k
  · change (a*a - (-1) - (-1)) / (a^2+2) = 1
    rw [div_eq_one_iff_eq (by positivity)]
    ring
  · change (a*a - (-1) + (a^2+1)*(-1)) / _ = 0
    rw [show a*a - (-1) + (a^2+1)*(-1) = 0 by ring, zero_div]
  · change (a + a * (-1)) / _ = 0
    rw [show a+a*(-1) = 0 by ring, zero_div]

private theorem frame_one_last : twelveFrame 1 2 = 0 := by
  change inFrame (raw 1) 2 = _
  rw [raw_one]
  change (a + a * (-1)) / _ = 0
  rw [show a+a*(-1) = 0 by ring, zero_div]

private def referenceBox (i : Fin 12) (k : Fin 3) : ℚ × ℚ :=
  if i = 0 then point (if k = 0 then 1 else 0)
  else if i = 1 ∧ k = 2 then point 0 else coordinateBoxes i k

private theorem referenceBox_mem (i : Fin 12) (k : Fin 3) :
    Mem (referenceBox i k) (twelveFrame i k) := by
  by_cases hz : i = 0
  · subst i
    rw [frame_zero]
    fin_cases k <;> norm_num [referenceBox, point, Mem, vector3]
  · by_cases h : i = 1 ∧ k = 2
    · rcases h with ⟨rfl,rfl⟩
      rw [frame_one_last]
      norm_num [referenceBox, point, Mem]
    · rw [referenceBox, ite_eq_right hz, ite_eq_right h]
      exact coord_mem i k

/-- The second and third frame pivots are separated from the permitted error. -/
theorem pivots : (1/3001 : ℝ) < twelveFrame 1 1 ∧ (1/3001 : ℝ) < twelveFrame 2 2 := by
  have lower (i : Fin 12) (k : Fin 3) (hl : (1/3001 : ℚ) < (referenceBox i k).1) :
      (1/3001 : ℝ) < twelveFrame i k := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hl
    push_cast at h
    exact h.trans_le (referenceBox_mem i k).1
  exact ⟨lower 1 1 (by decide +kernel), lower 2 2 (by decide +kernel)⟩

end TwelveFrame

open LinePackings.Certificates.Map in
theorem nearEnc_twelveFrame : NearEnc nd12 (frameCoords twelveFrame) :=
  nearEnc_of_frame_bounds (nd := nd12) (N := 12) rfl twelveFrame TwelveFrame.referenceBox TwelveFrame.referenceBox_mem
    (by decide +kernel)

end LinePackings.Certificates
