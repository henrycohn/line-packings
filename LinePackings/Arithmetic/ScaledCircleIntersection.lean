module

public import LinePackings.Arithmetic.ScaledCircleSeed
import Mathlib.Tactic.FinCases

/-! # Fixed-point enclosures for both circle intersection signs -/

@[expose] public section

namespace LinePackings.ScaledCircleIntersection

open ScaledIntervals
open ScaledGramReplay (quotient)

abbrev VectorBox := Fin 3 → Bounds

def VectorBox.decode (v : VectorBox) : CircleEnclosures.VectorBox :=
  fun i => interval (v i)

def scaleBox (scale : Bounds) (v : VectorBox) : VectorBox := fun i => mul scale (v i)

def addBox (v w : VectorBox) : VectorBox := fun i => add (v i) (w i)

def crossBox (v w : VectorBox) : VectorBox :=
  ![sub (mul (v 1) (w 2)) (mul (v 2) (w 1)),
    sub (mul (v 2) (w 0)) (mul (v 0) (w 2)),
    sub (mul (v 0) (w 1)) (mul (v 1) (w 0))]

private theorem decode_scaleBox (s : Bounds) (v : VectorBox) :
    (scaleBox s v).decode = CircleEnclosures.scaleBox (interval s) v.decode :=
  funext fun _ => interval_mul _ _

private theorem decode_addBox (v w : VectorBox) :
    (addBox v w).decode = CircleEnclosures.addBox v.decode w.decode :=
  funext fun _ => interval_add _ _

private theorem decode_crossBox (v w : VectorBox) :
    (crossBox v w).decode = CircleEnclosures.crossBox v.decode w.decode := by
  funext i
  fin_cases i <;> simp [crossBox, VectorBox.decode, CircleEnclosures.crossBox, interval_sub,
    interval_mul]

/-- Enclose one branch using a positive, ordered denominator and a
nonempty square-root domain. A failed guard yields no enclosure. -/
def intersectionBox (y z : VectorBox) (p q g : Bounds) (negative : Bool) : Option VectorBox := do
  let d := sub (point 1) (square g)
  if 0 < d.1 ∧ d.1 ≤ d.2 then
    let a := quotient (sub p (mul g q)) d
    let b := quotient (sub q (mul g p)) d
    let h ← root (quotient (sub (sub (point 1) (square p))
      (quotient (square (sub q (mul g p))) d)) d)
    return addBox (addBox (scaleBox a y) (scaleBox b z))
      (scaleBox (if negative then neg h else h) (crossBox y z))
  else none

/-- A checked branch decodes to the rational intersection box exactly. -/
theorem decode_intersectionBox {y z result : VectorBox} {p q g : Bounds} {negative : Bool}
    (h : intersectionBox y z p q g negative = some result) :
    0 < (CircleEnclosures.parentDenominator (interval g)).1 ∧
      result.decode = CircleEnclosures.intersectionBox y.decode z.decode
          (interval p) (interval q) (interval g) negative := by
  let d := sub (point 1) (square g)
  have hden : interval d = CircleEnclosures.parentDenominator (interval g) := by
    simp only [d, interval_sub, interval_point, Int.cast_one, interval_square,
      CircleEnclosures.parentDenominator, CircleEnclosures.scalar]
  unfold intersectionBox at h
  dsimp only at h
  split at h
  next hd =>
    obtain ⟨height, hr, hresult⟩ := Option.bind_eq_some_iff.mp h
    have hrad : interval height = RationalBounds.rootInterval
        (CircleEnclosures.intersectionRadicand (interval p) (interval q) (interval g)) := by
      rw [interval_root hr]
      change RationalBounds.rootInterval (interval (quotient (sub (sub (point 1) (square p))
        (quotient (square (sub q (mul g p))) d)) d)) = _
      simp only [CircleEnclosures.intersectionRadicand, ScaledCircleSeed.interval_quotient,
        interval_sub, interval_point, Int.cast_one, interval_square, interval_mul, hden,
        CircleEnclosures.scalar]
    refine ⟨?_, ?_⟩
    · rw [← hden]
      have hpos : value 0 < value d.1 := value_lt.mpr hd.1
      simpa only [interval, value_zero] using hpos
    · obtain rfl := Option.some.inj hresult
      change (addBox (addBox (scaleBox (quotient (sub p (mul g q)) d) y)
        (scaleBox (quotient (sub q (mul g p)) d) z))
        (scaleBox (if negative then neg height else height) (crossBox y z))).decode = _
      cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true,
        decode_addBox, decode_scaleBox, decode_crossBox, ScaledCircleSeed.interval_quotient,
        interval_sub, interval_mul, interval_neg, hden, hrad, CircleEnclosures.intersectionBox]
  next => contradiction

/-- The same determinant orientation can be used with either checked
fixed-point branch as with the reference enclosures. -/
theorem exists_mem_intersectionBox {X Y Z : Space 3} {yb zb positive negative : VectorBox}
    {p q g : Bounds} (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1)
    (hg : |inner ℝ Y Z| < 1) (hY : yb.decode.Mem Y) (hZ : zb.decode.Mem Z)
    (hP : RationalBounds.Mem (interval p) (inner ℝ X Y))
    (hQ : RationalBounds.Mem (interval q) (inner ℝ X Z))
    (hG : RationalBounds.Mem (interval g) (inner ℝ Y Z))
    (hp : intersectionBox yb zb p q g false = some positive)
    (hn : intersectionBox yb zb p q g true = some negative) :
    ∃ s : Bool, (if s then negative else positive).decode.Mem X ∧
      (if s then tripleDet X Y Z ≤ 0 else 0 ≤ tripleDet X Y Z) := by
  obtain ⟨hden, hpositive⟩ := decode_intersectionBox hp
  have hnegative := (decode_intersectionBox hn).2
  obtain ⟨_, sign, hbox, horientation⟩ :=
    CircleEnclosures.exists_mem_intersectionBox hx hy hz hg hY hZ hP hQ hG hden
  refine ⟨sign, ?_, horientation⟩
  cases sign <;> simpa only [Bool.false_eq_true, ite_false, ite_true, hpositive, hnegative] using hbox

end LinePackings.ScaledCircleIntersection
