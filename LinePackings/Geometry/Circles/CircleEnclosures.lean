module

public import LinePackings.Geometry.Circles.TwoCircleReconstruction
public import LinePackings.Geometry.Circles.CircleSeedCoordinates
public import LinePackings.Arithmetic.DyadicRoots
import Mathlib.Tactic.FinCases

/-! # Interval soundness for both branches of a circle intersection -/

@[expose] public section

namespace LinePackings.CircleEnclosures

open RationalBounds
open scoped Matrix

abbrev VectorBox := Fin 3 → Interval

def VectorBox.Mem (box : VectorBox) (v : Space 3) : Prop :=
  ∀ i, RationalBounds.Mem (box i) (v i)

def scalar (x : ℚ) : Interval := (x,x)

def divInterval (x y : Interval) : Interval := mulInterval x (reciprocalInterval y)

theorem mem_divInterval {X Y : Interval} {x y : ℝ} (hx : Mem X x) (hy : Mem Y y) (hpos : 0 < Y.1) :
    Mem (divInterval X Y) (x/y) := by
  simpa only [divInterval,div_eq_mul_inv,one_mul] using mem_mulInterval hx (mem_reciprocalInterval hy hpos)

def scaleBox (s : Interval) (v : VectorBox) : VectorBox := fun i => mulInterval s (v i)

def addBox (v w : VectorBox) : VectorBox := fun i => addInterval (v i) (w i)

def dotBox (v w : VectorBox) : Interval := addInterval
  (addInterval (mulInterval (v 0) (w 0)) (mulInterval (v 1) (w 1))) (mulInterval (v 2) (w 2))

def crossBox (v w : VectorBox) : VectorBox :=
  ![subInterval (mulInterval (v 1) (w 2)) (mulInterval (v 2) (w 1)),
    subInterval (mulInterval (v 2) (w 0)) (mulInterval (v 0) (w 2)),
    subInterval (mulInterval (v 0) (w 1)) (mulInterval (v 1) (w 0))]

theorem mem_scaleBox {S : Interval} {s : ℝ} {V : VectorBox} {v : Space 3}
    (hs : Mem S s) (hv : V.Mem v) : (scaleBox S V).Mem (s • v) :=
  fun i => mem_mulInterval hs (hv i)

theorem mem_addBox {V W : VectorBox} {v w : Space 3}
    (hv : V.Mem v) (hw : W.Mem w) : (addBox V W).Mem (v+w) :=
  fun i => mem_addInterval (hv i) (hw i)

theorem mem_dotBox {V W : VectorBox} {v w : Space 3}
    (hv : V.Mem v) (hw : W.Mem w) : Mem (dotBox V W) (inner ℝ v w) := by
  rw [← vector3_coordinates v,inner_vector3_left]
  exact mem_addInterval (mem_addInterval (mem_mulInterval (hv 0) (hw 0))
    (mem_mulInterval (hv 1) (hw 1))) (mem_mulInterval (hv 2) (hw 2))

theorem mem_crossBox {V W : VectorBox} {v w : Space 3}
    (hv : V.Mem v) (hw : W.Mem w) : (crossBox V W).Mem (spaceCross v w) := by
  intro i
  fin_cases i
  · exact mem_subInterval (mem_mulInterval (hv 1) (hw 2)) (mem_mulInterval (hv 2) (hw 1))
  · exact mem_subInterval (mem_mulInterval (hv 2) (hw 0)) (mem_mulInterval (hv 0) (hw 2))
  · exact mem_subInterval (mem_mulInterval (hv 0) (hw 1)) (mem_mulInterval (hv 1) (hw 0))

def parentDenominator (G : Interval) : Interval := subInterval (scalar 1) (squareInterval G)

def intersectionRadicand (P Q G : Interval) : Interval :=
  let D := parentDenominator G
  let h := subInterval Q (mulInterval G P)
  divInterval (subInterval (subInterval (scalar 1) (squareInterval P)) (divInterval (squareInterval h) D)) D

def intersectionBox (Y Z : VectorBox) (P Q G : Interval) (negative : Bool) : VectorBox :=
  let D := parentDenominator G
  let A := divInterval (subInterval P (mulInterval G Q)) D
  let B := divInterval (subInterval Q (mulInterval G P)) D
  let H := rootInterval (intersectionRadicand P Q G)
  addBox (addBox (scaleBox A Y) (scaleBox B Z))
    (scaleBox (if negative then negInterval H else H) (crossBox Y Z))

theorem exists_mem_intersectionBox {X Y Z : Space 3} {yb zb : VectorBox} {P Q G : Interval}
    (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1) (hg : |inner ℝ Y Z| < 1)
    (hybox : yb.Mem Y) (hzbox : zb.Mem Z) (hp : Mem P (inner ℝ X Y))
    (hq : Mem Q (inner ℝ X Z)) (hgg : Mem G (inner ℝ Y Z))
    (hden : 0 < (parentDenominator G).1) :
    0 ≤ (intersectionRadicand P Q G).2 ∧
    ∃ negative : Bool, (intersectionBox yb zb P Q G negative).Mem X ∧
      (if negative then tripleDet X Y Z ≤ 0 else 0 ≤ tripleDet X Y Z) := by
  let g := inner ℝ Y Z
  let p := inner ℝ X Y
  let q := inner ℝ X Z
  let d := 1-g^2
  let r := 1-p^2-((q-g*p)/Real.sqrt d)^2
  have hd : Mem (parentDenominator G) d := by
    simpa only [parentDenominator,scalar,d,Rat.cast_one] using mem_subInterval (exact_mem 1) (mem_squareInterval hgg)
  have hdpos : 0 < d := (Rat.cast_pos.mpr hden).trans_le hd.1
  obtain ⟨hr,s,hformula,hsign⟩ := exists_eq_two_circle_reconstruction hx hy hz hg
  change 0 ≤ r at hr
  change X = ((p-g*q)/d) • Y + ((q-g*p)/d) • Z +
    (if s then -Real.sqrt (r/d) else Real.sqrt (r/d)) • spaceCross Y Z at hformula
  have ha := mem_divInterval (mem_subInterval hp (mem_mulInterval hgg hq)) hd hden
  have hb := mem_divInterval (mem_subInterval hq (mem_mulInterval hgg hp)) hd hden
  have hi : Mem (intersectionRadicand P Q G) (r/d) := by
    dsimp only [r]
    rw [div_pow,Real.sq_sqrt hdpos.le]
    simpa only [intersectionRadicand,scalar,Rat.cast_one] using
      mem_divInterval (mem_subInterval (mem_subInterval (exact_mem 1) (mem_squareInterval hp))
        (mem_divInterval (mem_squareInterval (mem_subInterval hq (mem_mulInterval hgg hp))) hd hden)) hd hden
  have hroot := mem_rootInterval hi (div_nonneg hr hdpos.le)
  have hscale : Mem (if s then negInterval (rootInterval (intersectionRadicand P Q G))
      else rootInterval (intersectionRadicand P Q G))
      (if s then -Real.sqrt (r/d) else Real.sqrt (r/d)) := by
    cases s
    · exact hroot
    · exact mem_negInterval hroot
  refine ⟨Rat.cast_nonneg.mp ((div_nonneg hr hdpos.le).trans hi.2),s,?_,hsign⟩
  rw [hformula]
  exact mem_addBox (mem_addBox (mem_scaleBox ha hybox) (mem_scaleBox hb hzbox))
    (mem_scaleBox hscale (mem_crossBox hybox hzbox))

end LinePackings.CircleEnclosures
