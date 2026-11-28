module

public import LinePackings.Arithmetic.RationalLinearCertificates
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The nine literal eight-line rational angle systems and certificates

All original rows, column
order, bounds, strictness flags and indexed positive multipliers are
retained. These data do not assert that a packing satisfies the rows.
-/

@[expose] public section

namespace LinePackings

open RationalLinearCertificate

/-- Source case `8 bcd,ade,aefg,aFGb,bhfc,cehD,cDH,eGf`; all 67 rows in their original order. -/
def eightAngleCase0 : (S : System) × Certificate S :=
  ⟨{
      variableCount := 16
      constraints := 67
      coefficient := ![
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 0: triangle angle lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 1: triangle angle upper bound
        ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 2: face1: angle >= alpha
        ![-2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 3: face1: angle <= 2 alpha
        ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 4: face1: angle >= alpha
        ![-2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 5: face1: angle <= 2 alpha
        ![3, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 6: face1: p+q >= 3 alpha
        ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 7: face1: p+q <= 2 pi
        ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 8: face2: angle >= alpha
        ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 9: face2: convex angle <= pi
        ![1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 10: face2: angle >= alpha
        ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 11: face2: convex angle <= pi
        ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 12: face2: angle >= alpha
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 13: face2: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 14: face2: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 15: face2: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 16: face2: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 17: face2: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 18: face2: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 19: face2: convex angle <= pi
        ![0, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0], -- 20: face2: nonnegative area
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], -- 21: face3: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], -- 22: face3: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], -- 23: face3: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], -- 24: face3: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], -- 25: face3: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], -- 26: face3: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], -- 27: face3: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], -- 28: face3: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], -- 29: face3: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], -- 30: face3: convex angle <= pi
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, 0, 0], -- 31: face3: nonnegative area
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0], -- 32: face5: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], -- 33: face5: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -- 34: face5: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], -- 35: face5: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -- 36: face5: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], -- 37: face5: p+q <= 2 pi
        ![1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 38: vertex0: sum <= 2 pi
        ![-1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 39: vertex0: sum >= 2 pi
        ![1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], -- 40: vertex1: sum <= 2 pi
        ![-1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], -- 41: vertex1: sum >= 2 pi
        ![1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], -- 42: vertex2: sum <= 2 pi
        ![-1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0], -- 43: vertex2: sum >= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0], -- 44: vertex3: sum <= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, -1, 0], -- 45: vertex3: sum >= 2 pi
        ![2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], -- 46: vertex4: sum <= 2 pi
        ![-2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], -- 47: vertex4: sum >= 2 pi
        ![2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], -- 48: vertex5: sum <= 2 pi
        ![-2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1], -- 49: vertex5: sum >= 2 pi
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], -- 50: vertex6: sum <= 2 pi
        ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1], -- 51: vertex6: sum >= 2 pi
        ![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], -- 52: vertex7: sum <= 2 pi
        ![-1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0], -- 53: vertex7: sum >= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 54: verified alpha lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 55: verified alpha upper bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 56: face0: disjoint cap area bound
        ![(-42148/5555), 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 57: face1: polygon area upper bound
        ![0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 58: face1: disjoint cap area bound
        ![(-173064/5555), 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], -- 59: face2: polygon area upper bound
        ![0, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0], -- 60: face2: disjoint cap area bound
        ![(-16945/1111), 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0], -- 61: face3: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, 0, 0], -- 62: face3: disjoint cap area bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 63: face4: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], -- 64: face5: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2], -- 65: face5: disjoint cap area bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] -- 66: face6: disjoint cap area bound
      ]
      bound := ![(-1/3), (2/5), 0, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, -4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, -3, 0, 0, 0, 0, 0, 2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, (-371419/1000000), (188487/500000), (-1101769/1000000), (-754980123/1388750000), (-1101769/500000), (-18699356403/2777500000), (-1101769/250000), (-240251189/111100000), (-3305307/1000000), (-1101769/1000000), (-754980123/1388750000), (-1101769/500000), (-1101769/1000000)]
      strict := ![true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] },
    { size := 6
      row := ![⟨9, by decide⟩, ⟨22, by decide⟩, ⟨39, by decide⟩, ⟨41, by decide⟩, ⟨55, by decide⟩, ⟨57, by decide⟩]
      weight := ![11110, 11110, 11110, 11110, 64368, 5555] }⟩

/-- Source case `8 bcd,ade,afg,aFGb,bGh,chD,cDEH,eGf`; all 68 rows in their original order. -/
def eightAngleCase1 : (S : System) × Certificate S :=
  ⟨{
      variableCount := 17
      constraints := 68
      coefficient := ![
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 0: triangle angle lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 1: triangle angle upper bound
        ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 2: face1: angle >= alpha
        ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 3: face1: convex angle <= pi
        ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 4: face1: angle >= alpha
        ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 5: face1: convex angle <= pi
        ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 6: face1: angle >= alpha
        ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 7: face1: convex angle <= pi
        ![1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 8: face1: angle >= alpha
        ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 9: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 10: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 11: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 12: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 13: face1: convex angle <= pi
        ![0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 14: face1: nonnegative area
        ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 15: face2: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 16: face2: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 17: face2: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 18: face2: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 19: face2: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 20: face2: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], -- 21: face2: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], -- 22: face2: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], -- 23: face2: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], -- 24: face2: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], -- 25: face2: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], -- 26: face2: convex angle <= pi
        ![0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0], -- 27: face2: nonnegative area
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], -- 28: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], -- 29: face3: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], -- 30: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], -- 31: face3: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0], -- 32: face3: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], -- 33: face3: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0], -- 34: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], -- 35: face4: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -- 36: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], -- 37: face4: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -- 38: face4: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], -- 39: face4: p+q <= 2 pi
        ![1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 40: vertex0: sum <= 2 pi
        ![-1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 41: vertex0: sum >= 2 pi
        ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], -- 42: vertex1: sum <= 2 pi
        ![-1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], -- 43: vertex1: sum >= 2 pi
        ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], -- 44: vertex2: sum <= 2 pi
        ![0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0], -- 45: vertex2: sum >= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0], -- 46: vertex3: sum <= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0], -- 47: vertex3: sum >= 2 pi
        ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], -- 48: vertex4: sum <= 2 pi
        ![-1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], -- 49: vertex4: sum >= 2 pi
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], -- 50: vertex5: sum <= 2 pi
        ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1], -- 51: vertex5: sum >= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1], -- 52: vertex6: sum <= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1], -- 53: vertex6: sum >= 2 pi
        ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], -- 54: vertex7: sum <= 2 pi
        ![-1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], -- 55: vertex7: sum >= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 56: verified alpha lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 57: verified alpha upper bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 58: face0: disjoint cap area bound
        ![(-173064/5555), 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 59: face1: polygon area upper bound
        ![0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 60: face1: disjoint cap area bound
        ![(-173064/5555), 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], -- 61: face2: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0], -- 62: face2: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0], -- 63: face3: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0], -- 64: face3: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], -- 65: face4: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2], -- 66: face4: disjoint cap area bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] -- 67: face5: disjoint cap area bound
      ]
      bound := ![(-1/3), (2/5), 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, -4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, -4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, (-371419/1000000), (188487/500000), (-1101769/1000000), (-18699356403/2777500000), (-1101769/250000), (-18699356403/2777500000), (-1101769/250000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-1101769/1000000)]
      strict := ![true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] },
    { size := 6
      row := ![⟨5, by decide⟩, ⟨7, by decide⟩, ⟨43, by decide⟩, ⟨49, by decide⟩, ⟨57, by decide⟩, ⟨63, by decide⟩]
      weight := ![11110, 11110, 11110, 11110, 64368, 5555] }⟩

/-- Source case `8 bcd,adef,aEFg,ageb,bdhC,bCH,chd,egF`; all 69 rows in their original order. -/
def eightAngleCase2 : (S : System) × Certificate S :=
  ⟨{
      variableCount := 15
      constraints := 69
      coefficient := ![
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 0: triangle angle lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 1: triangle angle upper bound
        ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 2: face1: angle >= alpha
        ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 3: face1: convex angle <= pi
        ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 4: face1: angle >= alpha
        ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 5: face1: convex angle <= pi
        ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 6: face1: angle >= alpha
        ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 7: face1: convex angle <= pi
        ![1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 8: face1: angle >= alpha
        ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 9: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 10: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 11: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 12: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 13: face1: convex angle <= pi
        ![0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 14: face1: nonnegative area
        ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 15: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 16: face2: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], -- 17: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], -- 18: face2: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0], -- 19: face2: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], -- 20: face2: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], -- 21: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], -- 22: face4: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], -- 23: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], -- 24: face4: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0], -- 25: face4: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], -- 26: face4: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], -- 27: face5: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], -- 28: face5: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], -- 29: face5: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], -- 30: face5: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0], -- 31: face5: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], -- 32: face5: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0], -- 33: face6: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], -- 34: face6: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -- 35: face6: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], -- 36: face6: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -- 37: face6: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], -- 38: face6: p+q <= 2 pi
        ![1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 39: vertex0: sum <= 2 pi
        ![-1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 40: vertex0: sum >= 2 pi
        ![2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], -- 41: vertex1: sum <= 2 pi
        ![-2, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], -- 42: vertex1: sum >= 2 pi
        ![0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0], -- 43: vertex2: sum <= 2 pi
        ![0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, 0], -- 44: vertex2: sum >= 2 pi
        ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], -- 45: vertex3: sum <= 2 pi
        ![-2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0], -- 46: vertex3: sum >= 2 pi
        ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1], -- 47: vertex4: sum <= 2 pi
        ![-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, -1], -- 48: vertex4: sum >= 2 pi
        ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], -- 49: vertex5: sum <= 2 pi
        ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0], -- 50: vertex5: sum >= 2 pi
        ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1], -- 51: vertex6: sum <= 2 pi
        ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, -1], -- 52: vertex6: sum >= 2 pi
        ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], -- 53: vertex7: sum <= 2 pi
        ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0], -- 54: vertex7: sum >= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 55: verified alpha lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 56: verified alpha upper bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 57: face0: disjoint cap area bound
        ![(-173064/5555), 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 58: face1: polygon area upper bound
        ![0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 59: face1: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0], -- 60: face2: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0], -- 61: face2: disjoint cap area bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 62: face3: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0], -- 63: face4: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0], -- 64: face4: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0], -- 65: face5: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0], -- 66: face5: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], -- 67: face6: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2] -- 68: face6: disjoint cap area bound
      ]
      bound := ![(-1/3), (2/5), 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, -4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, (-371419/1000000), (188487/500000), (-1101769/1000000), (-18699356403/2777500000), (-1101769/250000), (-754980123/1388750000), (-1101769/500000), (-1101769/1000000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000)]
      strict := ![true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] },
    { size := 6
      row := ![⟨30, by decide⟩, ⟨46, by decide⟩, ⟨52, by decide⟩, ⟨56, by decide⟩, ⟨60, by decide⟩, ⟨67, by decide⟩]
      weight := ![11110, 11110, 11110, 128736, 5555, 5555] }⟩

/-- Source case `8 bcd,adef,aEFg,aghb,bhC,bCG,cFhd,dge`; all 64 rows in their original order. -/
def eightAngleCase3 : (S : System) × Certificate S :=
  ⟨{
      variableCount := 14
      constraints := 64
      coefficient := ![
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 0: triangle angle lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 1: triangle angle upper bound
        ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 2: face1: angle >= alpha
        ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 3: face1: convex angle <= pi
        ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 4: face1: angle >= alpha
        ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 5: face1: convex angle <= pi
        ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 6: face1: angle >= alpha
        ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 7: face1: convex angle <= pi
        ![1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 8: face1: angle >= alpha
        ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 9: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 10: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 11: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 12: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 13: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], -- 14: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], -- 15: face1: convex angle <= pi
        ![0, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0], -- 16: face1: nonnegative area
        ![1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], -- 17: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], -- 18: face2: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], -- 19: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], -- 20: face2: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0], -- 21: face2: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], -- 22: face2: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], -- 23: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], -- 24: face3: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], -- 25: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], -- 26: face3: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0], -- 27: face3: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], -- 28: face3: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0], -- 29: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], -- 30: face4: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -- 31: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], -- 32: face4: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -- 33: face4: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], -- 34: face4: p+q <= 2 pi
        ![1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], -- 35: vertex0: sum <= 2 pi
        ![-1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], -- 36: vertex0: sum >= 2 pi
        ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], -- 37: vertex1: sum <= 2 pi
        ![-1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0], -- 38: vertex1: sum >= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0], -- 39: vertex2: sum <= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0], -- 40: vertex2: sum >= 2 pi
        ![2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], -- 41: vertex3: sum <= 2 pi
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0], -- 42: vertex3: sum >= 2 pi
        ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1], -- 43: vertex4: sum <= 2 pi
        ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, -1], -- 44: vertex4: sum >= 2 pi
        ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], -- 45: vertex5: sum <= 2 pi
        ![-1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -- 46: vertex5: sum >= 2 pi
        ![2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], -- 47: vertex6: sum <= 2 pi
        ![-2, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0], -- 48: vertex6: sum >= 2 pi
        ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], -- 49: vertex7: sum <= 2 pi
        ![-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0], -- 50: vertex7: sum >= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 51: verified alpha lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 52: verified alpha upper bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 53: face0: disjoint cap area bound
        ![(-270137/1556), 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], -- 54: face1: polygon area upper bound
        ![0, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0], -- 55: face1: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0], -- 56: face2: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0], -- 57: face2: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0], -- 58: face3: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0], -- 59: face3: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], -- 60: face4: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2], -- 61: face4: disjoint cap area bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 62: face5: disjoint cap area bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] -- 63: face6: disjoint cap area bound
      ]
      bound := ![(-1/3), (2/5), 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, -5, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, (-371419/1000000), (188487/500000), (-1101769/1000000), (-90282680747/1556000000), (-1101769/200000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-1101769/1000000), (-1101769/1000000)]
      strict := ![true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] },
    { size := 8
      row := ![⟨3, by decide⟩, ⟨11, by decide⟩, ⟨36, by decide⟩, ⟨42, by decide⟩, ⟨50, by decide⟩, ⟨52, by decide⟩, ⟨56, by decide⟩, ⟨58, by decide⟩]
      weight := ![11110, 11110, 11110, 11110, 11110, 128736, 5555, 5555] }⟩

/-- Source case `8 bcd,adef,aEFg,aghb,bhCf,beCG,cFhd,dge`; all 58 rows in their original order. -/
def eightAngleCase4 : (S : System) × Certificate S :=
  ⟨{
      variableCount := 12
      constraints := 58
      coefficient := ![
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 0: triangle angle lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 1: triangle angle upper bound
        ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 2: face1: angle >= alpha
        ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 3: face1: convex angle <= pi
        ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 4: face1: angle >= alpha
        ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 5: face1: convex angle <= pi
        ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 6: face1: angle >= alpha
        ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 7: face1: convex angle <= pi
        ![1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 8: face1: angle >= alpha
        ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 9: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], -- 10: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], -- 11: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], -- 12: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], -- 13: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], -- 14: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], -- 15: face1: convex angle <= pi
        ![0, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0], -- 16: face1: nonnegative area
        ![1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], -- 17: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], -- 18: face2: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], -- 19: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], -- 20: face2: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0], -- 21: face2: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], -- 22: face2: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0], -- 23: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], -- 24: face3: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -- 25: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], -- 26: face3: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -- 27: face3: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], -- 28: face3: p+q <= 2 pi
        ![1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], -- 29: vertex0: sum <= 2 pi
        ![-1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], -- 30: vertex0: sum >= 2 pi
        ![2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], -- 31: vertex1: sum <= 2 pi
        ![-2, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0], -- 32: vertex1: sum >= 2 pi
        ![2, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], -- 33: vertex2: sum <= 2 pi
        ![-2, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0], -- 34: vertex2: sum >= 2 pi
        ![2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], -- 35: vertex3: sum <= 2 pi
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1], -- 36: vertex3: sum >= 2 pi
        ![2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], -- 37: vertex4: sum <= 2 pi
        ![-2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1], -- 38: vertex4: sum >= 2 pi
        ![3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 39: vertex5: sum <= 2 pi
        ![-3, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 40: vertex5: sum >= 2 pi
        ![2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], -- 41: vertex6: sum <= 2 pi
        ![-2, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0], -- 42: vertex6: sum >= 2 pi
        ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], -- 43: vertex7: sum <= 2 pi
        ![-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0], -- 44: vertex7: sum >= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 45: verified alpha lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 46: verified alpha upper bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 47: face0: disjoint cap area bound
        ![(-270137/1556), 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], -- 48: face1: polygon area upper bound
        ![0, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0], -- 49: face1: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0], -- 50: face2: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0], -- 51: face2: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], -- 52: face3: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2], -- 53: face3: disjoint cap area bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 54: face4: disjoint cap area bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 55: face5: disjoint cap area bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 56: face6: disjoint cap area bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] -- 57: face7: disjoint cap area bound
      ]
      bound := ![(-1/3), (2/5), 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, -5, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, (-371419/1000000), (188487/500000), (-1101769/1000000), (-90282680747/1556000000), (-1101769/200000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-1101769/1000000), (-1101769/1000000), (-1101769/1000000), (-1101769/1000000)]
      strict := ![true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] },
    { size := 8
      row := ![⟨3, by decide⟩, ⟨11, by decide⟩, ⟨30, by decide⟩, ⟨36, by decide⟩, ⟨44, by decide⟩, ⟨46, by decide⟩, ⟨50, by decide⟩, ⟨52, by decide⟩]
      weight := ![11110, 11110, 11110, 11110, 11110, 128736, 5555, 5555] }⟩

/-- Source case `8 bcd,adef,aEg,aghb,bhCG,bGH,cEFd,dFe`; all 69 rows in their original order. -/
def eightAngleCase5 : (S : System) × Certificate S :=
  ⟨{
      variableCount := 15
      constraints := 69
      coefficient := ![
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 0: triangle angle lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 1: triangle angle upper bound
        ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 2: face1: angle >= alpha
        ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 3: face1: convex angle <= pi
        ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 4: face1: angle >= alpha
        ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 5: face1: convex angle <= pi
        ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 6: face1: angle >= alpha
        ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 7: face1: convex angle <= pi
        ![1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 8: face1: angle >= alpha
        ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 9: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 10: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 11: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 12: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 13: face1: convex angle <= pi
        ![0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 14: face1: nonnegative area
        ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 15: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 16: face2: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], -- 17: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], -- 18: face2: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0], -- 19: face2: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], -- 20: face2: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], -- 21: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], -- 22: face3: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], -- 23: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], -- 24: face3: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0], -- 25: face3: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], -- 26: face3: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], -- 27: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], -- 28: face4: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], -- 29: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], -- 30: face4: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0], -- 31: face4: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], -- 32: face4: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0], -- 33: face6: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], -- 34: face6: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -- 35: face6: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], -- 36: face6: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -- 37: face6: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], -- 38: face6: p+q <= 2 pi
        ![1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 39: vertex0: sum <= 2 pi
        ![-1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 40: vertex0: sum >= 2 pi
        ![1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], -- 41: vertex1: sum <= 2 pi
        ![-1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0], -- 42: vertex1: sum >= 2 pi
        ![1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], -- 43: vertex2: sum <= 2 pi
        ![-1, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0], -- 44: vertex2: sum >= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0], -- 45: vertex3: sum <= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0], -- 46: vertex3: sum >= 2 pi
        ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0], -- 47: vertex4: sum <= 2 pi
        ![-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0], -- 48: vertex4: sum >= 2 pi
        ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], -- 49: vertex5: sum <= 2 pi
        ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0], -- 50: vertex5: sum >= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1], -- 51: vertex6: sum <= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1], -- 52: vertex6: sum >= 2 pi
        ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], -- 53: vertex7: sum <= 2 pi
        ![0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1], -- 54: vertex7: sum >= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 55: verified alpha lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 56: verified alpha upper bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 57: face0: disjoint cap area bound
        ![(-173064/5555), 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 58: face1: polygon area upper bound
        ![0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 59: face1: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0], -- 60: face2: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0], -- 61: face2: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0], -- 62: face3: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0], -- 63: face3: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0], -- 64: face4: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0], -- 65: face4: disjoint cap area bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 66: face5: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], -- 67: face6: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2] -- 68: face6: disjoint cap area bound
      ]
      bound := ![(-1/3), (2/5), 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, -4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, (-371419/1000000), (188487/500000), (-1101769/1000000), (-18699356403/2777500000), (-1101769/250000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-1101769/1000000), (-754980123/1388750000), (-1101769/500000)]
      strict := ![true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] },
    { size := 6
      row := ![⟨3, by decide⟩, ⟨13, by decide⟩, ⟨40, by decide⟩, ⟨44, by decide⟩, ⟨56, by decide⟩, ⟨60, by decide⟩]
      weight := ![11110, 11110, 11110, 11110, 64368, 5555] }⟩

/-- Source case `8 bcd,aef,aEFg,age,bdhC,bCH,chd,egF`; all 75 rows in their original order. -/
def eightAngleCase6 : (S : System) × Certificate S :=
  ⟨{
      variableCount := 17
      constraints := 75
      coefficient := ![
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 0: triangle angle lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 1: triangle angle upper bound
        ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 2: face0: angle >= alpha
        ![-2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 3: face0: angle <= 2 alpha
        ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 4: face0: angle >= alpha
        ![-2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 5: face0: angle <= 2 alpha
        ![3, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 6: face0: p+q >= 3 alpha
        ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 7: face0: p+q <= 2 pi
        ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 8: face1: angle >= alpha
        ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 9: face1: convex angle <= pi
        ![1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 10: face1: angle >= alpha
        ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 11: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 12: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 13: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 14: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 15: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 16: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 17: face1: convex angle <= pi
        ![1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 18: face1: angle >= alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 19: face1: convex angle <= pi
        ![0, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 20: face1: nonnegative area
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 21: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 22: face2: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], -- 23: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], -- 24: face2: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0], -- 25: face2: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], -- 26: face2: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], -- 27: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], -- 28: face3: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], -- 29: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], -- 30: face3: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0], -- 31: face3: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], -- 32: face3: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], -- 33: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], -- 34: face4: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], -- 35: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], -- 36: face4: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0], -- 37: face4: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], -- 38: face4: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0], -- 39: face5: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], -- 40: face5: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -- 41: face5: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], -- 42: face5: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -- 43: face5: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], -- 44: face5: p+q <= 2 pi
        ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 45: vertex0: sum <= 2 pi
        ![0, -1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 46: vertex0: sum >= 2 pi
        ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], -- 47: vertex1: sum <= 2 pi
        ![0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], -- 48: vertex1: sum >= 2 pi
        ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0], -- 49: vertex2: sum <= 2 pi
        ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, -1, 0, 0, 0], -- 50: vertex2: sum >= 2 pi
        ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], -- 51: vertex3: sum <= 2 pi
        ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0], -- 52: vertex3: sum >= 2 pi
        ![0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1], -- 53: vertex4: sum <= 2 pi
        ![0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, -1], -- 54: vertex4: sum >= 2 pi
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], -- 55: vertex5: sum <= 2 pi
        ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0], -- 56: vertex5: sum >= 2 pi
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1], -- 57: vertex6: sum <= 2 pi
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, -1], -- 58: vertex6: sum >= 2 pi
        ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], -- 59: vertex7: sum <= 2 pi
        ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0], -- 60: vertex7: sum >= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 61: verified alpha lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 62: verified alpha upper bound
        ![(-42148/5555), 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 63: face0: polygon area upper bound
        ![0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 64: face0: disjoint cap area bound
        ![(-173064/5555), 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 65: face1: polygon area upper bound
        ![0, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 66: face1: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0], -- 67: face2: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0], -- 68: face2: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0], -- 69: face3: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0], -- 70: face3: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0], -- 71: face4: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0], -- 72: face4: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], -- 73: face5: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2] -- 74: face5: disjoint cap area bound
      ]
      bound := ![(-1/3), (2/5), 0, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, -4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, (-371419/1000000), (188487/500000), (-754980123/1388750000), (-1101769/500000), (-18699356403/2777500000), (-1101769/250000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000)]
      strict := ![true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] },
    { size := 7
      row := ![⟨5, by decide⟩, ⟨36, by decide⟩, ⟨52, by decide⟩, ⟨58, by decide⟩, ⟨62, by decide⟩, ⟨67, by decide⟩, ⟨73, by decide⟩]
      weight := ![11110, 11110, 11110, 11110, 128736, 5555, 5555] }⟩

/-- Source case `8 bcd,aef,afEg,agFe,bdCh,bhDc,cHd,eGf`; all 76 rows in their original order. -/
def eightAngleCase7 : (S : System) × Certificate S :=
  ⟨{
      variableCount := 15
      constraints := 76
      coefficient := ![
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 0: triangle angle lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 1: triangle angle upper bound
        ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 2: face0: angle >= alpha
        ![-2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 3: face0: angle <= 2 alpha
        ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 4: face0: angle >= alpha
        ![-2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 5: face0: angle <= 2 alpha
        ![3, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 6: face0: p+q >= 3 alpha
        ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 7: face0: p+q <= 2 pi
        ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 8: face1: angle >= alpha
        ![-2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 9: face1: angle <= 2 alpha
        ![1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 10: face1: angle >= alpha
        ![-2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 11: face1: angle <= 2 alpha
        ![3, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 12: face1: p+q >= 3 alpha
        ![0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 13: face1: p+q <= 2 pi
        ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 14: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 15: face2: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 16: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 17: face2: angle <= 2 alpha
        ![3, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 18: face2: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 19: face2: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 20: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 21: face3: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], -- 22: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], -- 23: face3: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0], -- 24: face3: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], -- 25: face3: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], -- 26: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], -- 27: face4: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], -- 28: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], -- 29: face4: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0], -- 30: face4: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], -- 31: face4: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], -- 32: face5: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], -- 33: face5: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], -- 34: face5: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], -- 35: face5: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0], -- 36: face5: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], -- 37: face5: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0], -- 38: face6: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], -- 39: face6: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -- 40: face6: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], -- 41: face6: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -- 42: face6: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], -- 43: face6: p+q <= 2 pi
        ![0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 44: vertex0: sum <= 2 pi
        ![0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 45: vertex0: sum >= 2 pi
        ![0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 46: vertex1: sum <= 2 pi
        ![0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 47: vertex1: sum >= 2 pi
        ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0], -- 48: vertex2: sum <= 2 pi
        ![0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0], -- 49: vertex2: sum >= 2 pi
        ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0], -- 50: vertex3: sum <= 2 pi
        ![0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, -1, 0], -- 51: vertex3: sum >= 2 pi
        ![0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0], -- 52: vertex4: sum <= 2 pi
        ![0, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, -1, 0, 0], -- 53: vertex4: sum >= 2 pi
        ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1], -- 54: vertex5: sum <= 2 pi
        ![0, 0, 0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, -1], -- 55: vertex5: sum >= 2 pi
        ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1], -- 56: vertex6: sum <= 2 pi
        ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1], -- 57: vertex6: sum >= 2 pi
        ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0], -- 58: vertex7: sum <= 2 pi
        ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0], -- 59: vertex7: sum >= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 60: verified alpha lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 61: verified alpha upper bound
        ![(-42148/5555), 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 62: face0: polygon area upper bound
        ![0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 63: face0: disjoint cap area bound
        ![(-42148/5555), 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 64: face1: polygon area upper bound
        ![0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 65: face1: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0], -- 66: face2: polygon area upper bound
        ![0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0], -- 67: face2: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0], -- 68: face3: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0], -- 69: face3: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0], -- 70: face4: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0], -- 71: face4: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0], -- 72: face5: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0], -- 73: face5: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], -- 74: face6: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2] -- 75: face6: disjoint cap area bound
      ]
      bound := ![(-1/3), (2/5), 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, (-371419/1000000), (188487/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000)]
      strict := ![true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] },
    { size := 7
      row := ![⟨15, by decide⟩, ⟨21, by decide⟩, ⟨57, by decide⟩, ⟨59, by decide⟩, ⟨61, by decide⟩, ⟨72, by decide⟩, ⟨74, by decide⟩]
      weight := ![11110, 11110, 11110, 11110, 128736, 5555, 5555] }⟩

/-- Source case `8 bcd,aefg,agEF,aFhe,bdhC,bCDH,bHc,dFGe`; all 70 rows in their original order. -/
def eightAngleCase8 : (S : System) × Certificate S :=
  ⟨{
      variableCount := 13
      constraints := 70
      coefficient := ![
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 0: triangle angle lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 1: triangle angle upper bound
        ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 2: face0: angle >= alpha
        ![-2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 3: face0: angle <= 2 alpha
        ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 4: face0: angle >= alpha
        ![-2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 5: face0: angle <= 2 alpha
        ![3, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 6: face0: p+q >= 3 alpha
        ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 7: face0: p+q <= 2 pi
        ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 8: face1: angle >= alpha
        ![-2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 9: face1: angle <= 2 alpha
        ![1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 10: face1: angle >= alpha
        ![-2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 11: face1: angle <= 2 alpha
        ![3, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0], -- 12: face1: p+q >= 3 alpha
        ![0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], -- 13: face1: p+q <= 2 pi
        ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 14: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 15: face2: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], -- 16: face2: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], -- 17: face2: angle <= 2 alpha
        ![3, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0], -- 18: face2: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], -- 19: face2: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], -- 20: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], -- 21: face3: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], -- 22: face3: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], -- 23: face3: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0], -- 24: face3: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], -- 25: face3: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], -- 26: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], -- 27: face4: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], -- 28: face4: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], -- 29: face4: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0], -- 30: face4: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], -- 31: face4: p+q <= 2 pi
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0], -- 32: face5: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], -- 33: face5: angle <= 2 alpha
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -- 34: face5: angle >= alpha
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], -- 35: face5: angle <= 2 alpha
        ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -- 36: face5: p+q >= 3 alpha
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], -- 37: face5: p+q <= 2 pi
        ![0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], -- 38: vertex0: sum <= 2 pi
        ![0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0], -- 39: vertex0: sum >= 2 pi
        ![0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0], -- 40: vertex1: sum <= 2 pi
        ![0, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0], -- 41: vertex1: sum >= 2 pi
        ![0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0], -- 42: vertex2: sum <= 2 pi
        ![0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0, -1, 0], -- 43: vertex2: sum >= 2 pi
        ![2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], -- 44: vertex3: sum <= 2 pi
        ![-2, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], -- 45: vertex3: sum >= 2 pi
        ![1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], -- 46: vertex4: sum <= 2 pi
        ![-1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1], -- 47: vertex4: sum >= 2 pi
        ![1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0], -- 48: vertex5: sum <= 2 pi
        ![-1, 0, 0, 0, 0, -1, 0, 0, -1, 0, -1, 0, 0], -- 49: vertex5: sum >= 2 pi
        ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1], -- 50: vertex6: sum <= 2 pi
        ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1], -- 51: vertex6: sum >= 2 pi
        ![2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], -- 52: vertex7: sum <= 2 pi
        ![-2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0], -- 53: vertex7: sum >= 2 pi
        ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 54: verified alpha lower bound
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 55: verified alpha upper bound
        ![(-42148/5555), 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 56: face0: polygon area upper bound
        ![0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 57: face0: disjoint cap area bound
        ![(-42148/5555), 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0], -- 58: face1: polygon area upper bound
        ![0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0], -- 59: face1: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0], -- 60: face2: polygon area upper bound
        ![0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0], -- 61: face2: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0], -- 62: face3: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0], -- 63: face3: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0], -- 64: face4: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0], -- 65: face4: disjoint cap area bound
        ![(-42148/5555), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], -- 66: face5: polygon area upper bound
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2], -- 67: face5: disjoint cap area bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], -- 68: face6: disjoint cap area bound
        ![-3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] -- 69: face7: disjoint cap area bound
      ]
      bound := ![(-1/3), (2/5), 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, (-371419/1000000), (188487/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-754980123/1388750000), (-1101769/500000), (-1101769/1000000), (-1101769/1000000)]
      strict := ![true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] },
    { size := 6
      row := ![⟨9, by decide⟩, ⟨39, by decide⟩, ⟨45, by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩, ⟨60, by decide⟩]
      weight := ![11110, 11110, 11110, 128736, 5555, 5555] }⟩

/-- All nine source systems, in their archive order, with their original certificates. -/
def eightAngleData (which : Fin 9) : (S : System) × Certificate S :=
  ![eightAngleCase0, eightAngleCase1, eightAngleCase2, eightAngleCase3, eightAngleCase4, eightAngleCase5, eightAngleCase6, eightAngleCase7, eightAngleCase8] which

/-- Every signed edge and nonedge of the nine original eight-vertex maps. -/
def eightAngleContactPattern (which : Fin 9) : Fin 8 → Fin 8 → Option Bool :=
  let o : Option Bool := none
  let p := some false
  let n := some true
  ![
    !![o,p,p,p,o,o,o,o; p,o,o,p,p,o,o,o; p,o,o,o,p,p,p,o; p,p,o,o,o,n,n,o; o,p,p,o,o,p,o,p; o,o,p,n,p,o,o,p; o,o,p,n,o,o,o,n; o,o,o,o,p,p,n,o],
    !![o,p,p,p,o,o,o,o; p,o,o,p,p,o,o,o; p,o,o,o,o,p,p,o; p,p,o,o,o,n,n,o; o,p,o,o,o,o,n,p; o,o,p,n,o,o,o,p; o,o,p,n,n,o,o,n; o,o,o,o,p,p,n,o],
    !![o,p,p,p,o,o,o,o; p,o,o,p,p,p,o,o; p,o,o,o,n,n,p,o; p,p,o,o,p,o,p,o; o,p,n,p,o,o,o,p; o,p,n,o,o,o,o,n; o,o,p,p,o,o,o,p; o,o,o,o,p,n,p,o],
    !![o,p,p,p,o,o,o,o; p,o,o,p,p,p,o,o; p,o,o,o,n,n,p,o; p,p,o,o,o,o,p,p; o,p,n,o,o,o,o,p; o,p,n,o,o,o,n,o; o,o,p,p,o,n,o,p; o,o,o,p,p,o,p,o],
    !![o,p,p,p,o,o,o,o; p,o,o,p,p,p,o,o; p,o,o,o,n,n,p,o; p,p,o,o,o,o,p,p; o,p,n,o,o,p,o,p; o,p,n,o,p,o,n,o; o,o,p,p,o,n,o,p; o,o,o,p,p,o,p,o],
    !![o,p,p,p,o,o,o,o; p,o,o,p,p,p,o,o; p,o,o,o,n,o,p,o; p,p,o,o,o,o,p,p; o,p,n,o,o,o,n,p; o,p,o,o,o,o,n,n; o,o,p,p,n,n,o,o; o,o,o,p,p,n,o,o],
    !![o,p,p,p,o,o,o,o; p,o,o,o,p,p,o,o; p,o,o,o,n,n,p,o; p,o,o,o,p,o,p,o; o,p,n,p,o,o,o,p; o,p,n,o,o,o,o,n; o,o,p,p,o,o,o,p; o,o,o,o,p,n,p,o],
    !![o,p,p,p,o,o,o,o; p,o,o,o,p,p,o,o; p,o,o,o,n,p,p,o; p,o,o,o,p,n,p,o; o,p,n,p,o,o,o,p; o,p,p,n,o,o,o,p; o,o,p,p,o,o,o,n; o,o,o,o,p,p,n,o],
    !![o,p,p,p,o,o,o,o; p,o,o,o,p,p,p,o; p,o,o,o,n,n,p,o; p,o,o,o,p,n,o,p; o,p,n,p,o,o,o,p; o,p,n,n,o,o,o,n; o,p,p,o,o,o,o,n; o,o,o,p,p,n,n,o]
  ] which

end LinePackings
