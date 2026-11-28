module

public import LinePackings.Certificates.Map.AngleKernel

/-!
# The constants of the angle systems: the tests

The tests of this file are evaluated by the kernel (`decide +kernel`) with the rational numbers of the core
library; the file imports no part of Mathlib. `LinePackings.Certificates.Angles.Sound` proves what they establish.

* `cosH z j n` is a partial sum of the series of `1 - cos q` at `z = q²` in the form of Horner:
  `cosH z 0 n = z/2 (1 - z/12 (1 - z/30 (...)))` with `n` factors.
* `cosUB p d q U m` tests an upper bound `U` of `cos (π p / d)`: `q` is a rational number with `0 ≤ q ≤ π p / d`
  (with the lower bound `piLo / 10^20` of `π`), and `1 - cosH (q q) 0 (2 m) ≤ U`.
* `cosLB p d q L m` tests a lower bound: `π p / d ≤ q ≤ 3` and `L ≤ 1 - cosH (q q) 0 (2 m + 1)`.
* `secB` tests the rational conditions of a secant (`LinePackings.Certificates.Angles.SecOk`) with bounds of the five cosines, and
  `parB` those of a set of parameters (`LinePackings.Certificates.Angles.ParOk`) with bounds of the three cosines.

-/

@[expose] public section

namespace LinePackings.Certificates.Angles

open LinePackings.Certificates.Map

/-- A partial sum of the series of `1 - cos q` at `z = q²`, from the factor `j` on, with `n` factors, in the form
of Horner. -/
def cosH (z : Rat) : Nat → Nat → Rat
  | _, 0 => 0
  | j, n + 1 => z / (((2 * j + 1) * (2 * j + 2) : Nat) : Rat) * (1 - cosH z (j + 1) n)

/-- `10^20` times the lower bound of `π` of Mathlib with 20 digits. -/
def piLo : Nat := 314159265358979323846

/-- `10^20` times the upper bound of `π` of Mathlib with 20 digits. -/
def piHi : Nat := 314159265358979323847

/-- The test of the upper bound `U` of `cos (π p / d)` with the point `q ≤ π p / d` and `2 m` terms. -/
def cosUB (p d : Nat) (q U : Rat) (m : Nat) : Bool :=
  decide (0 < d) && decide (p ≤ d) && decide (0 ≤ q) &&
    decide (q * ((d * 10 ^ 20 : Nat) : Rat) ≤ ((piLo * p : Nat) : Rat)) &&
    decide (1 - cosH (q * q) 0 (2 * m) ≤ U)

/-- The test of the lower bound `L` of `cos (π p / d)` with the point `q ≥ π p / d` and `2 m + 1` terms. -/
def cosLB (p d : Nat) (q L : Rat) (m : Nat) : Bool :=
  decide (0 < d) && decide (((piHi * p : Nat) : Rat) ≤ q * ((d * 10 ^ 20 : Nat) : Rat)) && decide (q ≤ 3) &&
    decide (L ≤ 1 - cosH (q * q) 0 (2 * m + 1))

/-- The test of a secant `e` for the points `lo = ln / ld`, `hi = hn / hd`, `yl = an / ad`, `yr = bn / bd` and
`x1 = xn / xd`, with upper bounds `Uyl`, `Uyr`, `Uk` of the cosines at `π yl`, `π yr`, `π / k` and lower bounds
`Llo`, `Lx` of the cosines at `π lo`, `π x1`. -/
def secB (ln ld hn hd : Nat) (e : Sec) (an ad bn bd xn xd : Nat) (Uyl Uyr Uk Llo Lx : Rat) : Bool :=
  decide (0 < e.L) && decide (2 ≤ e.k) &&
    decide ((ln : Rat) / ld < (xn : Rat) / xd) && decide ((xn : Rat) / xd ≤ (hn : Rat) / hd) &&
    decide ((0 : Rat) < (an : Rat) / ad) && decide ((an : Rat) / ad < (bn : Rat) / bd) &&
    decide ((bn : Rat) / bd ≤ 1) &&
    decide ((e.S : Rat) * ((xn : Rat) / xd - (ln : Rat) / ld) = (e.L : Rat) * ((bn : Rat) / bd - (an : Rat) / ad)) &&
    decide ((e.Ip : Rat) + (e.S : Rat) * ((ln : Rat) / ld) = (e.L : Rat) * ((an : Rat) / ad) + (e.In : Rat)) &&
    decide (Uyl < 1 - 4 * (Uk * Uk) * (1 - Llo)) && decide (Uyr < 1 - 4 * (Uk * Uk) * (1 - Lx))

/-- The test of the parameters `P` for the lower bound `cLo` of the coherence and a rational upper bound `r` of
the upper end of its range, with a lower bound `Llo` of the cosine at the lower bound of the angle and upper
bounds `Uhi`, `Uhi2` of the cosines at its two upper bounds. -/
def parB (P : Par) (cLo r Llo Uhi Uhi2 : Rat) : Bool :=
  decide (0 < P.loD) && decide (0 < P.hiD) && decide (0 < P.hi2D) && decide (0 < P.D) &&
    decide ((1 : Rat) / 3 < (P.loN : Rat) / P.loD) && decide ((P.loN : Rat) / P.loD < (P.hi2N : Rat) / P.hi2D) &&
    decide ((P.hi2N : Rat) / P.hi2D ≤ (P.hiN : Rat) / P.hiD) && decide ((P.hiN : Rat) / P.hiD < (2 : Rat) / 5) &&
    decide (-1 < cLo) && decide (-1 < r) && decide (r < Llo * (1 + r)) &&
    decide (Uhi * (1 + cLo) < cLo) && decide (Uhi2 * (1 + cLo) < cLo) &&
    decide (P.D < P.C) && decide ((P.C : Rat) * (P.C : Rat) * (1 + r) < 2 * ((P.D : Rat) * (P.D : Rat)))

end LinePackings.Certificates.Angles
