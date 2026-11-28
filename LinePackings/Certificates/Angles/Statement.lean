module

public import LinePackings.Certificates.Map.AngleStatement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Constants for the linear angle certificates

The triangle angle in units of π is determined by the coherence c through
`cos (π*a) = c/(1+c)`. Each parameter row bounds this angle, the cap
factor and the angles of regular polygons of the allowed side counts.

The chord endpoints control the full interval when the right endpoint
reaches the tight bound on a. For an earlier endpoint its right height
must equal one. The increasing chord then continues above π in radians.
`Secants` proves both interpolation and this continuation.

-/

@[expose] public section

namespace LinePackings.Certificates.Angles

open Real LinePackings.Certificates.Map

/-- The secant `e` is the line through `(lo, yl)` and `(x1, yr)`: its slope is `S / L` and its value at `0` is
`(Ip - In) / L`. At both points it lies above the angle of the regular polygon with `e.k` sides. -/
structure SecOk (lo hi : ℝ) (e : Sec) (yl yr x1 : ℝ) : Prop where
  pos : 0 < e.L
  dom : lo < x1 ∧ x1 ≤ hi
  rng : 0 < yl ∧ yl < yr ∧ yr ≤ 1
  slope : (e.S : ℝ) * (x1 - lo) = e.L * (yr - yl)
  inter : (e.Ip : ℝ) - e.In = e.L * yl - e.S * lo
  left : cos (π * yl) < 1 - 4 * cos (π / (e.k : ℝ)) ^ 2 * (1 - cos (π * lo))
  right : cos (π * yr) < 1 - 4 * cos (π / (e.k : ℝ)) ^ 2 * (1 - cos (π * x1))

/-- The angle inequalities for the parameters `P` of the angle systems and the range `[cLo, cHi]` of the
coherence. -/
structure ParOk (P : Par) (cLo cHi : ℝ) : Prop where
  pos : 0 < P.loD ∧ 0 < P.hiD ∧ 0 < P.hi2D ∧ 0 < P.D
  rng : (1 / 3 : ℝ) < P.loN / P.loD ∧ (P.loN / P.loD : ℝ) < P.hi2N / P.hi2D ∧
    (P.hi2N / P.hi2D : ℝ) ≤ P.hiN / P.hiD ∧ (P.hiN / P.hiD : ℝ) < 2 / 5
  lo : cHi / (1 + cHi) < cos (π * (P.loN / P.loD))
  hi : cos (π * (P.hiN / P.hiD)) < cLo / (1 + cLo)
  hi2 : cos (π * (P.hi2N / P.hi2D)) < cLo / (1 + cLo)
  cap : (P.D : ℝ) < P.C ∧ (P.C : ℝ) ^ 2 * (1 + cHi) < 2 * (P.D : ℝ) ^ 2
  secs : ∀ e ∈ P.secs, ∃ yl yr x1 : ℝ, SecOk (P.loN / P.loD) (P.hiN / P.hiD) e yl yr x1 ∧
    3 ≤ e.k ∧ ((P.hi2N / P.hi2D : ℝ) ≤ x1 ∨ yr = 1)

end LinePackings.Certificates.Angles
