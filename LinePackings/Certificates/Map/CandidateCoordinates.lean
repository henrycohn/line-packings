module

public import Mathlib.Analysis.Real.Sqrt

/-! # Coordinates in the frame of three reference lines

The first reference line lies on the positive first axis, the second in
the upper first coordinate plane, and the third has positive last coordinate.
-/

@[expose] public section

namespace LinePackings.Certificates.CandidateCoordinates

/-- `κ = √(1 - x²)` for the inner product `x` of the first two vectors. -/
noncomputable def frK (g : ℕ → ℕ → ℝ) : ℝ := √(1 - g 0 1 ^ 2)

/-- `η = (z - x y) / κ`. -/
noncomputable def frE (g : ℕ → ℕ → ℝ) : ℝ := (g 1 2 - g 0 1 * g 0 2) / frK g

/-- `θ = √(1 - y² - η²)`. -/
noncomputable def frT (g : ℕ → ℕ → ℝ) : ℝ := √(1 - g 0 2 ^ 2 - frE g ^ 2)

/-- The coordinate `k` of the vector `i` in the frame of the first three vectors. -/
noncomputable def crd (g : ℕ → ℕ → ℝ) (i k : ℕ) : ℝ :=
  if k = 0 then g i 0
  else if k = 1 then (g i 1 - g 0 1 * g i 0) / frK g
  else (g i 2 - g 0 2 * g i 0 - frE g * ((g i 1 - g 0 1 * g i 0) / frK g)) / frT g

end LinePackings.Certificates.CandidateCoordinates
