module

public import Mathlib.Basic.Real.Basic

@[expose] public section
namespace LinePackings.Certificates.Map

/-- The Euclidean inner product in three Cartesian coordinates. -/
def dot3 (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

end LinePackings.Certificates.Map
