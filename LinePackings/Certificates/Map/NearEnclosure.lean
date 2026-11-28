module

public import LinePackings.Certificates.Map.GramNearKernel
public import Mathlib.Basic.Real.Basic

@[expose] public section
namespace LinePackings.Certificates.Map

/-- The integer endpoints enclose the scaled coordinates of the reference frame. -/
def NearEnc (nd : NearData) (Xc : Nat → Nat → ℝ) : Prop :=
  ∀ i, i < nd.n → ∀ k, k < 3 →
    (ndLo nd i k : ℝ) ≤ (nd.S1 : ℝ) * (Xc i k + 2) ∧ (nd.S1 : ℝ) * (Xc i k + 2) ≤ (ndHi nd i k : ℝ)

end LinePackings.Certificates.Map
