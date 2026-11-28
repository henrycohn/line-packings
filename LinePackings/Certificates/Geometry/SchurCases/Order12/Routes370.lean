module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block370
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch73

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes370
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20316, .support (SupportBatch73.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok14 (by rfl) (by rfl))⟩,
  ⟨20326, .support (SupportBatch73.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok15 (by rfl) (by rfl))⟩,
  ⟨20329, .support (SupportBatch73.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok15 (by rfl) (by rfl))⟩,
  ⟨20338, .support (SupportBatch73.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok15 (by rfl) (by rfl))⟩,
  ⟨20339, .support (SupportBatch73.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok15 (by rfl) (by rfl))⟩,
  ⟨20342, .support (SupportBatch73.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok16 (by rfl) (by rfl))⟩,
  ⟨20343, .support (SupportBatch73.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok16 (by rfl) (by rfl))⟩,
  ⟨20344, .support (SupportBatch73.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok16 (by rfl) (by rfl))⟩,
  ⟨20345, .support (SupportBatch73.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok16 (by rfl) (by rfl))⟩,
  ⟨20354, .support (SupportBatch73.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok17 (by rfl) (by rfl))⟩,
  ⟨20355, .support (SupportBatch73.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok17 (by rfl) (by rfl))⟩,
  ⟨20356, .support (SupportBatch73.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok17 (by rfl) (by rfl))⟩,
  ⟨20362, .support (SupportBatch73.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok17 (by rfl) (by rfl))⟩,
  ⟨20363, .support (SupportBatch73.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok18 (by rfl) (by rfl))⟩,
  ⟨20367, .support (SupportBatch73.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok18 (by rfl) (by rfl))⟩,
  ⟨20374, .support (SupportBatch73.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok18 (by rfl) (by rfl))⟩,
  ⟨20376, .support (SupportBatch73.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok18 (by rfl) (by rfl))⟩,
  ⟨20406, .support (SupportBatch73.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok19 (by rfl) (by rfl))⟩,
  ⟨20413, .support (SupportBatch73.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok19 (by rfl) (by rfl))⟩,
  ⟨20417, .support (SupportBatch73.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok19 (by rfl) (by rfl))⟩,
  ⟨20418, .support (SupportBatch73.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok20 (by rfl) (by rfl))⟩,
  ⟨20419, .support (SupportBatch73.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok20 (by rfl) (by rfl))⟩,
  ⟨20424, .support (SupportBatch73.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok20 (by rfl) (by rfl))⟩,
  ⟨20447, .support (SupportBatch73.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok21 (by rfl) (by rfl))⟩,
  ⟨20448, .support (SupportBatch73.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok21 (by rfl) (by rfl))⟩,
  ⟨20450, .support (SupportBatch73.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok21 (by rfl) (by rfl))⟩,
  ⟨20451, .support (SupportBatch73.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok21 (by rfl) (by rfl))⟩,
  ⟨20453, .support (SupportBatch73.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok22 (by rfl) (by rfl))⟩,
  ⟨20454, .support (SupportBatch73.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok22 (by rfl) (by rfl))⟩,
  ⟨20455, .support (SupportBatch73.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block370.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block370.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes370
