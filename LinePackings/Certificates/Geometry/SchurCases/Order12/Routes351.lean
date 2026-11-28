module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block351
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch70

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes351
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19606, .support (SupportBatch70.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok18 (by rfl) (by rfl))⟩,
  ⟨19608, .support (SupportBatch70.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok19 (by rfl) (by rfl))⟩,
  ⟨19609, .support (SupportBatch70.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok19 (by rfl) (by rfl))⟩,
  ⟨19610, .support (SupportBatch70.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok19 (by rfl) (by rfl))⟩,
  ⟨19611, .support (SupportBatch70.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok20 (by rfl) (by rfl))⟩,
  ⟨19612, .support (SupportBatch70.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok20 (by rfl) (by rfl))⟩,
  ⟨19613, .support (SupportBatch70.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok20 (by rfl) (by rfl))⟩,
  ⟨19614, .support (SupportBatch70.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok20 (by rfl) (by rfl))⟩,
  ⟨19615, .support (SupportBatch70.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok21 (by rfl) (by rfl))⟩,
  ⟨19616, .support (SupportBatch70.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok21 (by rfl) (by rfl))⟩,
  ⟨19617, .support (SupportBatch70.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok21 (by rfl) (by rfl))⟩,
  ⟨19618, .support (SupportBatch70.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok21 (by rfl) (by rfl))⟩,
  ⟨19620, .support (SupportBatch70.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok22 (by rfl) (by rfl))⟩,
  ⟨19621, .support (SupportBatch70.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok22 (by rfl) (by rfl))⟩,
  ⟨19622, .support (SupportBatch70.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok22 (by rfl) (by rfl))⟩,
  ⟨19623, .support (SupportBatch70.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok22 (by rfl) (by rfl))⟩,
  ⟨19624, .support (SupportBatch70.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok23 (by rfl) (by rfl))⟩,
  ⟨19626, .support (SupportBatch70.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok23 (by rfl) (by rfl))⟩,
  ⟨19627, .support (SupportBatch70.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok23 (by rfl) (by rfl))⟩,
  ⟨19628, .support (SupportBatch70.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok24 (by rfl) (by rfl))⟩,
  ⟨19630, .support (SupportBatch70.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block351.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block351.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes351
