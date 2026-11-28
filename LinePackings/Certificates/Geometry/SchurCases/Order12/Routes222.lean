module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block222
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch47

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes222
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12773, .support (SupportBatch47.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok15 (by rfl) (by rfl))⟩,
  ⟨12775, .support (SupportBatch47.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok15 (by rfl) (by rfl))⟩,
  ⟨12777, .support (SupportBatch47.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok16 (by rfl) (by rfl))⟩,
  ⟨12778, .support (SupportBatch47.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok16 (by rfl) (by rfl))⟩,
  ⟨12780, .support (SupportBatch47.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok16 (by rfl) (by rfl))⟩,
  ⟨12782, .support (SupportBatch47.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok16 (by rfl) (by rfl))⟩,
  ⟨12783, .support (SupportBatch47.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok17 (by rfl) (by rfl))⟩,
  ⟨12784, .support (SupportBatch47.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok17 (by rfl) (by rfl))⟩,
  ⟨12786, .support (SupportBatch47.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok17 (by rfl) (by rfl))⟩,
  ⟨12787, .support (SupportBatch47.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok17 (by rfl) (by rfl))⟩,
  ⟨12788, .support (SupportBatch47.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok18 (by rfl) (by rfl))⟩,
  ⟨12789, .support (SupportBatch47.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok18 (by rfl) (by rfl))⟩,
  ⟨12790, .support (SupportBatch47.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok18 (by rfl) (by rfl))⟩,
  ⟨12791, .support (SupportBatch47.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok18 (by rfl) (by rfl))⟩,
  ⟨12793, .support (SupportBatch47.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok19 (by rfl) (by rfl))⟩,
  ⟨12794, .support (SupportBatch47.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok19 (by rfl) (by rfl))⟩,
  ⟨12795, .support (SupportBatch47.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok19 (by rfl) (by rfl))⟩,
  ⟨12796, .support (SupportBatch47.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok19 (by rfl) (by rfl))⟩,
  ⟨12797, .support (SupportBatch47.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok20 (by rfl) (by rfl))⟩,
  ⟨12798, .support (SupportBatch47.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok20 (by rfl) (by rfl))⟩,
  ⟨12799, .support (SupportBatch47.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok20 (by rfl) (by rfl))⟩,
  ⟨12801, .support (SupportBatch47.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok20 (by rfl) (by rfl))⟩,
  ⟨12803, .support (SupportBatch47.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok21 (by rfl) (by rfl))⟩,
  ⟨12804, .support (SupportBatch47.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok21 (by rfl) (by rfl))⟩,
  ⟨12805, .support (SupportBatch47.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok21 (by rfl) (by rfl))⟩,
  ⟨12810, .support (SupportBatch47.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok22 (by rfl) (by rfl))⟩,
  ⟨12811, .support (SupportBatch47.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block222.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block222.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes222
