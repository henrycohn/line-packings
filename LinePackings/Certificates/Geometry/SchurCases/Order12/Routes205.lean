module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block205
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch44

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes205
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12034, .support (SupportBatch44.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok14 (by rfl) (by rfl))⟩,
  ⟨12035, .support (SupportBatch44.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok15 (by rfl) (by rfl))⟩,
  ⟨12036, .support (SupportBatch44.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok15 (by rfl) (by rfl))⟩,
  ⟨12037, .support (SupportBatch44.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok15 (by rfl) (by rfl))⟩,
  ⟨12038, .support (SupportBatch44.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok15 (by rfl) (by rfl))⟩,
  ⟨12040, .support (SupportBatch44.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok16 (by rfl) (by rfl))⟩,
  ⟨12041, .support (SupportBatch44.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok16 (by rfl) (by rfl))⟩,
  ⟨12042, .support (SupportBatch44.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok16 (by rfl) (by rfl))⟩,
  ⟨12043, .support (SupportBatch44.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok16 (by rfl) (by rfl))⟩,
  ⟨12044, .support (SupportBatch44.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok17 (by rfl) (by rfl))⟩,
  ⟨12045, .support (SupportBatch44.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok17 (by rfl) (by rfl))⟩,
  ⟨12046, .support (SupportBatch44.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok17 (by rfl) (by rfl))⟩,
  ⟨12047, .support (SupportBatch44.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok17 (by rfl) (by rfl))⟩,
  ⟨12048, .support (SupportBatch44.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok18 (by rfl) (by rfl))⟩,
  ⟨12049, .support (SupportBatch44.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok18 (by rfl) (by rfl))⟩,
  ⟨12050, .support (SupportBatch44.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok18 (by rfl) (by rfl))⟩,
  ⟨12052, .support (SupportBatch44.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok18 (by rfl) (by rfl))⟩,
  ⟨12053, .support (SupportBatch44.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok19 (by rfl) (by rfl))⟩,
  ⟨12054, .support (SupportBatch44.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok19 (by rfl) (by rfl))⟩,
  ⟨12055, .support (SupportBatch44.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok19 (by rfl) (by rfl))⟩,
  ⟨12056, .support (SupportBatch44.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok19 (by rfl) (by rfl))⟩,
  ⟨12057, .support (SupportBatch44.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok20 (by rfl) (by rfl))⟩,
  ⟨12058, .support (SupportBatch44.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok20 (by rfl) (by rfl))⟩,
  ⟨12059, .support (SupportBatch44.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok20 (by rfl) (by rfl))⟩,
  ⟨12060, .support (SupportBatch44.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok20 (by rfl) (by rfl))⟩,
  ⟨12061, .support (SupportBatch44.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok21 (by rfl) (by rfl))⟩,
  ⟨12062, .support (SupportBatch44.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok21 (by rfl) (by rfl))⟩,
  ⟨12064, .support (SupportBatch44.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok21 (by rfl) (by rfl))⟩,
  ⟨12065, .support (SupportBatch44.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok21 (by rfl) (by rfl))⟩,
  ⟨12066, .support (SupportBatch44.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok22 (by rfl) (by rfl))⟩,
  ⟨12067, .support (SupportBatch44.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok22 (by rfl) (by rfl))⟩,
  ⟨12068, .support (SupportBatch44.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok22 (by rfl) (by rfl))⟩,
  ⟨12069, .support (SupportBatch44.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok22 (by rfl) (by rfl))⟩,
  ⟨12070, .support (SupportBatch44.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok23 (by rfl) (by rfl))⟩,
  ⟨12071, .support (SupportBatch44.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block205.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block205.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes205
