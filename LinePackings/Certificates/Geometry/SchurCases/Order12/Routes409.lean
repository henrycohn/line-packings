module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block409
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch80

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes409
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22965, .support (SupportBatch80.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok13 (by rfl) (by rfl))⟩,
  ⟨22966, .support (SupportBatch80.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok13 (by rfl) (by rfl))⟩,
  ⟨22967, .support (SupportBatch80.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok13 (by rfl) (by rfl))⟩,
  ⟨22970, .support (SupportBatch80.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok13 (by rfl) (by rfl))⟩,
  ⟨22971, .support (SupportBatch80.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok14 (by rfl) (by rfl))⟩,
  ⟨22973, .support (SupportBatch80.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok14 (by rfl) (by rfl))⟩,
  ⟨22974, .support (SupportBatch80.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok14 (by rfl) (by rfl))⟩,
  ⟨22975, .support (SupportBatch80.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok14 (by rfl) (by rfl))⟩,
  ⟨22977, .support (SupportBatch80.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok15 (by rfl) (by rfl))⟩,
  ⟨22979, .support (SupportBatch80.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok15 (by rfl) (by rfl))⟩,
  ⟨22981, .support (SupportBatch80.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok15 (by rfl) (by rfl))⟩,
  ⟨22982, .support (SupportBatch80.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok15 (by rfl) (by rfl))⟩,
  ⟨22983, .support (SupportBatch80.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok16 (by rfl) (by rfl))⟩,
  ⟨22984, .support (SupportBatch80.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok16 (by rfl) (by rfl))⟩,
  ⟨22986, .support (SupportBatch80.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok16 (by rfl) (by rfl))⟩,
  ⟨22987, .support (SupportBatch80.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok16 (by rfl) (by rfl))⟩,
  ⟨22988, .support (SupportBatch80.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok17 (by rfl) (by rfl))⟩,
  ⟨22989, .support (SupportBatch80.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok17 (by rfl) (by rfl))⟩,
  ⟨22991, .support (SupportBatch80.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok17 (by rfl) (by rfl))⟩,
  ⟨22992, .support (SupportBatch80.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok17 (by rfl) (by rfl))⟩,
  ⟨22997, .support (SupportBatch80.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok18 (by rfl) (by rfl))⟩,
  ⟨22999, .support (SupportBatch80.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok18 (by rfl) (by rfl))⟩,
  ⟨23000, .support (SupportBatch80.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block409.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block409.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes409
