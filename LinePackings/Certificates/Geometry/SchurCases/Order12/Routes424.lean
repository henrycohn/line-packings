module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block424
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch83

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes424
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23975, .support (SupportBatch83.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok12 (by rfl) (by rfl))⟩,
  ⟨23977, .support (SupportBatch83.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok12 (by rfl) (by rfl))⟩,
  ⟨23985, .support (SupportBatch83.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok13 (by rfl) (by rfl))⟩,
  ⟨23990, .support (SupportBatch83.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok13 (by rfl) (by rfl))⟩,
  ⟨24011, .support (SupportBatch83.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok13 (by rfl) (by rfl))⟩,
  ⟨24038, .support (SupportBatch83.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok14 (by rfl) (by rfl))⟩,
  ⟨24045, .support (SupportBatch83.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok14 (by rfl) (by rfl))⟩,
  ⟨24048, .support (SupportBatch83.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok15 (by rfl) (by rfl))⟩,
  ⟨24073, .support (SupportBatch83.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok15 (by rfl) (by rfl))⟩,
  ⟨24169, .support (SupportBatch83.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok16 (by rfl) (by rfl))⟩,
  ⟨24174, .support (SupportBatch83.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok16 (by rfl) (by rfl))⟩,
  ⟨24176, .support (SupportBatch83.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok16 (by rfl) (by rfl))⟩,
  ⟨24183, .support (SupportBatch83.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok16 (by rfl) (by rfl))⟩,
  ⟨24185, .support (SupportBatch83.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok17 (by rfl) (by rfl))⟩,
  ⟨24192, .support (SupportBatch83.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok17 (by rfl) (by rfl))⟩,
  ⟨24202, .support (SupportBatch83.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok18 (by rfl) (by rfl))⟩,
  ⟨24213, .support (SupportBatch83.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok18 (by rfl) (by rfl))⟩,
  ⟨24226, .support (SupportBatch83.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block424.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block424.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes424
