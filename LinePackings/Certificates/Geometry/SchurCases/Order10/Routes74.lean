module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block74
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes74
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨7078, .support (SupportBatch8.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok13 (by rfl) (by rfl))⟩,
  ⟨7080, .support (SupportBatch8.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok13 (by rfl) (by rfl))⟩,
  ⟨7087, .support (SupportBatch8.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok14 (by rfl) (by rfl))⟩,
  ⟨7089, .support (SupportBatch8.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok14 (by rfl) (by rfl))⟩,
  ⟨7097, .support (SupportBatch8.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok14 (by rfl) (by rfl))⟩,
  ⟨7099, .support (SupportBatch8.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok14 (by rfl) (by rfl))⟩,
  ⟨7100, .support (SupportBatch8.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok15 (by rfl) (by rfl))⟩,
  ⟨7101, .support (SupportBatch8.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok15 (by rfl) (by rfl))⟩,
  ⟨7102, .support (SupportBatch8.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok15 (by rfl) (by rfl))⟩,
  ⟨7103, .support (SupportBatch8.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok15 (by rfl) (by rfl))⟩,
  ⟨7110, .support (SupportBatch8.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok16 (by rfl) (by rfl))⟩,
  ⟨7125, .support (SupportBatch8.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok16 (by rfl) (by rfl))⟩,
  ⟨7126, .support (SupportBatch8.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok16 (by rfl) (by rfl))⟩,
  ⟨7129, .support (SupportBatch8.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok17 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block74.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block74.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes74
