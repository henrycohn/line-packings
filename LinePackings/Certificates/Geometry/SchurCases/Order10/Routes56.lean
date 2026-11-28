module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block56
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes56
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨4297, .support (SupportBatch6.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok21 (by rfl) (by rfl))⟩,
  ⟨4298, .support (SupportBatch6.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok21 (by rfl) (by rfl))⟩,
  ⟨4300, .support (SupportBatch6.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok21 (by rfl) (by rfl))⟩,
  ⟨4301, .support (SupportBatch6.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok22 (by rfl) (by rfl))⟩,
  ⟨4303, .support (SupportBatch6.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok22 (by rfl) (by rfl))⟩,
  ⟨4305, .support (SupportBatch6.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok22 (by rfl) (by rfl))⟩,
  ⟨4309, .support (SupportBatch6.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok22 (by rfl) (by rfl))⟩,
  ⟨4310, .support (SupportBatch6.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok23 (by rfl) (by rfl))⟩,
  ⟨4312, .support (SupportBatch6.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok23 (by rfl) (by rfl))⟩,
  ⟨4314, .support (SupportBatch6.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok23 (by rfl) (by rfl))⟩,
  ⟨4317, .support (SupportBatch6.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok23 (by rfl) (by rfl))⟩,
  ⟨4318, .support (SupportBatch6.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok24 (by rfl) (by rfl))⟩,
  ⟨4324, .support (SupportBatch6.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok24 (by rfl) (by rfl))⟩,
  ⟨4327, .support (SupportBatch6.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok24 (by rfl) (by rfl))⟩,
  ⟨4328, .support (SupportBatch6.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok24 (by rfl) (by rfl))⟩,
  ⟨4333, .support (SupportBatch6.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok25 (by rfl) (by rfl))⟩,
  ⟨4335, .positive (stress1Chunk_sound StressBatch0.ok12 4335 (by decide))⟩]

theorem accepted : ∀ r ∈ Block56.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block56.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes56
