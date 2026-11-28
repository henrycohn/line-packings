module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block65
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes65
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨5654, .support (SupportBatch7.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok20 (by rfl) (by rfl))⟩,
  ⟨5739, .support (SupportBatch7.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok21 (by rfl) (by rfl))⟩,
  ⟨5744, .support (SupportBatch7.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok21 (by rfl) (by rfl))⟩,
  ⟨5765, .support (SupportBatch7.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok21 (by rfl) (by rfl))⟩,
  ⟨5791, .support (SupportBatch7.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok22 (by rfl) (by rfl))⟩,
  ⟨5802, .support (SupportBatch7.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok22 (by rfl) (by rfl))⟩,
  ⟨5805, .support (SupportBatch7.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok22 (by rfl) (by rfl))⟩,
  ⟨5871, .support (SupportBatch7.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok23 (by rfl) (by rfl))⟩,
  ⟨5880, .support (SupportBatch7.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok23 (by rfl) (by rfl))⟩,
  ⟨5882, .support (SupportBatch7.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok23 (by rfl) (by rfl))⟩,
  ⟨5896, .support (SupportBatch7.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok24 (by rfl) (by rfl))⟩,
  ⟨5908, .support (SupportBatch7.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok24 (by rfl) (by rfl))⟩,
  ⟨5909, .support (SupportBatch7.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok24 (by rfl) (by rfl))⟩,
  ⟨5910, .support (SupportBatch7.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok24 (by rfl) (by rfl))⟩,
  ⟨5911, .support (SupportBatch7.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok25 (by rfl) (by rfl))⟩,
  ⟨5927, .support (SupportBatch7.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block65.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block65.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes65
