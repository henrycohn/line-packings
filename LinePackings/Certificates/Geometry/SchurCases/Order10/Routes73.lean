module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block73
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes73
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨6991, .support (SupportBatch8.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok7 (by rfl) (by rfl))⟩,
  ⟨6997, .support (SupportBatch8.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok7 (by rfl) (by rfl))⟩,
  ⟨6999, .support (SupportBatch8.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok7 (by rfl) (by rfl))⟩,
  ⟨7000, .support (SupportBatch8.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok8 (by rfl) (by rfl))⟩,
  ⟨7012, .support (SupportBatch8.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok8 (by rfl) (by rfl))⟩,
  ⟨7019, .support (SupportBatch8.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok8 (by rfl) (by rfl))⟩,
  ⟨7030, .support (SupportBatch8.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok9 (by rfl) (by rfl))⟩,
  ⟨7034, .support (SupportBatch8.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok9 (by rfl) (by rfl))⟩,
  ⟨7040, .support (SupportBatch8.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok10 (by rfl) (by rfl))⟩,
  ⟨7056, .support (SupportBatch8.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok11 (by rfl) (by rfl))⟩,
  ⟨7057, .support (SupportBatch8.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok11 (by rfl) (by rfl))⟩,
  ⟨7062, .support (SupportBatch8.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok11 (by rfl) (by rfl))⟩,
  ⟨7065, .support (SupportBatch8.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok12 (by rfl) (by rfl))⟩,
  ⟨7067, .support (SupportBatch8.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok12 (by rfl) (by rfl))⟩,
  ⟨7075, .support (SupportBatch8.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block73.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block73.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes73
