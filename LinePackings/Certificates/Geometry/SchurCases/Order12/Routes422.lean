module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block422
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch83

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes422
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23867, .support (SupportBatch83.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok3 (by rfl) (by rfl))⟩,
  ⟨23868, .support (SupportBatch83.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok3 (by rfl) (by rfl))⟩,
  ⟨23869, .support (SupportBatch83.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok3 (by rfl) (by rfl))⟩,
  ⟨23871, .support (SupportBatch83.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok4 (by rfl) (by rfl))⟩,
  ⟨23872, .support (SupportBatch83.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok4 (by rfl) (by rfl))⟩,
  ⟨23875, .support (SupportBatch83.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok4 (by rfl) (by rfl))⟩,
  ⟨23878, .support (SupportBatch83.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok4 (by rfl) (by rfl))⟩,
  ⟨23882, .support (SupportBatch83.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok5 (by rfl) (by rfl))⟩,
  ⟨23887, .support (SupportBatch83.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok6 (by rfl) (by rfl))⟩,
  ⟨23892, .support (SupportBatch83.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok6 (by rfl) (by rfl))⟩,
  ⟨23896, .support (SupportBatch83.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok6 (by rfl) (by rfl))⟩,
  ⟨23898, .support (SupportBatch83.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok7 (by rfl) (by rfl))⟩,
  ⟨23901, .support (SupportBatch83.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok7 (by rfl) (by rfl))⟩,
  ⟨23904, .support (SupportBatch83.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok7 (by rfl) (by rfl))⟩,
  ⟨23910, .support (SupportBatch83.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok8 (by rfl) (by rfl))⟩,
  ⟨23911, .support (SupportBatch83.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok8 (by rfl) (by rfl))⟩,
  ⟨23918, .support (SupportBatch83.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok8 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block422.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block422.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes422
