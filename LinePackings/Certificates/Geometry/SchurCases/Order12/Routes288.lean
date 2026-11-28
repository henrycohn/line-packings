module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block288
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch60

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes288
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17089, .support (SupportBatch60.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok5 (by rfl) (by rfl))⟩,
  ⟨17091, .support (SupportBatch60.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok6 (by rfl) (by rfl))⟩,
  ⟨17093, .support (SupportBatch60.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok6 (by rfl) (by rfl))⟩,
  ⟨17100, .support (SupportBatch60.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok7 (by rfl) (by rfl))⟩,
  ⟨17102, .support (SupportBatch60.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok7 (by rfl) (by rfl))⟩,
  ⟨17106, .support (SupportBatch60.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok7 (by rfl) (by rfl))⟩,
  ⟨17107, .support (SupportBatch60.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok7 (by rfl) (by rfl))⟩,
  ⟨17109, .support (SupportBatch60.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok8 (by rfl) (by rfl))⟩,
  ⟨17111, .support (SupportBatch60.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok8 (by rfl) (by rfl))⟩,
  ⟨17113, .support (SupportBatch60.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok8 (by rfl) (by rfl))⟩,
  ⟨17120, .support (SupportBatch60.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok8 (by rfl) (by rfl))⟩,
  ⟨17122, .support (SupportBatch60.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok9 (by rfl) (by rfl))⟩,
  ⟨17125, .support (SupportBatch60.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok9 (by rfl) (by rfl))⟩,
  ⟨17127, .support (SupportBatch60.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok9 (by rfl) (by rfl))⟩,
  ⟨17129, .support (SupportBatch60.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok9 (by rfl) (by rfl))⟩,
  ⟨17131, .support (SupportBatch60.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok10 (by rfl) (by rfl))⟩,
  ⟨17135, .support (SupportBatch60.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok10 (by rfl) (by rfl))⟩,
  ⟨17137, .support (SupportBatch60.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok10 (by rfl) (by rfl))⟩,
  ⟨17138, .support (SupportBatch60.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block288.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block288.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes288
