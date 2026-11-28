module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block349
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch70

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes349
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19536, .support (SupportBatch70.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok6 (by rfl) (by rfl))⟩,
  ⟨19537, .support (SupportBatch70.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok6 (by rfl) (by rfl))⟩,
  ⟨19539, .support (SupportBatch70.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok6 (by rfl) (by rfl))⟩,
  ⟨19541, .support (SupportBatch70.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok7 (by rfl) (by rfl))⟩,
  ⟨19542, .support (SupportBatch70.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok7 (by rfl) (by rfl))⟩,
  ⟨19544, .support (SupportBatch70.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok7 (by rfl) (by rfl))⟩,
  ⟨19545, .support (SupportBatch70.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok7 (by rfl) (by rfl))⟩,
  ⟨19552, .support (SupportBatch70.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok9 (by rfl) (by rfl))⟩,
  ⟨19553, .support (SupportBatch70.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok9 (by rfl) (by rfl))⟩,
  ⟨19555, .support (SupportBatch70.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok9 (by rfl) (by rfl))⟩,
  ⟨19557, .support (SupportBatch70.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok10 (by rfl) (by rfl))⟩,
  ⟨19561, .support (SupportBatch70.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block349.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block349.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes349
