module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block72
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes72
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨6909, .support (SupportBatch8.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok3 (by rfl) (by rfl))⟩,
  ⟨6910, .support (SupportBatch8.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok3 (by rfl) (by rfl))⟩,
  ⟨6912, .support (SupportBatch8.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok4 (by rfl) (by rfl))⟩,
  ⟨6913, .support (SupportBatch8.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok4 (by rfl) (by rfl))⟩,
  ⟨6935, .support (SupportBatch8.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok4 (by rfl) (by rfl))⟩,
  ⟨6952, .support (SupportBatch8.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok4 (by rfl) (by rfl))⟩,
  ⟨6953, .support (SupportBatch8.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok5 (by rfl) (by rfl))⟩,
  ⟨6955, .support (SupportBatch8.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok5 (by rfl) (by rfl))⟩,
  ⟨6956, .support (SupportBatch8.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok5 (by rfl) (by rfl))⟩,
  ⟨6973, .support (SupportBatch8.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok5 (by rfl) (by rfl))⟩,
  ⟨6979, .support (SupportBatch8.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok6 (by rfl) (by rfl))⟩,
  ⟨6980, .support (SupportBatch8.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok6 (by rfl) (by rfl))⟩,
  ⟨6982, .support (SupportBatch8.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok6 (by rfl) (by rfl))⟩,
  ⟨6986, .support (SupportBatch8.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block72.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block72.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes72
