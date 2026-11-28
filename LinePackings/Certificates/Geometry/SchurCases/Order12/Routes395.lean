module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block395
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch77
public import LinePackings.Certificates.Cases.Order12.SupportBatch78

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes395
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22080, .support (SupportBatch77.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok25 (by rfl) (by rfl))⟩,
  ⟨22082, .support (SupportBatch77.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok25 (by rfl) (by rfl))⟩,
  ⟨22085, .support (SupportBatch77.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok25 (by rfl) (by rfl))⟩,
  ⟨22087, .support (SupportBatch77.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok26 (by rfl) (by rfl))⟩,
  ⟨22088, .support (SupportBatch77.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch77.ok26 (by rfl) (by rfl))⟩,
  ⟨22089, .support (SupportBatch77.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch77.ok26 (by rfl) (by rfl))⟩,
  ⟨22091, .support (SupportBatch77.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch77.ok26 (by rfl) (by rfl))⟩,
  ⟨22093, .support (SupportBatch77.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch77.ok27 (by rfl) (by rfl))⟩,
  ⟨22094, .support (SupportBatch78.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok0 (by rfl) (by rfl))⟩,
  ⟨22096, .support (SupportBatch78.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok0 (by rfl) (by rfl))⟩,
  ⟨22097, .support (SupportBatch78.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok0 (by rfl) (by rfl))⟩,
  ⟨22098, .support (SupportBatch78.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok0 (by rfl) (by rfl))⟩,
  ⟨22101, .support (SupportBatch78.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok1 (by rfl) (by rfl))⟩,
  ⟨22103, .support (SupportBatch78.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok1 (by rfl) (by rfl))⟩,
  ⟨22104, .support (SupportBatch78.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok1 (by rfl) (by rfl))⟩,
  ⟨22106, .support (SupportBatch78.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block395.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block395.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes395
