module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block297
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch61
public import LinePackings.Certificates.Cases.Order12.SupportBatch62

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes297
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17718, .support (SupportBatch61.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok30 (by rfl) (by rfl))⟩,
  ⟨17719, .support (SupportBatch61.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok30 (by rfl) (by rfl))⟩,
  ⟨17722, .support (SupportBatch61.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok30 (by rfl) (by rfl))⟩,
  ⟨17725, .support (SupportBatch61.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok31 (by rfl) (by rfl))⟩,
  ⟨17726, .support (SupportBatch61.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok31 (by rfl) (by rfl))⟩,
  ⟨17729, .support (SupportBatch61.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok31 (by rfl) (by rfl))⟩,
  ⟨17730, .support (SupportBatch61.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok31 (by rfl) (by rfl))⟩,
  ⟨17731, .support (SupportBatch61.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok32 (by rfl) (by rfl))⟩,
  ⟨17732, .support (SupportBatch61.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok32 (by rfl) (by rfl))⟩,
  ⟨17735, .support (SupportBatch62.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok0 (by rfl) (by rfl))⟩,
  ⟨17736, .support (SupportBatch62.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok0 (by rfl) (by rfl))⟩,
  ⟨17741, .support (SupportBatch62.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok0 (by rfl) (by rfl))⟩,
  ⟨17744, .support (SupportBatch62.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok0 (by rfl) (by rfl))⟩,
  ⟨17750, .support (SupportBatch62.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok1 (by rfl) (by rfl))⟩,
  ⟨17752, .support (SupportBatch62.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok1 (by rfl) (by rfl))⟩,
  ⟨17753, .support (SupportBatch62.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok1 (by rfl) (by rfl))⟩,
  ⟨17754, .support (SupportBatch62.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok1 (by rfl) (by rfl))⟩,
  ⟨17757, .support (SupportBatch62.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok2 (by rfl) (by rfl))⟩,
  ⟨17758, .support (SupportBatch62.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block297.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block297.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes297
