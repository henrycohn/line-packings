module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block442
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch87

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes442
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨26706, .support (SupportBatch87.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok13 (by rfl) (by rfl))⟩,
  ⟨26707, .support (SupportBatch87.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok13 (by rfl) (by rfl))⟩,
  ⟨26709, .support (SupportBatch87.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok14 (by rfl) (by rfl))⟩,
  ⟨26711, .support (SupportBatch87.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok14 (by rfl) (by rfl))⟩,
  ⟨26712, .support (SupportBatch87.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok14 (by rfl) (by rfl))⟩,
  ⟨26713, .support (SupportBatch87.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok14 (by rfl) (by rfl))⟩,
  ⟨26715, .support (SupportBatch87.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok15 (by rfl) (by rfl))⟩,
  ⟨26716, .support (SupportBatch87.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok15 (by rfl) (by rfl))⟩,
  ⟨26717, .support (SupportBatch87.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok15 (by rfl) (by rfl))⟩,
  ⟨26720, .support (SupportBatch87.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok16 (by rfl) (by rfl))⟩,
  ⟨26721, .support (SupportBatch87.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok16 (by rfl) (by rfl))⟩,
  ⟨26723, .support (SupportBatch87.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok16 (by rfl) (by rfl))⟩,
  ⟨26724, .support (SupportBatch87.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok16 (by rfl) (by rfl))⟩,
  ⟨26726, .support (SupportBatch87.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok17 (by rfl) (by rfl))⟩,
  ⟨26727, .support (SupportBatch87.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok17 (by rfl) (by rfl))⟩,
  ⟨26730, .support (SupportBatch87.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok17 (by rfl) (by rfl))⟩,
  ⟨26737, .support (SupportBatch87.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok18 (by rfl) (by rfl))⟩,
  ⟨26738, .support (SupportBatch87.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok18 (by rfl) (by rfl))⟩,
  ⟨26739, .support (SupportBatch87.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok18 (by rfl) (by rfl))⟩,
  ⟨26741, .support (SupportBatch87.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok18 (by rfl) (by rfl))⟩,
  ⟨26742, .support (SupportBatch87.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok19 (by rfl) (by rfl))⟩,
  ⟨26743, .support (SupportBatch87.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block442.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block442.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes442
