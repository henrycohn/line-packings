module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block300
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch62

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes300
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17853, .support (SupportBatch62.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok13 (by rfl) (by rfl))⟩,
  ⟨17854, .support (SupportBatch62.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok13 (by rfl) (by rfl))⟩,
  ⟨17855, .support (SupportBatch62.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok14 (by rfl) (by rfl))⟩,
  ⟨17856, .support (SupportBatch62.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok14 (by rfl) (by rfl))⟩,
  ⟨17857, .support (SupportBatch62.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok14 (by rfl) (by rfl))⟩,
  ⟨17859, .support (SupportBatch62.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok14 (by rfl) (by rfl))⟩,
  ⟨17861, .support (SupportBatch62.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok15 (by rfl) (by rfl))⟩,
  ⟨17862, .support (SupportBatch62.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok15 (by rfl) (by rfl))⟩,
  ⟨17864, .support (SupportBatch62.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok15 (by rfl) (by rfl))⟩,
  ⟨17865, .support (SupportBatch62.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok15 (by rfl) (by rfl))⟩,
  ⟨17866, .support (SupportBatch62.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok16 (by rfl) (by rfl))⟩,
  ⟨17868, .support (SupportBatch62.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok16 (by rfl) (by rfl))⟩,
  ⟨17869, .support (SupportBatch62.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok16 (by rfl) (by rfl))⟩,
  ⟨17870, .support (SupportBatch62.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok16 (by rfl) (by rfl))⟩,
  ⟨17872, .support (SupportBatch62.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok17 (by rfl) (by rfl))⟩,
  ⟨17873, .support (SupportBatch62.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok17 (by rfl) (by rfl))⟩,
  ⟨17875, .support (SupportBatch62.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok17 (by rfl) (by rfl))⟩,
  ⟨17877, .support (SupportBatch62.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok18 (by rfl) (by rfl))⟩,
  ⟨17878, .support (SupportBatch62.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok18 (by rfl) (by rfl))⟩,
  ⟨17880, .support (SupportBatch62.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block300.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block300.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes300
