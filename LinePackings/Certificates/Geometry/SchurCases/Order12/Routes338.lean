module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block338
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch68

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes338
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19108, .support (SupportBatch68.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok14 (by rfl) (by rfl))⟩,
  ⟨19109, .support (SupportBatch68.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok14 (by rfl) (by rfl))⟩,
  ⟨19110, .support (SupportBatch68.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok15 (by rfl) (by rfl))⟩,
  ⟨19111, .support (SupportBatch68.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok15 (by rfl) (by rfl))⟩,
  ⟨19113, .support (SupportBatch68.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok15 (by rfl) (by rfl))⟩,
  ⟨19115, .support (SupportBatch68.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok15 (by rfl) (by rfl))⟩,
  ⟨19116, .support (SupportBatch68.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok16 (by rfl) (by rfl))⟩,
  ⟨19118, .support (SupportBatch68.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok16 (by rfl) (by rfl))⟩,
  ⟨19120, .support (SupportBatch68.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok16 (by rfl) (by rfl))⟩,
  ⟨19126, .support (SupportBatch68.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok16 (by rfl) (by rfl))⟩,
  ⟨19128, .support (SupportBatch68.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok17 (by rfl) (by rfl))⟩,
  ⟨19130, .support (SupportBatch68.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok17 (by rfl) (by rfl))⟩,
  ⟨19132, .support (SupportBatch68.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok17 (by rfl) (by rfl))⟩,
  ⟨19135, .support (SupportBatch68.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok17 (by rfl) (by rfl))⟩,
  ⟨19143, .support (SupportBatch68.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok18 (by rfl) (by rfl))⟩,
  ⟨19145, .support (SupportBatch68.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok18 (by rfl) (by rfl))⟩,
  ⟨19146, .support (SupportBatch68.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok18 (by rfl) (by rfl))⟩,
  ⟨19147, .support (SupportBatch68.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok18 (by rfl) (by rfl))⟩,
  ⟨19149, .support (SupportBatch68.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok19 (by rfl) (by rfl))⟩,
  ⟨19150, .support (SupportBatch68.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block338.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block338.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes338
