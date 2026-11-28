module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block268
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch56

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes268
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15589, .support (SupportBatch56.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok13 (by rfl) (by rfl))⟩,
  ⟨15590, .support (SupportBatch56.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok13 (by rfl) (by rfl))⟩,
  ⟨15591, .support (SupportBatch56.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok13 (by rfl) (by rfl))⟩,
  ⟨15592, .support (SupportBatch56.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok14 (by rfl) (by rfl))⟩,
  ⟨15593, .support (SupportBatch56.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok14 (by rfl) (by rfl))⟩,
  ⟨15594, .support (SupportBatch56.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok14 (by rfl) (by rfl))⟩,
  ⟨15595, .support (SupportBatch56.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok14 (by rfl) (by rfl))⟩,
  ⟨15597, .support (SupportBatch56.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok15 (by rfl) (by rfl))⟩,
  ⟨15598, .support (SupportBatch56.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok15 (by rfl) (by rfl))⟩,
  ⟨15600, .support (SupportBatch56.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok15 (by rfl) (by rfl))⟩,
  ⟨15601, .support (SupportBatch56.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok15 (by rfl) (by rfl))⟩,
  ⟨15602, .support (SupportBatch56.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok16 (by rfl) (by rfl))⟩,
  ⟨15605, .support (SupportBatch56.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok16 (by rfl) (by rfl))⟩,
  ⟨15606, .support (SupportBatch56.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok16 (by rfl) (by rfl))⟩,
  ⟨15607, .support (SupportBatch56.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok16 (by rfl) (by rfl))⟩,
  ⟨15608, .support (SupportBatch56.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok17 (by rfl) (by rfl))⟩,
  ⟨15609, .support (SupportBatch56.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok17 (by rfl) (by rfl))⟩,
  ⟨15615, .support (SupportBatch56.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok17 (by rfl) (by rfl))⟩,
  ⟨15617, .support (SupportBatch56.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok17 (by rfl) (by rfl))⟩,
  ⟨15618, .support (SupportBatch56.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok18 (by rfl) (by rfl))⟩,
  ⟨15621, .support (SupportBatch56.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block268.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block268.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes268
