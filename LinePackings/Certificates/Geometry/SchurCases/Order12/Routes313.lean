module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block313
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch64

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes313
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18285, .support (SupportBatch64.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok15 (by rfl) (by rfl))⟩,
  ⟨18286, .support (SupportBatch64.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok15 (by rfl) (by rfl))⟩,
  ⟨18287, .support (SupportBatch64.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok15 (by rfl) (by rfl))⟩,
  ⟨18288, .support (SupportBatch64.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok15 (by rfl) (by rfl))⟩,
  ⟨18291, .support (SupportBatch64.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok16 (by rfl) (by rfl))⟩,
  ⟨18293, .support (SupportBatch64.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok16 (by rfl) (by rfl))⟩,
  ⟨18294, .support (SupportBatch64.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok16 (by rfl) (by rfl))⟩,
  ⟨18297, .support (SupportBatch64.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok16 (by rfl) (by rfl))⟩,
  ⟨18299, .support (SupportBatch64.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok17 (by rfl) (by rfl))⟩,
  ⟨18300, .support (SupportBatch64.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok17 (by rfl) (by rfl))⟩,
  ⟨18301, .support (SupportBatch64.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok17 (by rfl) (by rfl))⟩,
  ⟨18303, .support (SupportBatch64.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok17 (by rfl) (by rfl))⟩,
  ⟨18304, .support (SupportBatch64.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block313.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block313.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes313
