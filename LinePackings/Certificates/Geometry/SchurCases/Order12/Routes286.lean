module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block286
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch59

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes286
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨16952, .support (SupportBatch59.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok44 (by rfl) (by rfl))⟩,
  ⟨16953, .support (SupportBatch59.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok44 (by rfl) (by rfl))⟩,
  ⟨16958, .support (SupportBatch59.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok45 (by rfl) (by rfl))⟩,
  ⟨16960, .support (SupportBatch59.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok45 (by rfl) (by rfl))⟩,
  ⟨16961, .support (SupportBatch59.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok46 (by rfl) (by rfl))⟩,
  ⟨16967, .support (SupportBatch59.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok46 (by rfl) (by rfl))⟩,
  ⟨16968, .support (SupportBatch59.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok46 (by rfl) (by rfl))⟩,
  ⟨16970, .support (SupportBatch59.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok47 (by rfl) (by rfl))⟩,
  ⟨16974, .support (SupportBatch59.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok47 (by rfl) (by rfl))⟩,
  ⟨16975, .support (SupportBatch59.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok47 (by rfl) (by rfl))⟩,
  ⟨16976, .support (SupportBatch59.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok47 (by rfl) (by rfl))⟩,
  ⟨16978, .support (SupportBatch59.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok48 (by rfl) (by rfl))⟩,
  ⟨16983, .support (SupportBatch59.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok48 (by rfl) (by rfl))⟩,
  ⟨16989, .support (SupportBatch59.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok48 (by rfl) (by rfl))⟩,
  ⟨16990, .support (SupportBatch59.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok49 (by rfl) (by rfl))⟩,
  ⟨16992, .support (SupportBatch59.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok49 (by rfl) (by rfl))⟩,
  ⟨16997, .support (SupportBatch59.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok49 (by rfl) (by rfl))⟩,
  ⟨16998, .support (SupportBatch59.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok49 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block286.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block286.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes286
