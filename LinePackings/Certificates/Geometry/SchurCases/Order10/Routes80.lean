module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block80
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes80
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨8521, .support (SupportBatch8.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok45 (by rfl) (by rfl))⟩,
  ⟨8538, .support (SupportBatch8.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok46 (by rfl) (by rfl))⟩,
  ⟨8539, .support (SupportBatch8.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok46 (by rfl) (by rfl))⟩,
  ⟨8560, .support (SupportBatch8.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok46 (by rfl) (by rfl))⟩,
  ⟨8587, .support (SupportBatch8.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok46 (by rfl) (by rfl))⟩,
  ⟨8602, .support (SupportBatch8.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok47 (by rfl) (by rfl))⟩,
  ⟨8604, .support (SupportBatch8.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok47 (by rfl) (by rfl))⟩,
  ⟨8605, .support (SupportBatch8.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok47 (by rfl) (by rfl))⟩,
  ⟨8608, .support (SupportBatch8.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok47 (by rfl) (by rfl))⟩,
  ⟨8611, .support (SupportBatch8.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok48 (by rfl) (by rfl))⟩,
  ⟨8631, .support (SupportBatch8.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok48 (by rfl) (by rfl))⟩,
  ⟨8660, .support (SupportBatch8.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok48 (by rfl) (by rfl))⟩,
  ⟨8666, .support (SupportBatch8.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok48 (by rfl) (by rfl))⟩,
  ⟨8690, .support (SupportBatch8.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok49 (by rfl) (by rfl))⟩,
  ⟨8703, .support (SupportBatch8.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok49 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block80.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block80.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes80
