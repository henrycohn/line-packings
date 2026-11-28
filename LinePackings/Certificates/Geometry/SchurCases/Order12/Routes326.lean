module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block326
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch66

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes326
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18630, .support (SupportBatch66.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok7 (by rfl) (by rfl))⟩,
  ⟨18631, .support (SupportBatch66.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok7 (by rfl) (by rfl))⟩,
  ⟨18647, .support (SupportBatch66.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok7 (by rfl) (by rfl))⟩,
  ⟨18649, .support (SupportBatch66.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok8 (by rfl) (by rfl))⟩,
  ⟨18650, .support (SupportBatch66.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok8 (by rfl) (by rfl))⟩,
  ⟨18651, .support (SupportBatch66.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok8 (by rfl) (by rfl))⟩,
  ⟨18652, .support (SupportBatch66.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok8 (by rfl) (by rfl))⟩,
  ⟨18653, .support (SupportBatch66.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok9 (by rfl) (by rfl))⟩,
  ⟨18654, .support (SupportBatch66.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok9 (by rfl) (by rfl))⟩,
  ⟨18655, .support (SupportBatch66.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok9 (by rfl) (by rfl))⟩,
  ⟨18657, .support (SupportBatch66.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok9 (by rfl) (by rfl))⟩,
  ⟨18658, .support (SupportBatch66.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok10 (by rfl) (by rfl))⟩,
  ⟨18659, .support (SupportBatch66.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok10 (by rfl) (by rfl))⟩,
  ⟨18660, .support (SupportBatch66.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok10 (by rfl) (by rfl))⟩,
  ⟨18661, .support (SupportBatch66.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok10 (by rfl) (by rfl))⟩,
  ⟨18662, .support (SupportBatch66.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok11 (by rfl) (by rfl))⟩,
  ⟨18663, .support (SupportBatch66.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok11 (by rfl) (by rfl))⟩,
  ⟨18670, .support (SupportBatch66.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok12 (by rfl) (by rfl))⟩,
  ⟨18671, .support (SupportBatch66.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok12 (by rfl) (by rfl))⟩,
  ⟨18672, .support (SupportBatch66.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok12 (by rfl) (by rfl))⟩,
  ⟨18673, .support (SupportBatch66.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block326.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block326.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes326
