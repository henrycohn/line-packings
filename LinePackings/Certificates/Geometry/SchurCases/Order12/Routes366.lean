module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block366
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch72
public import LinePackings.Certificates.Cases.Order12.SupportBatch73

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes366
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20204, .support (SupportBatch72.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok34 (by rfl) (by rfl))⟩,
  ⟨20205, .support (SupportBatch72.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok34 (by rfl) (by rfl))⟩,
  ⟨20208, .support (SupportBatch72.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok35 (by rfl) (by rfl))⟩,
  ⟨20211, .support (SupportBatch72.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok35 (by rfl) (by rfl))⟩,
  ⟨20217, .support (SupportBatch72.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok36 (by rfl) (by rfl))⟩,
  ⟨20223, .support (SupportBatch73.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok0 (by rfl) (by rfl))⟩,
  ⟨20227, .support (SupportBatch73.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok1 (by rfl) (by rfl))⟩,
  ⟨20228, .support (SupportBatch73.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok1 (by rfl) (by rfl))⟩,
  ⟨20229, .support (SupportBatch73.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok1 (by rfl) (by rfl))⟩,
  ⟨20234, .support (SupportBatch73.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok2 (by rfl) (by rfl))⟩,
  ⟨20235, .support (SupportBatch73.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok2 (by rfl) (by rfl))⟩,
  ⟨20236, .support (SupportBatch73.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block366.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block366.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes366
