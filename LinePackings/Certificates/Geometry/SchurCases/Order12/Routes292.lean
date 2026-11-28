module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block292
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch60
public import LinePackings.Certificates.Cases.Order12.SupportBatch61

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes292
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17412, .support (SupportBatch60.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok34 (by rfl) (by rfl))⟩,
  ⟨17416, .support (SupportBatch60.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok34 (by rfl) (by rfl))⟩,
  ⟨17418, .support (SupportBatch60.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok34 (by rfl) (by rfl))⟩,
  ⟨17425, .support (SupportBatch60.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok35 (by rfl) (by rfl))⟩,
  ⟨17426, .support (SupportBatch60.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok35 (by rfl) (by rfl))⟩,
  ⟨17428, .support (SupportBatch60.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok36 (by rfl) (by rfl))⟩,
  ⟨17429, .support (SupportBatch60.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok36 (by rfl) (by rfl))⟩,
  ⟨17430, .support (SupportBatch60.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok36 (by rfl) (by rfl))⟩,
  ⟨17431, .support (SupportBatch60.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok36 (by rfl) (by rfl))⟩,
  ⟨17432, .support (SupportBatch61.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok0 (by rfl) (by rfl))⟩,
  ⟨17434, .support (SupportBatch61.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok0 (by rfl) (by rfl))⟩,
  ⟨17437, .support (SupportBatch61.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok0 (by rfl) (by rfl))⟩,
  ⟨17438, .support (SupportBatch61.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok0 (by rfl) (by rfl))⟩,
  ⟨17439, .support (SupportBatch61.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok1 (by rfl) (by rfl))⟩,
  ⟨17440, .support (SupportBatch61.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok1 (by rfl) (by rfl))⟩,
  ⟨17441, .support (SupportBatch61.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok1 (by rfl) (by rfl))⟩,
  ⟨17442, .support (SupportBatch61.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok1 (by rfl) (by rfl))⟩,
  ⟨17443, .support (SupportBatch61.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok2 (by rfl) (by rfl))⟩,
  ⟨17444, .support (SupportBatch61.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block292.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block292.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes292
