module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block14
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch1

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes14
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨1242, .support (SupportBatch1.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok31 (by rfl) (by rfl))⟩,
  ⟨1243, .support (SupportBatch1.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok31 (by rfl) (by rfl))⟩,
  ⟨1244, .support (SupportBatch1.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok32 (by rfl) (by rfl))⟩,
  ⟨1248, .support (SupportBatch1.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok32 (by rfl) (by rfl))⟩,
  ⟨1273, .support (SupportBatch1.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok32 (by rfl) (by rfl))⟩,
  ⟨1274, .support (SupportBatch1.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok33 (by rfl) (by rfl))⟩,
  ⟨1276, .support (SupportBatch1.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok33 (by rfl) (by rfl))⟩,
  ⟨1288, .support (SupportBatch1.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok33 (by rfl) (by rfl))⟩,
  ⟨1292, .support (SupportBatch1.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok34 (by rfl) (by rfl))⟩,
  ⟨1295, .support (SupportBatch1.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok34 (by rfl) (by rfl))⟩,
  ⟨1296, .support (SupportBatch1.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok35 (by rfl) (by rfl))⟩,
  ⟨1297, .support (SupportBatch1.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok35 (by rfl) (by rfl))⟩,
  ⟨1305, .support (SupportBatch1.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok35 (by rfl) (by rfl))⟩,
  ⟨1310, .support (SupportBatch1.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok35 (by rfl) (by rfl))⟩,
  ⟨1319, .support (SupportBatch1.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok36 (by rfl) (by rfl))⟩,
  ⟨1320, .support (SupportBatch1.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok36 (by rfl) (by rfl))⟩,
  ⟨1321, .support (SupportBatch1.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok36 (by rfl) (by rfl))⟩,
  ⟨1325, .support (SupportBatch1.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok36 (by rfl) (by rfl))⟩,
  ⟨1330, .support (SupportBatch1.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok37 (by rfl) (by rfl))⟩,
  ⟨1333, .support (SupportBatch1.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok37 (by rfl) (by rfl))⟩,
  ⟨1350, .support (SupportBatch1.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok37 (by rfl) (by rfl))⟩,
  ⟨1356, .support (SupportBatch1.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok38 (by rfl) (by rfl))⟩,
  ⟨1374, .support (SupportBatch1.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok38 (by rfl) (by rfl))⟩,
  ⟨1385, .support (SupportBatch1.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok38 (by rfl) (by rfl))⟩,
  ⟨1395, .support (SupportBatch1.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block14.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block14.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes14
