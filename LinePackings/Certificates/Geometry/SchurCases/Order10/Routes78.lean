module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block78
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes78
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨7507, .support (SupportBatch8.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok34 (by rfl) (by rfl))⟩,
  ⟨7519, .support (SupportBatch8.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok34 (by rfl) (by rfl))⟩,
  ⟨7528, .support (SupportBatch8.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok35 (by rfl) (by rfl))⟩,
  ⟨7539, .support (SupportBatch8.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok35 (by rfl) (by rfl))⟩,
  ⟨7544, .support (SupportBatch8.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok35 (by rfl) (by rfl))⟩,
  ⟨7552, .support (SupportBatch8.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok36 (by rfl) (by rfl))⟩,
  ⟨7561, .support (SupportBatch8.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok36 (by rfl) (by rfl))⟩,
  ⟨7562, .support (SupportBatch8.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok36 (by rfl) (by rfl))⟩,
  ⟨7571, .support (SupportBatch8.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok37 (by rfl) (by rfl))⟩,
  ⟨7578, .support (SupportBatch8.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok37 (by rfl) (by rfl))⟩,
  ⟨7628, .support (SupportBatch8.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok37 (by rfl) (by rfl))⟩,
  ⟨7720, .support (SupportBatch8.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok37 (by rfl) (by rfl))⟩,
  ⟨7725, .support (SupportBatch8.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok38 (by rfl) (by rfl))⟩,
  ⟨7732, .support (SupportBatch8.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok38 (by rfl) (by rfl))⟩,
  ⟨7736, .support (SupportBatch8.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok38 (by rfl) (by rfl))⟩,
  ⟨7765, .support (SupportBatch8.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok38 (by rfl) (by rfl))⟩,
  ⟨7805, .support (SupportBatch8.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok39 (by rfl) (by rfl))⟩,
  ⟨7820, .support (SupportBatch8.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok39 (by rfl) (by rfl))⟩,
  ⟨7873, .support (SupportBatch8.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok40 (by rfl) (by rfl))⟩,
  ⟨7881, .support (SupportBatch8.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok40 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block78.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block78.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes78
