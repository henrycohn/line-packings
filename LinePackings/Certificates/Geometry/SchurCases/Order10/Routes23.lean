module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block23
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch2

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes23
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2103, .support (SupportBatch2.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok34 (by rfl) (by rfl))⟩,
  ⟨2104, .support (SupportBatch2.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok34 (by rfl) (by rfl))⟩,
  ⟨2105, .support (SupportBatch2.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok35 (by rfl) (by rfl))⟩,
  ⟨2107, .support (SupportBatch2.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok35 (by rfl) (by rfl))⟩,
  ⟨2111, .support (SupportBatch2.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok35 (by rfl) (by rfl))⟩,
  ⟨2126, .positive (stress1Chunk_sound StressBatch0.ok6 2126 (by decide))⟩,
  ⟨2145, .support (SupportBatch2.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok36 (by rfl) (by rfl))⟩,
  ⟨2146, .support (SupportBatch2.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok36 (by rfl) (by rfl))⟩,
  ⟨2147, .support (SupportBatch2.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok36 (by rfl) (by rfl))⟩,
  ⟨2148, .support (SupportBatch2.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok36 (by rfl) (by rfl))⟩,
  ⟨2152, .support (SupportBatch2.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok37 (by rfl) (by rfl))⟩,
  ⟨2154, .support (SupportBatch2.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok38 (by rfl) (by rfl))⟩,
  ⟨2159, .support (SupportBatch2.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok39 (by rfl) (by rfl))⟩,
  ⟨2161, .support (SupportBatch2.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok39 (by rfl) (by rfl))⟩,
  ⟨2163, .support (SupportBatch2.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok39 (by rfl) (by rfl))⟩,
  ⟨2186, .support (SupportBatch2.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok39 (by rfl) (by rfl))⟩,
  ⟨2195, .support (SupportBatch2.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok40 (by rfl) (by rfl))⟩,
  ⟨2223, .support (SupportBatch2.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok40 (by rfl) (by rfl))⟩,
  ⟨2235, .support (SupportBatch2.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok41 (by rfl) (by rfl))⟩,
  ⟨2236, .support (SupportBatch2.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok41 (by rfl) (by rfl))⟩,
  ⟨2243, .support (SupportBatch2.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok41 (by rfl) (by rfl))⟩,
  ⟨2248, .support (SupportBatch2.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok42 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block23.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block23.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes23
