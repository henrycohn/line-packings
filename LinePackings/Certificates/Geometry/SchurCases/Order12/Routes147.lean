module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block147
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch33

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes147
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9382, .support (SupportBatch33.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok30 (by rfl) (by rfl))⟩,
  ⟨9387, .support (SupportBatch33.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok30 (by rfl) (by rfl))⟩,
  ⟨9389, .support (SupportBatch33.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok30 (by rfl) (by rfl))⟩,
  ⟨9390, .support (SupportBatch33.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok31 (by rfl) (by rfl))⟩,
  ⟨9391, .support (SupportBatch33.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok31 (by rfl) (by rfl))⟩,
  ⟨9392, .support (SupportBatch33.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok31 (by rfl) (by rfl))⟩,
  ⟨9394, .support (SupportBatch33.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok31 (by rfl) (by rfl))⟩,
  ⟨9395, .support (SupportBatch33.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok32 (by rfl) (by rfl))⟩,
  ⟨9396, .support (SupportBatch33.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok32 (by rfl) (by rfl))⟩,
  ⟨9397, .support (SupportBatch33.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok32 (by rfl) (by rfl))⟩,
  ⟨9398, .support (SupportBatch33.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok32 (by rfl) (by rfl))⟩,
  ⟨9399, .support (SupportBatch33.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok33 (by rfl) (by rfl))⟩,
  ⟨9400, .support (SupportBatch33.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok33 (by rfl) (by rfl))⟩,
  ⟨9401, .support (SupportBatch33.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok33 (by rfl) (by rfl))⟩,
  ⟨9402, .support (SupportBatch33.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok33 (by rfl) (by rfl))⟩,
  ⟨9403, .support (SupportBatch33.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok34 (by rfl) (by rfl))⟩,
  ⟨9404, .support (SupportBatch33.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok34 (by rfl) (by rfl))⟩,
  ⟨9407, .support (SupportBatch33.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok34 (by rfl) (by rfl))⟩,
  ⟨9408, .support (SupportBatch33.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok35 (by rfl) (by rfl))⟩,
  ⟨9412, .support (SupportBatch33.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok36 (by rfl) (by rfl))⟩,
  ⟨9415, .support (SupportBatch33.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok36 (by rfl) (by rfl))⟩,
  ⟨9416, .support (SupportBatch33.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok36 (by rfl) (by rfl))⟩,
  ⟨9417, .support (SupportBatch33.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok37 (by rfl) (by rfl))⟩,
  ⟨9418, .support (SupportBatch33.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok37 (by rfl) (by rfl))⟩,
  ⟨9419, .support (SupportBatch33.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok37 (by rfl) (by rfl))⟩,
  ⟨9420, .support (SupportBatch33.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok37 (by rfl) (by rfl))⟩,
  ⟨9421, .support (SupportBatch33.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok38 (by rfl) (by rfl))⟩,
  ⟨9422, .support (SupportBatch33.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok38 (by rfl) (by rfl))⟩,
  ⟨9423, .positive (stress1Chunk_sound StressBatch2.ok6 9423 (by decide))⟩,
  ⟨9424, .support (SupportBatch33.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok38 (by rfl) (by rfl))⟩,
  ⟨9425, .positive (stress1Chunk_sound StressBatch2.ok6 9425 (by decide))⟩,
  ⟨9426, .support (SupportBatch33.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok38 (by rfl) (by rfl))⟩,
  ⟨9427, .support (SupportBatch33.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok39 (by rfl) (by rfl))⟩,
  ⟨9428, .positive (stress1Chunk_sound StressBatch2.ok6 9428 (by decide))⟩,
  ⟨9429, .support (SupportBatch33.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok39 (by rfl) (by rfl))⟩,
  ⟨9430, .support (SupportBatch33.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok39 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block147.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block147.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes147
