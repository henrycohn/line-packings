module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block119
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch28

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes119
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8047, .support (SupportBatch28.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok27 (by rfl) (by rfl))⟩,
  ⟨8048, .support (SupportBatch28.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok28 (by rfl) (by rfl))⟩,
  ⟨8049, .support (SupportBatch28.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok28 (by rfl) (by rfl))⟩,
  ⟨8050, .support (SupportBatch28.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok28 (by rfl) (by rfl))⟩,
  ⟨8051, .support (SupportBatch28.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok28 (by rfl) (by rfl))⟩,
  ⟨8052, .support (SupportBatch28.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok29 (by rfl) (by rfl))⟩,
  ⟨8053, .support (SupportBatch28.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok29 (by rfl) (by rfl))⟩,
  ⟨8054, .support (SupportBatch28.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok29 (by rfl) (by rfl))⟩,
  ⟨8055, .support (SupportBatch28.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok29 (by rfl) (by rfl))⟩,
  ⟨8056, .support (SupportBatch28.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok30 (by rfl) (by rfl))⟩,
  ⟨8057, .support (SupportBatch28.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok30 (by rfl) (by rfl))⟩,
  ⟨8058, .support (SupportBatch28.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok30 (by rfl) (by rfl))⟩,
  ⟨8059, .support (SupportBatch28.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok30 (by rfl) (by rfl))⟩,
  ⟨8060, .support (SupportBatch28.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok31 (by rfl) (by rfl))⟩,
  ⟨8061, .positive (stress1Chunk_sound StressBatch2.ok1 8061 (by decide))⟩,
  ⟨8062, .positive (stress1Chunk_sound StressBatch2.ok1 8062 (by decide))⟩,
  ⟨8063, .support (SupportBatch28.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok31 (by rfl) (by rfl))⟩,
  ⟨8064, .support (SupportBatch28.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok31 (by rfl) (by rfl))⟩,
  ⟨8065, .support (SupportBatch28.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok31 (by rfl) (by rfl))⟩,
  ⟨8069, .support (SupportBatch28.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok32 (by rfl) (by rfl))⟩,
  ⟨8070, .support (SupportBatch28.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok32 (by rfl) (by rfl))⟩,
  ⟨8071, .positive (stress1Chunk_sound StressBatch2.ok1 8071 (by decide))⟩,
  ⟨8072, .support (SupportBatch28.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok32 (by rfl) (by rfl))⟩,
  ⟨8073, .support (SupportBatch28.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok32 (by rfl) (by rfl))⟩,
  ⟨8074, .support (SupportBatch28.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok33 (by rfl) (by rfl))⟩,
  ⟨8076, .support (SupportBatch28.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok33 (by rfl) (by rfl))⟩,
  ⟨8077, .support (SupportBatch28.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok33 (by rfl) (by rfl))⟩,
  ⟨8078, .support (SupportBatch28.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok33 (by rfl) (by rfl))⟩,
  ⟨8079, .support (SupportBatch28.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok34 (by rfl) (by rfl))⟩,
  ⟨8080, .support (SupportBatch28.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok34 (by rfl) (by rfl))⟩,
  ⟨8081, .support (SupportBatch28.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok34 (by rfl) (by rfl))⟩,
  ⟨8082, .support (SupportBatch28.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok34 (by rfl) (by rfl))⟩,
  ⟨8083, .support (SupportBatch28.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok35 (by rfl) (by rfl))⟩,
  ⟨8084, .support (SupportBatch28.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok35 (by rfl) (by rfl))⟩,
  ⟨8085, .support (SupportBatch28.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok35 (by rfl) (by rfl))⟩,
  ⟨8086, .support (SupportBatch28.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok35 (by rfl) (by rfl))⟩,
  ⟨8091, .support (SupportBatch28.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok36 (by rfl) (by rfl))⟩,
  ⟨8092, .support (SupportBatch28.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok36 (by rfl) (by rfl))⟩,
  ⟨8093, .support (SupportBatch28.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok36 (by rfl) (by rfl))⟩,
  ⟨8095, .support (SupportBatch28.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok36 (by rfl) (by rfl))⟩,
  ⟨8098, .support (SupportBatch28.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok37 (by rfl) (by rfl))⟩,
  ⟨8099, .support (SupportBatch28.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok37 (by rfl) (by rfl))⟩,
  ⟨8100, .positive (stress1Chunk_sound StressBatch2.ok1 8100 (by decide))⟩,
  ⟨8101, .support (SupportBatch28.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok37 (by rfl) (by rfl))⟩,
  ⟨8102, .positive (stress1Chunk_sound StressBatch2.ok1 8102 (by decide))⟩,
  ⟨8103, .support (SupportBatch28.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok37 (by rfl) (by rfl))⟩,
  ⟨8104, .positive (stress1Chunk_sound StressBatch2.ok1 8104 (by decide))⟩,
  ⟨8106, .support (SupportBatch28.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok38 (by rfl) (by rfl))⟩,
  ⟨8107, .support (SupportBatch28.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok38 (by rfl) (by rfl))⟩,
  ⟨8108, .support (SupportBatch28.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok38 (by rfl) (by rfl))⟩,
  ⟨8109, .support (SupportBatch28.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok38 (by rfl) (by rfl))⟩,
  ⟨8110, .support (SupportBatch28.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok39 (by rfl) (by rfl))⟩,
  ⟨8111, .support (SupportBatch28.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok39 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block119.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block119.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes119
