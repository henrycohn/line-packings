module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block120
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch28
public import LinePackings.Certificates.Cases.Order12.SupportBatch29

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes120
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8112, .support (SupportBatch28.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok39 (by rfl) (by rfl))⟩,
  ⟨8114, .support (SupportBatch28.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok39 (by rfl) (by rfl))⟩,
  ⟨8118, .support (SupportBatch28.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok40 (by rfl) (by rfl))⟩,
  ⟨8119, .support (SupportBatch28.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok40 (by rfl) (by rfl))⟩,
  ⟨8121, .support (SupportBatch28.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok40 (by rfl) (by rfl))⟩,
  ⟨8123, .support (SupportBatch28.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok40 (by rfl) (by rfl))⟩,
  ⟨8128, .positive (stress1Chunk_sound StressBatch2.ok1 8128 (by decide))⟩,
  ⟨8129, .positive (stress1Chunk_sound StressBatch2.ok1 8129 (by decide))⟩,
  ⟨8130, .positive (stress1Chunk_sound StressBatch2.ok1 8130 (by decide))⟩,
  ⟨8131, .support (SupportBatch28.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok41 (by rfl) (by rfl))⟩,
  ⟨8132, .positive (stress1Chunk_sound StressBatch2.ok1 8132 (by decide))⟩,
  ⟨8133, .support (SupportBatch28.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok41 (by rfl) (by rfl))⟩,
  ⟨8134, .positive (stress1Chunk_sound StressBatch2.ok1 8134 (by decide))⟩,
  ⟨8135, .support (SupportBatch28.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok42 (by rfl) (by rfl))⟩,
  ⟨8136, .support (SupportBatch28.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok42 (by rfl) (by rfl))⟩,
  ⟨8137, .support (SupportBatch28.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok42 (by rfl) (by rfl))⟩,
  ⟨8138, .support (SupportBatch28.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok42 (by rfl) (by rfl))⟩,
  ⟨8139, .support (SupportBatch28.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok43 (by rfl) (by rfl))⟩,
  ⟨8140, .support (SupportBatch28.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok43 (by rfl) (by rfl))⟩,
  ⟨8143, .support (SupportBatch28.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok44 (by rfl) (by rfl))⟩,
  ⟨8144, .positive (stress1Chunk_sound StressBatch2.ok1 8144 (by decide))⟩,
  ⟨8146, .support (SupportBatch28.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok44 (by rfl) (by rfl))⟩,
  ⟨8147, .support (SupportBatch28.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok44 (by rfl) (by rfl))⟩,
  ⟨8148, .support (SupportBatch28.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok45 (by rfl) (by rfl))⟩,
  ⟨8149, .support (SupportBatch28.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok45 (by rfl) (by rfl))⟩,
  ⟨8150, .support (SupportBatch28.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok45 (by rfl) (by rfl))⟩,
  ⟨8151, .support (SupportBatch28.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok45 (by rfl) (by rfl))⟩,
  ⟨8152, .positive (stress1Chunk_sound StressBatch2.ok1 8152 (by decide))⟩,
  ⟨8153, .support (SupportBatch28.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok46 (by rfl) (by rfl))⟩,
  ⟨8154, .support (SupportBatch28.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok46 (by rfl) (by rfl))⟩,
  ⟨8155, .support (SupportBatch28.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok46 (by rfl) (by rfl))⟩,
  ⟨8156, .support (SupportBatch28.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok46 (by rfl) (by rfl))⟩,
  ⟨8158, .support (SupportBatch28.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok47 (by rfl) (by rfl))⟩,
  ⟨8159, .support (SupportBatch28.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok47 (by rfl) (by rfl))⟩,
  ⟨8161, .support (SupportBatch28.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok47 (by rfl) (by rfl))⟩,
  ⟨8162, .support (SupportBatch28.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok47 (by rfl) (by rfl))⟩,
  ⟨8164, .support (SupportBatch28.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok48 (by rfl) (by rfl))⟩,
  ⟨8165, .support (SupportBatch28.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok48 (by rfl) (by rfl))⟩,
  ⟨8167, .positive (stress1Chunk_sound StressBatch2.ok1 8167 (by decide))⟩,
  ⟨8168, .support (SupportBatch28.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok48 (by rfl) (by rfl))⟩,
  ⟨8169, .support (SupportBatch28.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok48 (by rfl) (by rfl))⟩,
  ⟨8170, .support (SupportBatch28.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok49 (by rfl) (by rfl))⟩,
  ⟨8174, .support (SupportBatch28.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok49 (by rfl) (by rfl))⟩,
  ⟨8175, .support (SupportBatch28.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok49 (by rfl) (by rfl))⟩,
  ⟨8180, .support (SupportBatch28.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok49 (by rfl) (by rfl))⟩,
  ⟨8182, .support (SupportBatch29.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok0 (by rfl) (by rfl))⟩,
  ⟨8184, .support (SupportBatch29.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok0 (by rfl) (by rfl))⟩,
  ⟨8185, .support (SupportBatch29.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok0 (by rfl) (by rfl))⟩,
  ⟨8186, .positive (stress1Chunk_sound StressBatch2.ok1 8186 (by decide))⟩,
  ⟨8187, .support (SupportBatch29.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok0 (by rfl) (by rfl))⟩,
  ⟨8188, .support (SupportBatch29.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok1 (by rfl) (by rfl))⟩,
  ⟨8189, .support (SupportBatch29.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok1 (by rfl) (by rfl))⟩,
  ⟨8190, .support (SupportBatch29.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok1 (by rfl) (by rfl))⟩,
  ⟨8191, .support (SupportBatch29.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok1 (by rfl) (by rfl))⟩,
  ⟨8192, .support (SupportBatch29.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok2 (by rfl) (by rfl))⟩,
  ⟨8193, .support (SupportBatch29.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok2 (by rfl) (by rfl))⟩,
  ⟨8194, .support (SupportBatch29.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok2 (by rfl) (by rfl))⟩,
  ⟨8195, .support (SupportBatch29.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok2 (by rfl) (by rfl))⟩,
  ⟨8196, .support (SupportBatch29.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok3 (by rfl) (by rfl))⟩,
  ⟨8197, .support (SupportBatch29.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok3 (by rfl) (by rfl))⟩,
  ⟨8198, .support (SupportBatch29.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok3 (by rfl) (by rfl))⟩,
  ⟨8199, .support (SupportBatch29.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok3 (by rfl) (by rfl))⟩,
  ⟨8200, .support (SupportBatch29.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok4 (by rfl) (by rfl))⟩,
  ⟨8201, .positive (stress1Chunk_sound StressBatch2.ok1 8201 (by decide))⟩]

theorem accepted : ∀ r ∈ Block120.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block120.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes120
