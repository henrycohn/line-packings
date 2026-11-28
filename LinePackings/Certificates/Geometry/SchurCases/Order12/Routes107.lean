module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block107
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch25

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes107
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7159, .support (SupportBatch25.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok28 (by rfl) (by rfl))⟩,
  ⟨7160, .support (SupportBatch25.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok28 (by rfl) (by rfl))⟩,
  ⟨7162, .support (SupportBatch25.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok29 (by rfl) (by rfl))⟩,
  ⟨7163, .support (SupportBatch25.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok29 (by rfl) (by rfl))⟩,
  ⟨7164, .support (SupportBatch25.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok29 (by rfl) (by rfl))⟩,
  ⟨7165, .support (SupportBatch25.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok29 (by rfl) (by rfl))⟩,
  ⟨7166, .support (SupportBatch25.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok30 (by rfl) (by rfl))⟩,
  ⟨7171, .support (SupportBatch25.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok30 (by rfl) (by rfl))⟩,
  ⟨7172, .positive (stress1Chunk_sound StressBatch1.ok12 7172 (by decide))⟩,
  ⟨7173, .support (SupportBatch25.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok30 (by rfl) (by rfl))⟩,
  ⟨7174, .support (SupportBatch25.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok30 (by rfl) (by rfl))⟩,
  ⟨7175, .support (SupportBatch25.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok31 (by rfl) (by rfl))⟩,
  ⟨7178, .support (SupportBatch25.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok31 (by rfl) (by rfl))⟩,
  ⟨7181, .positive (stress1Chunk_sound StressBatch1.ok12 7181 (by decide))⟩,
  ⟨7182, .support (SupportBatch25.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok32 (by rfl) (by rfl))⟩,
  ⟨7183, .positive (stress1Chunk_sound StressBatch1.ok12 7183 (by decide))⟩,
  ⟨7184, .support (SupportBatch25.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok32 (by rfl) (by rfl))⟩,
  ⟨7185, .support (SupportBatch25.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok33 (by rfl) (by rfl))⟩,
  ⟨7186, .support (SupportBatch25.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok33 (by rfl) (by rfl))⟩,
  ⟨7187, .support (SupportBatch25.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok33 (by rfl) (by rfl))⟩,
  ⟨7188, .positive (stress1Chunk_sound StressBatch1.ok13 7188 (by decide))⟩,
  ⟨7189, .support (SupportBatch25.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok33 (by rfl) (by rfl))⟩,
  ⟨7190, .support (SupportBatch25.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok34 (by rfl) (by rfl))⟩,
  ⟨7191, .support (SupportBatch25.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok34 (by rfl) (by rfl))⟩,
  ⟨7192, .support (SupportBatch25.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok34 (by rfl) (by rfl))⟩,
  ⟨7193, .support (SupportBatch25.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok34 (by rfl) (by rfl))⟩,
  ⟨7194, .support (SupportBatch25.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok35 (by rfl) (by rfl))⟩,
  ⟨7195, .positive (stress1Chunk_sound StressBatch1.ok13 7195 (by decide))⟩,
  ⟨7196, .support (SupportBatch25.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok35 (by rfl) (by rfl))⟩,
  ⟨7197, .support (SupportBatch25.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok35 (by rfl) (by rfl))⟩,
  ⟨7198, .support (SupportBatch25.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok35 (by rfl) (by rfl))⟩,
  ⟨7199, .support (SupportBatch25.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok36 (by rfl) (by rfl))⟩,
  ⟨7200, .support (SupportBatch25.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok36 (by rfl) (by rfl))⟩,
  ⟨7201, .support (SupportBatch25.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok36 (by rfl) (by rfl))⟩,
  ⟨7202, .support (SupportBatch25.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok36 (by rfl) (by rfl))⟩,
  ⟨7203, .support (SupportBatch25.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok37 (by rfl) (by rfl))⟩,
  ⟨7204, .support (SupportBatch25.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok37 (by rfl) (by rfl))⟩,
  ⟨7205, .support (SupportBatch25.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok37 (by rfl) (by rfl))⟩,
  ⟨7206, .support (SupportBatch25.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok37 (by rfl) (by rfl))⟩,
  ⟨7207, .support (SupportBatch25.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok38 (by rfl) (by rfl))⟩,
  ⟨7208, .support (SupportBatch25.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok38 (by rfl) (by rfl))⟩,
  ⟨7209, .support (SupportBatch25.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok38 (by rfl) (by rfl))⟩,
  ⟨7210, .support (SupportBatch25.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok38 (by rfl) (by rfl))⟩,
  ⟨7211, .support (SupportBatch25.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok39 (by rfl) (by rfl))⟩,
  ⟨7212, .support (SupportBatch25.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok39 (by rfl) (by rfl))⟩,
  ⟨7213, .support (SupportBatch25.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok39 (by rfl) (by rfl))⟩,
  ⟨7214, .support (SupportBatch25.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok39 (by rfl) (by rfl))⟩,
  ⟨7215, .support (SupportBatch25.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok40 (by rfl) (by rfl))⟩,
  ⟨7216, .support (SupportBatch25.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok40 (by rfl) (by rfl))⟩,
  ⟨7217, .support (SupportBatch25.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok40 (by rfl) (by rfl))⟩,
  ⟨7218, .support (SupportBatch25.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok40 (by rfl) (by rfl))⟩,
  ⟨7219, .support (SupportBatch25.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok41 (by rfl) (by rfl))⟩,
  ⟨7223, .support (SupportBatch25.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok41 (by rfl) (by rfl))⟩,
  ⟨7231, .support (SupportBatch25.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok43 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block107.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block107.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes107
