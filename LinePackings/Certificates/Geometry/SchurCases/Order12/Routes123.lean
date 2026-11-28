module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block123
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch29

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes123
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8393, .support (SupportBatch29.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok35 (by rfl) (by rfl))⟩,
  ⟨8394, .support (SupportBatch29.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok35 (by rfl) (by rfl))⟩,
  ⟨8395, .support (SupportBatch29.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok35 (by rfl) (by rfl))⟩,
  ⟨8396, .support (SupportBatch29.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok35 (by rfl) (by rfl))⟩,
  ⟨8397, .support (SupportBatch29.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok36 (by rfl) (by rfl))⟩,
  ⟨8398, .support (SupportBatch29.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok36 (by rfl) (by rfl))⟩,
  ⟨8402, .support (SupportBatch29.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok36 (by rfl) (by rfl))⟩,
  ⟨8403, .support (SupportBatch29.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok36 (by rfl) (by rfl))⟩,
  ⟨8404, .support (SupportBatch29.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok37 (by rfl) (by rfl))⟩,
  ⟨8405, .support (SupportBatch29.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok37 (by rfl) (by rfl))⟩,
  ⟨8407, .support (SupportBatch29.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok37 (by rfl) (by rfl))⟩,
  ⟨8408, .support (SupportBatch29.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok37 (by rfl) (by rfl))⟩,
  ⟨8409, .positive (stress1Chunk_sound StressBatch2.ok3 8409 (by decide))⟩,
  ⟨8411, .positive (stress1Chunk_sound StressBatch2.ok3 8411 (by decide))⟩,
  ⟨8412, .positive (stress1Chunk_sound StressBatch2.ok3 8412 (by decide))⟩,
  ⟨8413, .positive (stress1Chunk_sound StressBatch2.ok3 8413 (by decide))⟩,
  ⟨8414, .positive (stress1Chunk_sound StressBatch2.ok3 8414 (by decide))⟩,
  ⟨8415, .positive (stress1Chunk_sound StressBatch2.ok3 8415 (by decide))⟩,
  ⟨8416, .positive (stress1Chunk_sound StressBatch2.ok3 8416 (by decide))⟩,
  ⟨8417, .support (SupportBatch29.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok38 (by rfl) (by rfl))⟩,
  ⟨8418, .support (SupportBatch29.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok38 (by rfl) (by rfl))⟩,
  ⟨8419, .support (SupportBatch29.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok38 (by rfl) (by rfl))⟩,
  ⟨8420, .support (SupportBatch29.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok39 (by rfl) (by rfl))⟩,
  ⟨8421, .support (SupportBatch29.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok39 (by rfl) (by rfl))⟩,
  ⟨8422, .positive (stress1Chunk_sound StressBatch2.ok4 8422 (by decide))⟩,
  ⟨8423, .support (SupportBatch29.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok39 (by rfl) (by rfl))⟩,
  ⟨8424, .support (SupportBatch29.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok39 (by rfl) (by rfl))⟩,
  ⟨8425, .positive (stress1Chunk_sound StressBatch2.ok4 8425 (by decide))⟩,
  ⟨8426, .positive (stress1Chunk_sound StressBatch2.ok4 8426 (by decide))⟩,
  ⟨8427, .support (SupportBatch29.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok40 (by rfl) (by rfl))⟩,
  ⟨8428, .support (SupportBatch29.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok40 (by rfl) (by rfl))⟩,
  ⟨8429, .support (SupportBatch29.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok40 (by rfl) (by rfl))⟩,
  ⟨8430, .support (SupportBatch29.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok40 (by rfl) (by rfl))⟩,
  ⟨8431, .support (SupportBatch29.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok41 (by rfl) (by rfl))⟩,
  ⟨8432, .support (SupportBatch29.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok41 (by rfl) (by rfl))⟩,
  ⟨8433, .positive (stress1Chunk_sound StressBatch2.ok4 8433 (by decide))⟩,
  ⟨8435, .positive (stress1Chunk_sound StressBatch2.ok4 8435 (by decide))⟩,
  ⟨8436, .support (SupportBatch29.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok41 (by rfl) (by rfl))⟩,
  ⟨8437, .support (SupportBatch29.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok42 (by rfl) (by rfl))⟩,
  ⟨8438, .support (SupportBatch29.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok42 (by rfl) (by rfl))⟩,
  ⟨8439, .support (SupportBatch29.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok42 (by rfl) (by rfl))⟩,
  ⟨8440, .support (SupportBatch29.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok42 (by rfl) (by rfl))⟩,
  ⟨8444, .support (SupportBatch29.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok43 (by rfl) (by rfl))⟩,
  ⟨8445, .support (SupportBatch29.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok43 (by rfl) (by rfl))⟩,
  ⟨8446, .support (SupportBatch29.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok43 (by rfl) (by rfl))⟩,
  ⟨8447, .positive (stress1Chunk_sound StressBatch2.ok4 8447 (by decide))⟩,
  ⟨8448, .support (SupportBatch29.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok43 (by rfl) (by rfl))⟩,
  ⟨8449, .positive (stress1Chunk_sound StressBatch2.ok4 8449 (by decide))⟩,
  ⟨8450, .support (SupportBatch29.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok44 (by rfl) (by rfl))⟩,
  ⟨8452, .support (SupportBatch29.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok44 (by rfl) (by rfl))⟩,
  ⟨8453, .support (SupportBatch29.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok44 (by rfl) (by rfl))⟩,
  ⟨8454, .support (SupportBatch29.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok44 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block123.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block123.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes123
