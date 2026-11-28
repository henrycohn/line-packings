module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block129
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch30

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes129
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8673, .support (SupportBatch30.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok36 (by rfl) (by rfl))⟩,
  ⟨8674, .support (SupportBatch30.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok37 (by rfl) (by rfl))⟩,
  ⟨8675, .support (SupportBatch30.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok37 (by rfl) (by rfl))⟩,
  ⟨8676, .support (SupportBatch30.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok37 (by rfl) (by rfl))⟩,
  ⟨8677, .support (SupportBatch30.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok37 (by rfl) (by rfl))⟩,
  ⟨8678, .support (SupportBatch30.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok38 (by rfl) (by rfl))⟩,
  ⟨8679, .support (SupportBatch30.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok38 (by rfl) (by rfl))⟩,
  ⟨8680, .support (SupportBatch30.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok38 (by rfl) (by rfl))⟩,
  ⟨8682, .support (SupportBatch30.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok38 (by rfl) (by rfl))⟩,
  ⟨8683, .support (SupportBatch30.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok39 (by rfl) (by rfl))⟩,
  ⟨8684, .support (SupportBatch30.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok39 (by rfl) (by rfl))⟩,
  ⟨8685, .support (SupportBatch30.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok39 (by rfl) (by rfl))⟩,
  ⟨8686, .support (SupportBatch30.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok39 (by rfl) (by rfl))⟩,
  ⟨8687, .support (SupportBatch30.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok40 (by rfl) (by rfl))⟩,
  ⟨8689, .support (SupportBatch30.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok40 (by rfl) (by rfl))⟩,
  ⟨8690, .support (SupportBatch30.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok40 (by rfl) (by rfl))⟩,
  ⟨8691, .positive (stress1Chunk_sound StressBatch2.ok4 8691 (by decide))⟩,
  ⟨8692, .support (SupportBatch30.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok40 (by rfl) (by rfl))⟩,
  ⟨8693, .support (SupportBatch30.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok41 (by rfl) (by rfl))⟩,
  ⟨8694, .support (SupportBatch30.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok41 (by rfl) (by rfl))⟩,
  ⟨8695, .support (SupportBatch30.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok41 (by rfl) (by rfl))⟩,
  ⟨8696, .support (SupportBatch30.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok41 (by rfl) (by rfl))⟩,
  ⟨8697, .support (SupportBatch30.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok42 (by rfl) (by rfl))⟩,
  ⟨8698, .support (SupportBatch30.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok42 (by rfl) (by rfl))⟩,
  ⟨8700, .support (SupportBatch30.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok42 (by rfl) (by rfl))⟩,
  ⟨8701, .support (SupportBatch30.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok42 (by rfl) (by rfl))⟩,
  ⟨8702, .support (SupportBatch30.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok43 (by rfl) (by rfl))⟩,
  ⟨8703, .support (SupportBatch30.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok43 (by rfl) (by rfl))⟩,
  ⟨8704, .support (SupportBatch30.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok43 (by rfl) (by rfl))⟩,
  ⟨8705, .support (SupportBatch30.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok43 (by rfl) (by rfl))⟩,
  ⟨8706, .support (SupportBatch30.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok44 (by rfl) (by rfl))⟩,
  ⟨8707, .support (SupportBatch30.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok44 (by rfl) (by rfl))⟩,
  ⟨8708, .support (SupportBatch30.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok44 (by rfl) (by rfl))⟩,
  ⟨8709, .support (SupportBatch30.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok44 (by rfl) (by rfl))⟩,
  ⟨8710, .support (SupportBatch30.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok45 (by rfl) (by rfl))⟩,
  ⟨8711, .support (SupportBatch30.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok45 (by rfl) (by rfl))⟩,
  ⟨8712, .support (SupportBatch30.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok45 (by rfl) (by rfl))⟩,
  ⟨8713, .support (SupportBatch30.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok45 (by rfl) (by rfl))⟩,
  ⟨8714, .support (SupportBatch30.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok46 (by rfl) (by rfl))⟩,
  ⟨8715, .support (SupportBatch30.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok46 (by rfl) (by rfl))⟩,
  ⟨8716, .positive (stress1Chunk_sound StressBatch2.ok4 8716 (by decide))⟩,
  ⟨8717, .support (SupportBatch30.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok46 (by rfl) (by rfl))⟩,
  ⟨8718, .positive (stress1Chunk_sound StressBatch2.ok4 8718 (by decide))⟩,
  ⟨8719, .support (SupportBatch30.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok46 (by rfl) (by rfl))⟩,
  ⟨8720, .support (SupportBatch30.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok47 (by rfl) (by rfl))⟩,
  ⟨8721, .support (SupportBatch30.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block129.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block129.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes129
