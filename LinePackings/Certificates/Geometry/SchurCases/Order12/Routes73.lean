module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block73
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch17

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes73
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5062, .support (SupportBatch17.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok36 (by rfl) (by rfl))⟩,
  ⟨5063, .support (SupportBatch17.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok36 (by rfl) (by rfl))⟩,
  ⟨5064, .positive (stress1Chunk_sound StressBatch1.ok5 5064 (by decide))⟩,
  ⟨5065, .support (SupportBatch17.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok37 (by rfl) (by rfl))⟩,
  ⟨5066, .support (SupportBatch17.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok37 (by rfl) (by rfl))⟩,
  ⟨5067, .support (SupportBatch17.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok37 (by rfl) (by rfl))⟩,
  ⟨5068, .support (SupportBatch17.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok37 (by rfl) (by rfl))⟩,
  ⟨5069, .support (SupportBatch17.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok38 (by rfl) (by rfl))⟩,
  ⟨5070, .support (SupportBatch17.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok38 (by rfl) (by rfl))⟩,
  ⟨5071, .support (SupportBatch17.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok38 (by rfl) (by rfl))⟩,
  ⟨5072, .support (SupportBatch17.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok38 (by rfl) (by rfl))⟩,
  ⟨5073, .support (SupportBatch17.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok39 (by rfl) (by rfl))⟩,
  ⟨5074, .support (SupportBatch17.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok39 (by rfl) (by rfl))⟩,
  ⟨5075, .support (SupportBatch17.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok39 (by rfl) (by rfl))⟩,
  ⟨5076, .support (SupportBatch17.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok39 (by rfl) (by rfl))⟩,
  ⟨5077, .support (SupportBatch17.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok40 (by rfl) (by rfl))⟩,
  ⟨5081, .positive (stress1Chunk_sound StressBatch1.ok5 5081 (by decide))⟩,
  ⟨5082, .support (SupportBatch17.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok40 (by rfl) (by rfl))⟩,
  ⟨5083, .positive (stress1Chunk_sound StressBatch1.ok5 5083 (by decide))⟩,
  ⟨5084, .positive (stress1Chunk_sound StressBatch1.ok5 5084 (by decide))⟩,
  ⟨5085, .support (SupportBatch17.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok40 (by rfl) (by rfl))⟩,
  ⟨5086, .support (SupportBatch17.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok40 (by rfl) (by rfl))⟩,
  ⟨5087, .support (SupportBatch17.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok41 (by rfl) (by rfl))⟩,
  ⟨5088, .support (SupportBatch17.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok41 (by rfl) (by rfl))⟩,
  ⟨5089, .support (SupportBatch17.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok41 (by rfl) (by rfl))⟩,
  ⟨5093, .support (SupportBatch17.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok42 (by rfl) (by rfl))⟩,
  ⟨5094, .support (SupportBatch17.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok42 (by rfl) (by rfl))⟩,
  ⟨5095, .support (SupportBatch17.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok43 (by rfl) (by rfl))⟩,
  ⟨5096, .support (SupportBatch17.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok43 (by rfl) (by rfl))⟩,
  ⟨5097, .support (SupportBatch17.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok43 (by rfl) (by rfl))⟩,
  ⟨5098, .support (SupportBatch17.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok43 (by rfl) (by rfl))⟩,
  ⟨5099, .support (SupportBatch17.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok44 (by rfl) (by rfl))⟩,
  ⟨5100, .support (SupportBatch17.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok44 (by rfl) (by rfl))⟩,
  ⟨5101, .support (SupportBatch17.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok44 (by rfl) (by rfl))⟩,
  ⟨5102, .support (SupportBatch17.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok44 (by rfl) (by rfl))⟩,
  ⟨5104, .positive (stress1Chunk_sound StressBatch1.ok5 5104 (by decide))⟩,
  ⟨5105, .support (SupportBatch17.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok45 (by rfl) (by rfl))⟩,
  ⟨5106, .positive (stress1Chunk_sound StressBatch1.ok5 5106 (by decide))⟩,
  ⟨5107, .support (SupportBatch17.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok45 (by rfl) (by rfl))⟩,
  ⟨5108, .support (SupportBatch17.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok45 (by rfl) (by rfl))⟩,
  ⟨5109, .support (SupportBatch17.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok45 (by rfl) (by rfl))⟩,
  ⟨5110, .support (SupportBatch17.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok46 (by rfl) (by rfl))⟩,
  ⟨5111, .support (SupportBatch17.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok46 (by rfl) (by rfl))⟩,
  ⟨5112, .support (SupportBatch17.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok46 (by rfl) (by rfl))⟩,
  ⟨5113, .support (SupportBatch17.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok46 (by rfl) (by rfl))⟩,
  ⟨5114, .support (SupportBatch17.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok47 (by rfl) (by rfl))⟩,
  ⟨5116, .support (SupportBatch17.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok47 (by rfl) (by rfl))⟩,
  ⟨5117, .support (SupportBatch17.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok47 (by rfl) (by rfl))⟩,
  ⟨5118, .support (SupportBatch17.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok48 (by rfl) (by rfl))⟩,
  ⟨5119, .support (SupportBatch17.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok48 (by rfl) (by rfl))⟩,
  ⟨5120, .support (SupportBatch17.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok48 (by rfl) (by rfl))⟩,
  ⟨5121, .positive (stress1Chunk_sound StressBatch1.ok5 5121 (by decide))⟩,
  ⟨5122, .positive (stress1Chunk_sound StressBatch1.ok5 5122 (by decide))⟩,
  ⟨5123, .positive (stress1Chunk_sound StressBatch1.ok5 5123 (by decide))⟩,
  ⟨5124, .support (SupportBatch17.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok48 (by rfl) (by rfl))⟩,
  ⟨5126, .support (SupportBatch17.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok49 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block73.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block73.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes73
