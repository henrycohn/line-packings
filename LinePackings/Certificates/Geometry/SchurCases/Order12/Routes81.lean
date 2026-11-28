module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block81
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch19

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes81
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5543, .support (SupportBatch19.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok35 (by rfl) (by rfl))⟩,
  ⟨5544, .support (SupportBatch19.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok36 (by rfl) (by rfl))⟩,
  ⟨5545, .support (SupportBatch19.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok36 (by rfl) (by rfl))⟩,
  ⟨5546, .support (SupportBatch19.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok36 (by rfl) (by rfl))⟩,
  ⟨5547, .support (SupportBatch19.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok36 (by rfl) (by rfl))⟩,
  ⟨5548, .support (SupportBatch19.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok37 (by rfl) (by rfl))⟩,
  ⟨5549, .support (SupportBatch19.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok37 (by rfl) (by rfl))⟩,
  ⟨5550, .support (SupportBatch19.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok37 (by rfl) (by rfl))⟩,
  ⟨5551, .support (SupportBatch19.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok37 (by rfl) (by rfl))⟩,
  ⟨5552, .support (SupportBatch19.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok38 (by rfl) (by rfl))⟩,
  ⟨5553, .support (SupportBatch19.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok38 (by rfl) (by rfl))⟩,
  ⟨5554, .support (SupportBatch19.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok38 (by rfl) (by rfl))⟩,
  ⟨5555, .support (SupportBatch19.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok38 (by rfl) (by rfl))⟩,
  ⟨5556, .support (SupportBatch19.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok39 (by rfl) (by rfl))⟩,
  ⟨5558, .support (SupportBatch19.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok39 (by rfl) (by rfl))⟩,
  ⟨5559, .support (SupportBatch19.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok39 (by rfl) (by rfl))⟩,
  ⟨5560, .support (SupportBatch19.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok40 (by rfl) (by rfl))⟩,
  ⟨5561, .support (SupportBatch19.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok40 (by rfl) (by rfl))⟩,
  ⟨5562, .support (SupportBatch19.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok40 (by rfl) (by rfl))⟩,
  ⟨5563, .support (SupportBatch19.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok40 (by rfl) (by rfl))⟩,
  ⟨5564, .support (SupportBatch19.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok41 (by rfl) (by rfl))⟩,
  ⟨5565, .support (SupportBatch19.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok41 (by rfl) (by rfl))⟩,
  ⟨5566, .support (SupportBatch19.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok41 (by rfl) (by rfl))⟩,
  ⟨5567, .support (SupportBatch19.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok41 (by rfl) (by rfl))⟩,
  ⟨5568, .support (SupportBatch19.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok42 (by rfl) (by rfl))⟩,
  ⟨5569, .support (SupportBatch19.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok42 (by rfl) (by rfl))⟩,
  ⟨5571, .support (SupportBatch19.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok42 (by rfl) (by rfl))⟩,
  ⟨5572, .support (SupportBatch19.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok43 (by rfl) (by rfl))⟩,
  ⟨5573, .support (SupportBatch19.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok43 (by rfl) (by rfl))⟩,
  ⟨5575, .support (SupportBatch19.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok43 (by rfl) (by rfl))⟩,
  ⟨5576, .positive (stress1Chunk_sound StressBatch1.ok8 5576 (by decide))⟩,
  ⟨5577, .positive (stress1Chunk_sound StressBatch1.ok8 5577 (by decide))⟩,
  ⟨5578, .support (SupportBatch19.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok43 (by rfl) (by rfl))⟩,
  ⟨5579, .support (SupportBatch19.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok44 (by rfl) (by rfl))⟩,
  ⟨5580, .support (SupportBatch19.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok44 (by rfl) (by rfl))⟩,
  ⟨5581, .support (SupportBatch19.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok44 (by rfl) (by rfl))⟩,
  ⟨5582, .support (SupportBatch19.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok44 (by rfl) (by rfl))⟩,
  ⟨5583, .support (SupportBatch19.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok45 (by rfl) (by rfl))⟩,
  ⟨5584, .support (SupportBatch19.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok45 (by rfl) (by rfl))⟩,
  ⟨5585, .support (SupportBatch19.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok45 (by rfl) (by rfl))⟩,
  ⟨5586, .support (SupportBatch19.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok45 (by rfl) (by rfl))⟩,
  ⟨5587, .support (SupportBatch19.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok46 (by rfl) (by rfl))⟩,
  ⟨5588, .support (SupportBatch19.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok46 (by rfl) (by rfl))⟩,
  ⟨5589, .support (SupportBatch19.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok46 (by rfl) (by rfl))⟩,
  ⟨5590, .support (SupportBatch19.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok46 (by rfl) (by rfl))⟩,
  ⟨5591, .support (SupportBatch19.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok47 (by rfl) (by rfl))⟩,
  ⟨5592, .support (SupportBatch19.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block81.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block81.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes81
