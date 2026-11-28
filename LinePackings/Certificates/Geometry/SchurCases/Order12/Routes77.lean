module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block77
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch18

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes77
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5310, .support (SupportBatch18.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok35 (by rfl) (by rfl))⟩,
  ⟨5311, .support (SupportBatch18.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok36 (by rfl) (by rfl))⟩,
  ⟨5312, .support (SupportBatch18.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok36 (by rfl) (by rfl))⟩,
  ⟨5313, .support (SupportBatch18.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok36 (by rfl) (by rfl))⟩,
  ⟨5315, .support (SupportBatch18.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok36 (by rfl) (by rfl))⟩,
  ⟨5316, .support (SupportBatch18.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok37 (by rfl) (by rfl))⟩,
  ⟨5317, .support (SupportBatch18.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok37 (by rfl) (by rfl))⟩,
  ⟨5318, .support (SupportBatch18.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok37 (by rfl) (by rfl))⟩,
  ⟨5319, .support (SupportBatch18.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok37 (by rfl) (by rfl))⟩,
  ⟨5320, .support (SupportBatch18.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok38 (by rfl) (by rfl))⟩,
  ⟨5321, .positive (stress1Chunk_sound StressBatch1.ok7 5321 (by decide))⟩,
  ⟨5322, .support (SupportBatch18.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok38 (by rfl) (by rfl))⟩,
  ⟨5323, .support (SupportBatch18.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok38 (by rfl) (by rfl))⟩,
  ⟨5324, .support (SupportBatch18.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok38 (by rfl) (by rfl))⟩,
  ⟨5325, .support (SupportBatch18.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok39 (by rfl) (by rfl))⟩,
  ⟨5326, .support (SupportBatch18.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok39 (by rfl) (by rfl))⟩,
  ⟨5327, .support (SupportBatch18.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok39 (by rfl) (by rfl))⟩,
  ⟨5328, .support (SupportBatch18.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok39 (by rfl) (by rfl))⟩,
  ⟨5329, .support (SupportBatch18.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok40 (by rfl) (by rfl))⟩,
  ⟨5330, .support (SupportBatch18.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok40 (by rfl) (by rfl))⟩,
  ⟨5331, .support (SupportBatch18.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok40 (by rfl) (by rfl))⟩,
  ⟨5332, .support (SupportBatch18.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok40 (by rfl) (by rfl))⟩,
  ⟨5333, .support (SupportBatch18.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok41 (by rfl) (by rfl))⟩,
  ⟨5334, .support (SupportBatch18.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok41 (by rfl) (by rfl))⟩,
  ⟨5335, .support (SupportBatch18.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok41 (by rfl) (by rfl))⟩,
  ⟨5336, .support (SupportBatch18.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok41 (by rfl) (by rfl))⟩,
  ⟨5337, .support (SupportBatch18.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok42 (by rfl) (by rfl))⟩,
  ⟨5338, .support (SupportBatch18.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok42 (by rfl) (by rfl))⟩,
  ⟨5340, .support (SupportBatch18.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok42 (by rfl) (by rfl))⟩,
  ⟨5341, .support (SupportBatch18.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok42 (by rfl) (by rfl))⟩,
  ⟨5342, .support (SupportBatch18.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok43 (by rfl) (by rfl))⟩,
  ⟨5343, .support (SupportBatch18.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok43 (by rfl) (by rfl))⟩,
  ⟨5344, .support (SupportBatch18.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok43 (by rfl) (by rfl))⟩,
  ⟨5345, .support (SupportBatch18.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok43 (by rfl) (by rfl))⟩,
  ⟨5346, .support (SupportBatch18.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok44 (by rfl) (by rfl))⟩,
  ⟨5347, .support (SupportBatch18.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok44 (by rfl) (by rfl))⟩,
  ⟨5348, .positive (stress1Chunk_sound StressBatch1.ok7 5348 (by decide))⟩,
  ⟨5349, .support (SupportBatch18.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok44 (by rfl) (by rfl))⟩,
  ⟨5350, .positive (stress1Chunk_sound StressBatch1.ok7 5350 (by decide))⟩,
  ⟨5351, .positive (stress1Chunk_sound StressBatch1.ok7 5351 (by decide))⟩,
  ⟨5352, .support (SupportBatch18.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok44 (by rfl) (by rfl))⟩,
  ⟨5353, .support (SupportBatch18.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok45 (by rfl) (by rfl))⟩,
  ⟨5354, .support (SupportBatch18.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok45 (by rfl) (by rfl))⟩,
  ⟨5355, .support (SupportBatch18.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok45 (by rfl) (by rfl))⟩,
  ⟨5356, .support (SupportBatch18.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok45 (by rfl) (by rfl))⟩,
  ⟨5357, .support (SupportBatch18.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok46 (by rfl) (by rfl))⟩,
  ⟨5358, .support (SupportBatch18.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok46 (by rfl) (by rfl))⟩,
  ⟨5359, .support (SupportBatch18.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok46 (by rfl) (by rfl))⟩,
  ⟨5360, .support (SupportBatch18.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok46 (by rfl) (by rfl))⟩,
  ⟨5361, .support (SupportBatch18.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok47 (by rfl) (by rfl))⟩,
  ⟨5362, .support (SupportBatch18.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block77.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block77.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes77
