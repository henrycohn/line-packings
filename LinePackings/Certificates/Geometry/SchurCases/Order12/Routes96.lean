module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block96
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch22

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes96
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6290, .support (SupportBatch22.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok36 (by rfl) (by rfl))⟩,
  ⟨6291, .support (SupportBatch22.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok37 (by rfl) (by rfl))⟩,
  ⟨6293, .support (SupportBatch22.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok37 (by rfl) (by rfl))⟩,
  ⟨6300, .support (SupportBatch22.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok37 (by rfl) (by rfl))⟩,
  ⟨6301, .support (SupportBatch22.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok37 (by rfl) (by rfl))⟩,
  ⟨6302, .support (SupportBatch22.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok38 (by rfl) (by rfl))⟩,
  ⟨6303, .support (SupportBatch22.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok38 (by rfl) (by rfl))⟩,
  ⟨6304, .support (SupportBatch22.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok38 (by rfl) (by rfl))⟩,
  ⟨6305, .support (SupportBatch22.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok38 (by rfl) (by rfl))⟩,
  ⟨6306, .support (SupportBatch22.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok39 (by rfl) (by rfl))⟩,
  ⟨6307, .support (SupportBatch22.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok39 (by rfl) (by rfl))⟩,
  ⟨6308, .support (SupportBatch22.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok39 (by rfl) (by rfl))⟩,
  ⟨6310, .support (SupportBatch22.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok39 (by rfl) (by rfl))⟩,
  ⟨6311, .support (SupportBatch22.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok40 (by rfl) (by rfl))⟩,
  ⟨6312, .support (SupportBatch22.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok40 (by rfl) (by rfl))⟩,
  ⟨6314, .support (SupportBatch22.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok40 (by rfl) (by rfl))⟩,
  ⟨6315, .support (SupportBatch22.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok40 (by rfl) (by rfl))⟩,
  ⟨6316, .support (SupportBatch22.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok41 (by rfl) (by rfl))⟩,
  ⟨6318, .support (SupportBatch22.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok41 (by rfl) (by rfl))⟩,
  ⟨6319, .support (SupportBatch22.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok41 (by rfl) (by rfl))⟩,
  ⟨6321, .support (SupportBatch22.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok41 (by rfl) (by rfl))⟩,
  ⟨6323, .support (SupportBatch22.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok42 (by rfl) (by rfl))⟩,
  ⟨6324, .support (SupportBatch22.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok42 (by rfl) (by rfl))⟩,
  ⟨6325, .support (SupportBatch22.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok42 (by rfl) (by rfl))⟩,
  ⟨6326, .support (SupportBatch22.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok42 (by rfl) (by rfl))⟩,
  ⟨6328, .support (SupportBatch22.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok43 (by rfl) (by rfl))⟩,
  ⟨6329, .support (SupportBatch22.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok43 (by rfl) (by rfl))⟩,
  ⟨6330, .support (SupportBatch22.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok43 (by rfl) (by rfl))⟩,
  ⟨6331, .support (SupportBatch22.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok43 (by rfl) (by rfl))⟩,
  ⟨6333, .support (SupportBatch22.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok44 (by rfl) (by rfl))⟩,
  ⟨6335, .support (SupportBatch22.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok44 (by rfl) (by rfl))⟩,
  ⟨6340, .support (SupportBatch22.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok44 (by rfl) (by rfl))⟩,
  ⟨6341, .support (SupportBatch22.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok44 (by rfl) (by rfl))⟩,
  ⟨6345, .support (SupportBatch22.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok45 (by rfl) (by rfl))⟩,
  ⟨6346, .support (SupportBatch22.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok45 (by rfl) (by rfl))⟩,
  ⟨6348, .support (SupportBatch22.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok45 (by rfl) (by rfl))⟩,
  ⟨6349, .positive (stress1Chunk_sound StressBatch1.ok10 6349 (by decide))⟩,
  ⟨6350, .support (SupportBatch22.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok45 (by rfl) (by rfl))⟩,
  ⟨6353, .support (SupportBatch22.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok46 (by rfl) (by rfl))⟩,
  ⟨6354, .support (SupportBatch22.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok46 (by rfl) (by rfl))⟩,
  ⟨6359, .support (SupportBatch22.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok46 (by rfl) (by rfl))⟩,
  ⟨6368, .support (SupportBatch22.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok46 (by rfl) (by rfl))⟩,
  ⟨6369, .support (SupportBatch22.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok47 (by rfl) (by rfl))⟩,
  ⟨6373, .positive (stress1Chunk_sound StressBatch1.ok10 6373 (by decide))⟩,
  ⟨6374, .support (SupportBatch22.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok48 (by rfl) (by rfl))⟩,
  ⟨6375, .support (SupportBatch22.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block96.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block96.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes96
