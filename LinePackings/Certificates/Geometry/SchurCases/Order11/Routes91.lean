module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block91
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch29

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes91
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨14288, .support (SupportBatch29.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok32 (by rfl) (by rfl))⟩,
  ⟨14290, .support (SupportBatch29.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok33 (by rfl) (by rfl))⟩,
  ⟨14292, .positive (stress1Chunk_sound StressBatch2.ok2 14292 (by decide))⟩,
  ⟨14293, .support (SupportBatch29.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok33 (by rfl) (by rfl))⟩,
  ⟨14294, .support (SupportBatch29.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok33 (by rfl) (by rfl))⟩,
  ⟨14295, .support (SupportBatch29.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok33 (by rfl) (by rfl))⟩,
  ⟨14296, .support (SupportBatch29.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok34 (by rfl) (by rfl))⟩,
  ⟨14297, .support (SupportBatch29.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok34 (by rfl) (by rfl))⟩,
  ⟨14299, .support (SupportBatch29.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok34 (by rfl) (by rfl))⟩,
  ⟨14300, .support (SupportBatch29.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok34 (by rfl) (by rfl))⟩,
  ⟨14301, .support (SupportBatch29.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok35 (by rfl) (by rfl))⟩,
  ⟨14303, .support (SupportBatch29.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok35 (by rfl) (by rfl))⟩,
  ⟨14304, .support (SupportBatch29.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok35 (by rfl) (by rfl))⟩,
  ⟨14305, .support (SupportBatch29.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok35 (by rfl) (by rfl))⟩,
  ⟨14307, .support (SupportBatch29.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok36 (by rfl) (by rfl))⟩,
  ⟨14308, .positive (stress1Chunk_sound StressBatch2.ok2 14308 (by decide))⟩,
  ⟨14309, .support (SupportBatch29.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok36 (by rfl) (by rfl))⟩,
  ⟨14310, .support (SupportBatch29.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok36 (by rfl) (by rfl))⟩,
  ⟨14311, .support (SupportBatch29.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok36 (by rfl) (by rfl))⟩,
  ⟨14312, .support (SupportBatch29.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok37 (by rfl) (by rfl))⟩,
  ⟨14313, .positive (stress1Chunk_sound StressBatch2.ok2 14313 (by decide))⟩,
  ⟨14314, .support (SupportBatch29.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok37 (by rfl) (by rfl))⟩,
  ⟨14315, .support (SupportBatch29.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok37 (by rfl) (by rfl))⟩,
  ⟨14317, .support (SupportBatch29.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok37 (by rfl) (by rfl))⟩,
  ⟨14319, .support (SupportBatch29.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok38 (by rfl) (by rfl))⟩,
  ⟨14320, .support (SupportBatch29.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok38 (by rfl) (by rfl))⟩,
  ⟨14321, .support (SupportBatch29.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok38 (by rfl) (by rfl))⟩,
  ⟨14323, .support (SupportBatch29.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok38 (by rfl) (by rfl))⟩,
  ⟨14324, .support (SupportBatch29.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok39 (by rfl) (by rfl))⟩,
  ⟨14325, .support (SupportBatch29.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok39 (by rfl) (by rfl))⟩,
  ⟨14326, .support (SupportBatch29.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok39 (by rfl) (by rfl))⟩,
  ⟨14327, .support (SupportBatch29.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok39 (by rfl) (by rfl))⟩,
  ⟨14330, .support (SupportBatch29.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok40 (by rfl) (by rfl))⟩,
  ⟨14331, .support (SupportBatch29.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok40 (by rfl) (by rfl))⟩,
  ⟨14332, .support (SupportBatch29.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok40 (by rfl) (by rfl))⟩,
  ⟨14333, .support (SupportBatch29.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok40 (by rfl) (by rfl))⟩,
  ⟨14334, .positive (stress1Chunk_sound StressBatch2.ok2 14334 (by decide))⟩,
  ⟨14335, .support (SupportBatch29.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok41 (by rfl) (by rfl))⟩,
  ⟨14336, .support (SupportBatch29.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok41 (by rfl) (by rfl))⟩,
  ⟨14337, .support (SupportBatch29.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok41 (by rfl) (by rfl))⟩,
  ⟨14338, .support (SupportBatch29.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok41 (by rfl) (by rfl))⟩,
  ⟨14339, .support (SupportBatch29.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok42 (by rfl) (by rfl))⟩,
  ⟨14340, .support (SupportBatch29.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok42 (by rfl) (by rfl))⟩,
  ⟨14341, .support (SupportBatch29.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok42 (by rfl) (by rfl))⟩,
  ⟨14342, .support (SupportBatch29.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok42 (by rfl) (by rfl))⟩,
  ⟨14343, .support (SupportBatch29.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok43 (by rfl) (by rfl))⟩,
  ⟨14345, .support (SupportBatch29.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok43 (by rfl) (by rfl))⟩,
  ⟨14346, .positive (stress1Chunk_sound StressBatch2.ok2 14346 (by decide))⟩,
  ⟨14348, .support (SupportBatch29.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok43 (by rfl) (by rfl))⟩,
  ⟨14349, .support (SupportBatch29.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok43 (by rfl) (by rfl))⟩,
  ⟨14351, .support (SupportBatch29.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok44 (by rfl) (by rfl))⟩,
  ⟨14352, .support (SupportBatch29.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok44 (by rfl) (by rfl))⟩,
  ⟨14353, .support (SupportBatch29.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok44 (by rfl) (by rfl))⟩,
  ⟨14357, .support (SupportBatch29.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok44 (by rfl) (by rfl))⟩,
  ⟨14358, .support (SupportBatch29.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok45 (by rfl) (by rfl))⟩,
  ⟨14359, .support (SupportBatch29.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok45 (by rfl) (by rfl))⟩,
  ⟨14360, .support (SupportBatch29.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok45 (by rfl) (by rfl))⟩,
  ⟨14361, .support (SupportBatch29.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok45 (by rfl) (by rfl))⟩,
  ⟨14365, .positive (stress1Chunk_sound StressBatch2.ok2 14365 (by decide))⟩,
  ⟨14367, .support (SupportBatch29.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok46 (by rfl) (by rfl))⟩,
  ⟨14368, .support (SupportBatch29.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok46 (by rfl) (by rfl))⟩,
  ⟨14369, .support (SupportBatch29.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok46 (by rfl) (by rfl))⟩,
  ⟨14370, .support (SupportBatch29.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok46 (by rfl) (by rfl))⟩,
  ⟨14371, .support (SupportBatch29.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok47 (by rfl) (by rfl))⟩,
  ⟨14372, .support (SupportBatch29.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok47 (by rfl) (by rfl))⟩,
  ⟨14373, .support (SupportBatch29.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok47 (by rfl) (by rfl))⟩,
  ⟨14374, .support (SupportBatch29.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok47 (by rfl) (by rfl))⟩,
  ⟨14376, .support (SupportBatch29.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block91.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block91.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes91
