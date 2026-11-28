module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block84
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch27

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes84
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨13471, .support (SupportBatch27.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok31 (by rfl) (by rfl))⟩,
  ⟨13472, .support (SupportBatch27.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok31 (by rfl) (by rfl))⟩,
  ⟨13473, .support (SupportBatch27.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok31 (by rfl) (by rfl))⟩,
  ⟨13474, .support (SupportBatch27.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok32 (by rfl) (by rfl))⟩,
  ⟨13475, .support (SupportBatch27.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok32 (by rfl) (by rfl))⟩,
  ⟨13476, .support (SupportBatch27.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok32 (by rfl) (by rfl))⟩,
  ⟨13480, .support (SupportBatch27.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok32 (by rfl) (by rfl))⟩,
  ⟨13481, .support (SupportBatch27.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok33 (by rfl) (by rfl))⟩,
  ⟨13482, .support (SupportBatch27.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok33 (by rfl) (by rfl))⟩,
  ⟨13484, .positive (stress1Chunk_sound StressBatch2.ok1 13484 (by decide))⟩,
  ⟨13485, .support (SupportBatch27.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok33 (by rfl) (by rfl))⟩,
  ⟨13486, .positive (stress1Chunk_sound StressBatch2.ok1 13486 (by decide))⟩,
  ⟨13487, .support (SupportBatch27.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok33 (by rfl) (by rfl))⟩,
  ⟨13488, .support (SupportBatch27.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok34 (by rfl) (by rfl))⟩,
  ⟨13489, .support (SupportBatch27.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok34 (by rfl) (by rfl))⟩,
  ⟨13490, .support (SupportBatch27.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok34 (by rfl) (by rfl))⟩,
  ⟨13491, .support (SupportBatch27.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok34 (by rfl) (by rfl))⟩,
  ⟨13492, .support (SupportBatch27.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok35 (by rfl) (by rfl))⟩,
  ⟨13493, .support (SupportBatch27.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok35 (by rfl) (by rfl))⟩,
  ⟨13494, .support (SupportBatch27.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok35 (by rfl) (by rfl))⟩,
  ⟨13496, .support (SupportBatch27.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok35 (by rfl) (by rfl))⟩,
  ⟨13497, .support (SupportBatch27.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok36 (by rfl) (by rfl))⟩,
  ⟨13498, .support (SupportBatch27.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok36 (by rfl) (by rfl))⟩,
  ⟨13500, .support (SupportBatch27.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok36 (by rfl) (by rfl))⟩,
  ⟨13501, .support (SupportBatch27.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok36 (by rfl) (by rfl))⟩,
  ⟨13502, .support (SupportBatch27.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok37 (by rfl) (by rfl))⟩,
  ⟨13503, .support (SupportBatch27.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok37 (by rfl) (by rfl))⟩,
  ⟨13504, .support (SupportBatch27.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok37 (by rfl) (by rfl))⟩,
  ⟨13505, .support (SupportBatch27.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok37 (by rfl) (by rfl))⟩,
  ⟨13506, .support (SupportBatch27.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok38 (by rfl) (by rfl))⟩,
  ⟨13507, .support (SupportBatch27.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok38 (by rfl) (by rfl))⟩,
  ⟨13508, .support (SupportBatch27.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok38 (by rfl) (by rfl))⟩,
  ⟨13511, .support (SupportBatch27.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok38 (by rfl) (by rfl))⟩,
  ⟨13512, .support (SupportBatch27.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok39 (by rfl) (by rfl))⟩,
  ⟨13513, .support (SupportBatch27.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok39 (by rfl) (by rfl))⟩,
  ⟨13515, .support (SupportBatch27.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok39 (by rfl) (by rfl))⟩,
  ⟨13516, .support (SupportBatch27.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok39 (by rfl) (by rfl))⟩,
  ⟨13517, .support (SupportBatch27.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok40 (by rfl) (by rfl))⟩,
  ⟨13519, .support (SupportBatch27.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok40 (by rfl) (by rfl))⟩,
  ⟨13520, .support (SupportBatch27.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok40 (by rfl) (by rfl))⟩,
  ⟨13524, .support (SupportBatch27.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok40 (by rfl) (by rfl))⟩,
  ⟨13525, .support (SupportBatch27.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok41 (by rfl) (by rfl))⟩,
  ⟨13528, .support (SupportBatch27.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok41 (by rfl) (by rfl))⟩,
  ⟨13529, .support (SupportBatch27.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok41 (by rfl) (by rfl))⟩,
  ⟨13536, .positive (stress1Chunk_sound StressBatch2.ok1 13536 (by decide))⟩,
  ⟨13537, .support (SupportBatch27.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok41 (by rfl) (by rfl))⟩,
  ⟨13538, .support (SupportBatch27.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok42 (by rfl) (by rfl))⟩,
  ⟨13540, .support (SupportBatch27.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok42 (by rfl) (by rfl))⟩,
  ⟨13541, .positive (stress1Chunk_sound StressBatch2.ok1 13541 (by decide))⟩,
  ⟨13542, .support (SupportBatch27.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok42 (by rfl) (by rfl))⟩,
  ⟨13543, .support (SupportBatch27.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok42 (by rfl) (by rfl))⟩,
  ⟨13544, .support (SupportBatch27.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok43 (by rfl) (by rfl))⟩,
  ⟨13545, .support (SupportBatch27.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok43 (by rfl) (by rfl))⟩,
  ⟨13547, .support (SupportBatch27.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok43 (by rfl) (by rfl))⟩,
  ⟨13549, .support (SupportBatch27.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok43 (by rfl) (by rfl))⟩,
  ⟨13550, .support (SupportBatch27.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok44 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block84.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block84.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes84
