module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block203
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch57

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes203
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨36593, .support (SupportBatch57.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok30 (by rfl) (by rfl))⟩,
  ⟨36604, .support (SupportBatch57.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok31 (by rfl) (by rfl))⟩,
  ⟨36607, .support (SupportBatch57.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok31 (by rfl) (by rfl))⟩,
  ⟨36610, .positive (stress1Chunk_sound StressBatch2.ok6 36610 (by decide))⟩,
  ⟨36611, .support (SupportBatch57.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok32 (by rfl) (by rfl))⟩,
  ⟨36612, .support (SupportBatch57.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok32 (by rfl) (by rfl))⟩,
  ⟨36613, .support (SupportBatch57.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok32 (by rfl) (by rfl))⟩,
  ⟨36618, .support (SupportBatch57.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok33 (by rfl) (by rfl))⟩,
  ⟨36629, .support (SupportBatch57.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok34 (by rfl) (by rfl))⟩,
  ⟨36630, .support (SupportBatch57.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok34 (by rfl) (by rfl))⟩,
  ⟨36631, .positive (stress1Chunk_sound StressBatch2.ok7 36631 (by decide))⟩,
  ⟨36632, .positive (stress1Chunk_sound StressBatch2.ok7 36632 (by decide))⟩,
  ⟨36633, .support (SupportBatch57.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok34 (by rfl) (by rfl))⟩,
  ⟨36634, .support (SupportBatch57.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok34 (by rfl) (by rfl))⟩,
  ⟨36635, .support (SupportBatch57.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok35 (by rfl) (by rfl))⟩,
  ⟨36637, .support (SupportBatch57.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok35 (by rfl) (by rfl))⟩,
  ⟨36639, .support (SupportBatch57.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok35 (by rfl) (by rfl))⟩,
  ⟨36642, .support (SupportBatch57.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok36 (by rfl) (by rfl))⟩,
  ⟨36643, .positive (stress1Chunk_sound StressBatch2.ok7 36643 (by decide))⟩,
  ⟨36644, .support (SupportBatch57.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok36 (by rfl) (by rfl))⟩,
  ⟨36645, .support (SupportBatch57.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok36 (by rfl) (by rfl))⟩,
  ⟨36649, .positive (stress1Chunk_sound StressBatch2.ok7 36649 (by decide))⟩,
  ⟨36650, .support (SupportBatch57.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok37 (by rfl) (by rfl))⟩,
  ⟨36651, .support (SupportBatch57.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok37 (by rfl) (by rfl))⟩,
  ⟨36656, .support (SupportBatch57.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok38 (by rfl) (by rfl))⟩,
  ⟨36667, .support (SupportBatch57.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok38 (by rfl) (by rfl))⟩,
  ⟨36684, .support (SupportBatch57.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok40 (by rfl) (by rfl))⟩,
  ⟨36691, .support (SupportBatch57.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok41 (by rfl) (by rfl))⟩,
  ⟨36692, .support (SupportBatch57.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok41 (by rfl) (by rfl))⟩,
  ⟨36700, .support (SupportBatch57.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok42 (by rfl) (by rfl))⟩,
  ⟨36705, .support (SupportBatch57.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok42 (by rfl) (by rfl))⟩,
  ⟨36714, .support (SupportBatch57.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok42 (by rfl) (by rfl))⟩,
  ⟨36786, .support (SupportBatch57.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok43 (by rfl) (by rfl))⟩,
  ⟨36951, .support (SupportBatch57.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok44 (by rfl) (by rfl))⟩,
  ⟨37130, .positive (stress1Chunk_sound StressBatch2.ok7 37130 (by decide))⟩,
  ⟨37131, .positive (stress1Chunk_sound StressBatch2.ok7 37131 (by decide))⟩,
  ⟨37132, .positive (stress1Chunk_sound StressBatch2.ok7 37132 (by decide))⟩,
  ⟨37133, .positive (stress1Chunk_sound StressBatch2.ok7 37133 (by decide))⟩,
  ⟨37134, .support (SupportBatch57.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok44 (by rfl) (by rfl))⟩,
  ⟨37135, .support (SupportBatch57.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok45 (by rfl) (by rfl))⟩,
  ⟨37136, .support (SupportBatch57.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok45 (by rfl) (by rfl))⟩,
  ⟨37139, .positive (stress1Chunk_sound StressBatch2.ok7 37139 (by decide))⟩,
  ⟨37140, .positive (stress1Chunk_sound StressBatch2.ok7 37140 (by decide))⟩,
  ⟨37141, .support (SupportBatch57.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok45 (by rfl) (by rfl))⟩,
  ⟨37142, .positive (stress1Chunk_sound StressBatch2.ok7 37142 (by decide))⟩,
  ⟨37144, .support (SupportBatch57.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok45 (by rfl) (by rfl))⟩,
  ⟨37146, .positive (stress1Chunk_sound StressBatch2.ok7 37146 (by decide))⟩,
  ⟨37147, .positive (stress1Chunk_sound StressBatch2.ok7 37147 (by decide))⟩,
  ⟨37148, .positive (stress1Chunk_sound StressBatch2.ok7 37148 (by decide))⟩,
  ⟨37149, .support (SupportBatch57.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok46 (by rfl) (by rfl))⟩,
  ⟨37150, .support (SupportBatch57.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok46 (by rfl) (by rfl))⟩,
  ⟨37151, .support (SupportBatch57.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok46 (by rfl) (by rfl))⟩,
  ⟨37152, .support (SupportBatch57.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok46 (by rfl) (by rfl))⟩,
  ⟨37153, .positive (stress1Chunk_sound StressBatch2.ok7 37153 (by decide))⟩,
  ⟨37154, .positive (stress1Chunk_sound StressBatch2.ok7 37154 (by decide))⟩,
  ⟨37159, .support (SupportBatch57.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok47 (by rfl) (by rfl))⟩,
  ⟨37161, .support (SupportBatch57.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok47 (by rfl) (by rfl))⟩,
  ⟨37163, .positive (stress1Chunk_sound StressBatch2.ok7 37163 (by decide))⟩,
  ⟨37164, .support (SupportBatch57.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok47 (by rfl) (by rfl))⟩,
  ⟨37165, .support (SupportBatch57.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok47 (by rfl) (by rfl))⟩,
  ⟨37167, .support (SupportBatch57.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block203.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block203.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes203
