module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block81
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch26

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes81
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨12996, .support (SupportBatch26.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok31 (by rfl) (by rfl))⟩,
  ⟨12999, .support (SupportBatch26.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok31 (by rfl) (by rfl))⟩,
  ⟨13000, .support (SupportBatch26.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok31 (by rfl) (by rfl))⟩,
  ⟨13001, .support (SupportBatch26.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok31 (by rfl) (by rfl))⟩,
  ⟨13003, .positive (stress1Chunk_sound StressBatch1.ok14 13003 (by decide))⟩,
  ⟨13004, .support (SupportBatch26.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok32 (by rfl) (by rfl))⟩,
  ⟨13006, .support (SupportBatch26.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok32 (by rfl) (by rfl))⟩,
  ⟨13007, .support (SupportBatch26.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok32 (by rfl) (by rfl))⟩,
  ⟨13010, .positive (stress1Chunk_sound StressBatch1.ok14 13010 (by decide))⟩,
  ⟨13011, .support (SupportBatch26.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok32 (by rfl) (by rfl))⟩,
  ⟨13012, .positive (stress1Chunk_sound StressBatch1.ok14 13012 (by decide))⟩,
  ⟨13014, .support (SupportBatch26.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok33 (by rfl) (by rfl))⟩,
  ⟨13019, .support (SupportBatch26.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok33 (by rfl) (by rfl))⟩,
  ⟨13031, .support (SupportBatch26.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok33 (by rfl) (by rfl))⟩,
  ⟨13033, .positive (stress1Chunk_sound StressBatch1.ok14 13033 (by decide))⟩,
  ⟨13034, .support (SupportBatch26.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok33 (by rfl) (by rfl))⟩,
  ⟨13035, .support (SupportBatch26.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok34 (by rfl) (by rfl))⟩,
  ⟨13036, .support (SupportBatch26.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok34 (by rfl) (by rfl))⟩,
  ⟨13037, .support (SupportBatch26.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok34 (by rfl) (by rfl))⟩,
  ⟨13043, .support (SupportBatch26.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok34 (by rfl) (by rfl))⟩,
  ⟨13051, .support (SupportBatch26.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok35 (by rfl) (by rfl))⟩,
  ⟨13057, .support (SupportBatch26.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok35 (by rfl) (by rfl))⟩,
  ⟨13058, .support (SupportBatch26.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok35 (by rfl) (by rfl))⟩,
  ⟨13060, .support (SupportBatch26.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok35 (by rfl) (by rfl))⟩,
  ⟨13065, .support (SupportBatch26.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok36 (by rfl) (by rfl))⟩,
  ⟨13066, .support (SupportBatch26.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok36 (by rfl) (by rfl))⟩,
  ⟨13068, .support (SupportBatch26.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok36 (by rfl) (by rfl))⟩,
  ⟨13069, .positive (stress1Chunk_sound StressBatch1.ok14 13069 (by decide))⟩,
  ⟨13070, .support (SupportBatch26.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok36 (by rfl) (by rfl))⟩,
  ⟨13071, .support (SupportBatch26.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok37 (by rfl) (by rfl))⟩,
  ⟨13072, .support (SupportBatch26.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok37 (by rfl) (by rfl))⟩,
  ⟨13073, .support (SupportBatch26.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok37 (by rfl) (by rfl))⟩,
  ⟨13078, .support (SupportBatch26.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok37 (by rfl) (by rfl))⟩,
  ⟨13089, .positive (stress1Chunk_sound StressBatch1.ok14 13089 (by decide))⟩,
  ⟨13090, .support (SupportBatch26.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok39 (by rfl) (by rfl))⟩,
  ⟨13092, .positive (stress1Chunk_sound StressBatch1.ok14 13092 (by decide))⟩,
  ⟨13093, .support (SupportBatch26.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok39 (by rfl) (by rfl))⟩,
  ⟨13094, .support (SupportBatch26.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok39 (by rfl) (by rfl))⟩,
  ⟨13095, .support (SupportBatch26.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok40 (by rfl) (by rfl))⟩,
  ⟨13096, .support (SupportBatch26.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok40 (by rfl) (by rfl))⟩,
  ⟨13098, .support (SupportBatch26.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok40 (by rfl) (by rfl))⟩,
  ⟨13102, .support (SupportBatch26.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok41 (by rfl) (by rfl))⟩,
  ⟨13103, .positive (stress1Chunk_sound StressBatch1.ok14 13103 (by decide))⟩,
  ⟨13104, .support (SupportBatch26.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok41 (by rfl) (by rfl))⟩,
  ⟨13105, .support (SupportBatch26.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok41 (by rfl) (by rfl))⟩,
  ⟨13106, .support (SupportBatch26.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok41 (by rfl) (by rfl))⟩,
  ⟨13108, .support (SupportBatch26.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok42 (by rfl) (by rfl))⟩,
  ⟨13111, .support (SupportBatch26.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok42 (by rfl) (by rfl))⟩,
  ⟨13113, .support (SupportBatch26.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok42 (by rfl) (by rfl))⟩,
  ⟨13114, .support (SupportBatch26.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok43 (by rfl) (by rfl))⟩,
  ⟨13115, .support (SupportBatch26.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok43 (by rfl) (by rfl))⟩,
  ⟨13116, .support (SupportBatch26.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok43 (by rfl) (by rfl))⟩,
  ⟨13117, .support (SupportBatch26.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok43 (by rfl) (by rfl))⟩,
  ⟨13118, .support (SupportBatch26.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok44 (by rfl) (by rfl))⟩,
  ⟨13120, .support (SupportBatch26.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok44 (by rfl) (by rfl))⟩,
  ⟨13122, .positive (stress1Chunk_sound StressBatch2.ok0 13122 (by decide))⟩,
  ⟨13123, .support (SupportBatch26.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok44 (by rfl) (by rfl))⟩,
  ⟨13124, .positive (stress1Chunk_sound StressBatch2.ok0 13124 (by decide))⟩,
  ⟨13125, .support (SupportBatch26.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok44 (by rfl) (by rfl))⟩,
  ⟨13126, .support (SupportBatch26.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok45 (by rfl) (by rfl))⟩,
  ⟨13128, .support (SupportBatch26.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok45 (by rfl) (by rfl))⟩,
  ⟨13129, .support (SupportBatch26.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok45 (by rfl) (by rfl))⟩,
  ⟨13130, .support (SupportBatch26.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok45 (by rfl) (by rfl))⟩,
  ⟨13131, .support (SupportBatch26.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok46 (by rfl) (by rfl))⟩,
  ⟨13132, .positive (stress1Chunk_sound StressBatch2.ok0 13132 (by decide))⟩,
  ⟨13133, .support (SupportBatch26.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok46 (by rfl) (by rfl))⟩,
  ⟨13134, .support (SupportBatch26.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok46 (by rfl) (by rfl))⟩,
  ⟨13135, .support (SupportBatch26.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok46 (by rfl) (by rfl))⟩,
  ⟨13136, .support (SupportBatch26.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok47 (by rfl) (by rfl))⟩,
  ⟨13138, .positive (stress1Chunk_sound StressBatch2.ok0 13138 (by decide))⟩,
  ⟨13139, .support (SupportBatch26.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok47 (by rfl) (by rfl))⟩,
  ⟨13140, .support (SupportBatch26.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok47 (by rfl) (by rfl))⟩,
  ⟨13141, .support (SupportBatch26.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block81.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block81.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes81
