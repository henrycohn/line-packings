module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block132
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch40

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes132
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨17834, .support (SupportBatch40.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok30 (by rfl) (by rfl))⟩,
  ⟨17835, .support (SupportBatch40.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok30 (by rfl) (by rfl))⟩,
  ⟨17837, .support (SupportBatch40.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok31 (by rfl) (by rfl))⟩,
  ⟨17838, .support (SupportBatch40.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok31 (by rfl) (by rfl))⟩,
  ⟨17840, .support (SupportBatch40.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok31 (by rfl) (by rfl))⟩,
  ⟨17842, .support (SupportBatch40.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok31 (by rfl) (by rfl))⟩,
  ⟨17855, .support (SupportBatch40.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok32 (by rfl) (by rfl))⟩,
  ⟨17856, .support (SupportBatch40.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok32 (by rfl) (by rfl))⟩,
  ⟨17857, .support (SupportBatch40.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok32 (by rfl) (by rfl))⟩,
  ⟨17858, .support (SupportBatch40.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok32 (by rfl) (by rfl))⟩,
  ⟨17867, .support (SupportBatch40.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok33 (by rfl) (by rfl))⟩,
  ⟨17868, .support (SupportBatch40.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok33 (by rfl) (by rfl))⟩,
  ⟨17870, .support (SupportBatch40.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok33 (by rfl) (by rfl))⟩,
  ⟨17878, .support (SupportBatch40.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok33 (by rfl) (by rfl))⟩,
  ⟨17879, .support (SupportBatch40.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok34 (by rfl) (by rfl))⟩,
  ⟨17882, .support (SupportBatch40.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok34 (by rfl) (by rfl))⟩,
  ⟨17883, .positive (stress1Chunk_sound StressBatch2.ok5 17883 (by decide))⟩,
  ⟨17884, .support (SupportBatch40.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok34 (by rfl) (by rfl))⟩,
  ⟨17885, .support (SupportBatch40.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok34 (by rfl) (by rfl))⟩,
  ⟨17887, .support (SupportBatch40.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok35 (by rfl) (by rfl))⟩,
  ⟨17888, .support (SupportBatch40.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok35 (by rfl) (by rfl))⟩,
  ⟨17890, .support (SupportBatch40.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok35 (by rfl) (by rfl))⟩,
  ⟨17891, .support (SupportBatch40.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok35 (by rfl) (by rfl))⟩,
  ⟨17892, .support (SupportBatch40.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok36 (by rfl) (by rfl))⟩,
  ⟨17893, .support (SupportBatch40.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok36 (by rfl) (by rfl))⟩,
  ⟨17895, .positive (stress1Chunk_sound StressBatch2.ok5 17895 (by decide))⟩,
  ⟨17896, .support (SupportBatch40.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok36 (by rfl) (by rfl))⟩,
  ⟨17897, .support (SupportBatch40.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok36 (by rfl) (by rfl))⟩,
  ⟨17898, .support (SupportBatch40.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok37 (by rfl) (by rfl))⟩,
  ⟨17902, .support (SupportBatch40.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok37 (by rfl) (by rfl))⟩,
  ⟨17904, .support (SupportBatch40.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok37 (by rfl) (by rfl))⟩,
  ⟨17906, .support (SupportBatch40.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok37 (by rfl) (by rfl))⟩,
  ⟨17907, .support (SupportBatch40.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok38 (by rfl) (by rfl))⟩,
  ⟨17909, .support (SupportBatch40.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok38 (by rfl) (by rfl))⟩,
  ⟨17910, .support (SupportBatch40.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok38 (by rfl) (by rfl))⟩,
  ⟨17911, .support (SupportBatch40.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok38 (by rfl) (by rfl))⟩,
  ⟨17912, .support (SupportBatch40.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok39 (by rfl) (by rfl))⟩,
  ⟨17913, .support (SupportBatch40.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok39 (by rfl) (by rfl))⟩,
  ⟨17914, .support (SupportBatch40.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok39 (by rfl) (by rfl))⟩,
  ⟨17915, .support (SupportBatch40.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok39 (by rfl) (by rfl))⟩,
  ⟨17917, .support (SupportBatch40.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok40 (by rfl) (by rfl))⟩,
  ⟨17918, .support (SupportBatch40.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok40 (by rfl) (by rfl))⟩,
  ⟨17920, .support (SupportBatch40.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok40 (by rfl) (by rfl))⟩,
  ⟨17922, .support (SupportBatch40.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok40 (by rfl) (by rfl))⟩,
  ⟨17923, .support (SupportBatch40.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok41 (by rfl) (by rfl))⟩,
  ⟨17926, .support (SupportBatch40.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok41 (by rfl) (by rfl))⟩,
  ⟨17938, .support (SupportBatch40.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok41 (by rfl) (by rfl))⟩,
  ⟨17951, .support (SupportBatch40.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok41 (by rfl) (by rfl))⟩,
  ⟨17955, .support (SupportBatch40.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok42 (by rfl) (by rfl))⟩,
  ⟨17956, .support (SupportBatch40.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok42 (by rfl) (by rfl))⟩,
  ⟨17957, .support (SupportBatch40.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok42 (by rfl) (by rfl))⟩,
  ⟨17960, .support (SupportBatch40.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok42 (by rfl) (by rfl))⟩,
  ⟨17962, .support (SupportBatch40.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok43 (by rfl) (by rfl))⟩,
  ⟨17963, .support (SupportBatch40.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok43 (by rfl) (by rfl))⟩,
  ⟨17964, .support (SupportBatch40.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok43 (by rfl) (by rfl))⟩,
  ⟨17965, .support (SupportBatch40.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok43 (by rfl) (by rfl))⟩,
  ⟨17967, .support (SupportBatch40.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok44 (by rfl) (by rfl))⟩,
  ⟨17969, .support (SupportBatch40.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok44 (by rfl) (by rfl))⟩,
  ⟨17971, .support (SupportBatch40.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok44 (by rfl) (by rfl))⟩,
  ⟨17975, .support (SupportBatch40.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok44 (by rfl) (by rfl))⟩,
  ⟨17977, .positive (stress1Chunk_sound StressBatch2.ok5 17977 (by decide))⟩,
  ⟨17978, .support (SupportBatch40.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok45 (by rfl) (by rfl))⟩,
  ⟨17979, .support (SupportBatch40.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok45 (by rfl) (by rfl))⟩,
  ⟨17988, .support (SupportBatch40.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok45 (by rfl) (by rfl))⟩,
  ⟨17992, .support (SupportBatch40.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok46 (by rfl) (by rfl))⟩,
  ⟨18006, .support (SupportBatch40.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok46 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block132.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block132.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes132
