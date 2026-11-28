module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block88
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch28

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes88
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨13754, .support (SupportBatch28.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok32 (by rfl) (by rfl))⟩,
  ⟨13755, .support (SupportBatch28.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok32 (by rfl) (by rfl))⟩,
  ⟨13757, .support (SupportBatch28.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok32 (by rfl) (by rfl))⟩,
  ⟨13758, .support (SupportBatch28.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok33 (by rfl) (by rfl))⟩,
  ⟨13759, .support (SupportBatch28.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok33 (by rfl) (by rfl))⟩,
  ⟨13760, .support (SupportBatch28.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok33 (by rfl) (by rfl))⟩,
  ⟨13761, .support (SupportBatch28.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok33 (by rfl) (by rfl))⟩,
  ⟨13762, .support (SupportBatch28.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok34 (by rfl) (by rfl))⟩,
  ⟨13763, .support (SupportBatch28.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok34 (by rfl) (by rfl))⟩,
  ⟨13764, .support (SupportBatch28.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok34 (by rfl) (by rfl))⟩,
  ⟨13765, .support (SupportBatch28.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok34 (by rfl) (by rfl))⟩,
  ⟨13766, .support (SupportBatch28.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok35 (by rfl) (by rfl))⟩,
  ⟨13767, .support (SupportBatch28.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok35 (by rfl) (by rfl))⟩,
  ⟨13768, .support (SupportBatch28.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok35 (by rfl) (by rfl))⟩,
  ⟨13769, .support (SupportBatch28.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok35 (by rfl) (by rfl))⟩,
  ⟨13770, .support (SupportBatch28.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok36 (by rfl) (by rfl))⟩,
  ⟨13774, .support (SupportBatch28.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok36 (by rfl) (by rfl))⟩,
  ⟨13775, .support (SupportBatch28.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok36 (by rfl) (by rfl))⟩,
  ⟨13776, .support (SupportBatch28.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok36 (by rfl) (by rfl))⟩,
  ⟨13777, .support (SupportBatch28.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok37 (by rfl) (by rfl))⟩,
  ⟨13779, .support (SupportBatch28.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok37 (by rfl) (by rfl))⟩,
  ⟨13780, .support (SupportBatch28.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok37 (by rfl) (by rfl))⟩,
  ⟨13781, .support (SupportBatch28.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok37 (by rfl) (by rfl))⟩,
  ⟨13782, .support (SupportBatch28.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok38 (by rfl) (by rfl))⟩,
  ⟨13786, .support (SupportBatch28.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok38 (by rfl) (by rfl))⟩,
  ⟨13787, .support (SupportBatch28.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok38 (by rfl) (by rfl))⟩,
  ⟨13788, .support (SupportBatch28.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok38 (by rfl) (by rfl))⟩,
  ⟨13792, .support (SupportBatch28.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok39 (by rfl) (by rfl))⟩,
  ⟨13793, .support (SupportBatch28.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok39 (by rfl) (by rfl))⟩,
  ⟨13796, .support (SupportBatch28.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok39 (by rfl) (by rfl))⟩,
  ⟨13802, .support (SupportBatch28.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok39 (by rfl) (by rfl))⟩,
  ⟨13804, .support (SupportBatch28.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok40 (by rfl) (by rfl))⟩,
  ⟨13805, .support (SupportBatch28.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok40 (by rfl) (by rfl))⟩,
  ⟨13806, .support (SupportBatch28.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok40 (by rfl) (by rfl))⟩,
  ⟨13810, .support (SupportBatch28.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok41 (by rfl) (by rfl))⟩,
  ⟨13822, .support (SupportBatch28.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok41 (by rfl) (by rfl))⟩,
  ⟨13823, .support (SupportBatch28.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok41 (by rfl) (by rfl))⟩,
  ⟨13829, .support (SupportBatch28.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok41 (by rfl) (by rfl))⟩,
  ⟨13847, .support (SupportBatch28.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok42 (by rfl) (by rfl))⟩,
  ⟨13853, .support (SupportBatch28.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok42 (by rfl) (by rfl))⟩,
  ⟨13854, .support (SupportBatch28.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok42 (by rfl) (by rfl))⟩,
  ⟨13855, .support (SupportBatch28.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok42 (by rfl) (by rfl))⟩,
  ⟨13857, .support (SupportBatch28.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok43 (by rfl) (by rfl))⟩,
  ⟨13859, .support (SupportBatch28.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok43 (by rfl) (by rfl))⟩,
  ⟨13868, .support (SupportBatch28.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok43 (by rfl) (by rfl))⟩,
  ⟨13870, .support (SupportBatch28.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok43 (by rfl) (by rfl))⟩,
  ⟨13872, .positive (stress1Chunk_sound StressBatch2.ok1 13872 (by decide))⟩,
  ⟨13873, .support (SupportBatch28.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok44 (by rfl) (by rfl))⟩,
  ⟨13874, .support (SupportBatch28.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok44 (by rfl) (by rfl))⟩,
  ⟨13876, .support (SupportBatch28.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok44 (by rfl) (by rfl))⟩,
  ⟨13877, .positive (stress1Chunk_sound StressBatch2.ok1 13877 (by decide))⟩,
  ⟨13878, .support (SupportBatch28.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok44 (by rfl) (by rfl))⟩,
  ⟨13881, .support (SupportBatch28.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok45 (by rfl) (by rfl))⟩,
  ⟨13883, .positive (stress1Chunk_sound StressBatch2.ok1 13883 (by decide))⟩,
  ⟨13884, .support (SupportBatch28.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok45 (by rfl) (by rfl))⟩,
  ⟨13891, .support (SupportBatch28.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok46 (by rfl) (by rfl))⟩,
  ⟨13892, .support (SupportBatch28.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok46 (by rfl) (by rfl))⟩,
  ⟨13895, .support (SupportBatch28.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok46 (by rfl) (by rfl))⟩,
  ⟨13905, .support (SupportBatch28.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok47 (by rfl) (by rfl))⟩,
  ⟨13910, .support (SupportBatch28.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok47 (by rfl) (by rfl))⟩,
  ⟨13912, .support (SupportBatch28.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok47 (by rfl) (by rfl))⟩,
  ⟨13916, .support (SupportBatch28.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block88.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block88.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes88
