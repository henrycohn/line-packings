module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block158
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch35

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes158
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9895, .support (SupportBatch35.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok29 (by rfl) (by rfl))⟩,
  ⟨9896, .support (SupportBatch35.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok30 (by rfl) (by rfl))⟩,
  ⟨9897, .support (SupportBatch35.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok30 (by rfl) (by rfl))⟩,
  ⟨9899, .support (SupportBatch35.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok30 (by rfl) (by rfl))⟩,
  ⟨9900, .support (SupportBatch35.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok30 (by rfl) (by rfl))⟩,
  ⟨9901, .support (SupportBatch35.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok31 (by rfl) (by rfl))⟩,
  ⟨9902, .support (SupportBatch35.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok31 (by rfl) (by rfl))⟩,
  ⟨9903, .support (SupportBatch35.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok31 (by rfl) (by rfl))⟩,
  ⟨9904, .support (SupportBatch35.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok31 (by rfl) (by rfl))⟩,
  ⟨9905, .support (SupportBatch35.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok32 (by rfl) (by rfl))⟩,
  ⟨9906, .support (SupportBatch35.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok32 (by rfl) (by rfl))⟩,
  ⟨9907, .support (SupportBatch35.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok32 (by rfl) (by rfl))⟩,
  ⟨9908, .support (SupportBatch35.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok32 (by rfl) (by rfl))⟩,
  ⟨9909, .support (SupportBatch35.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok33 (by rfl) (by rfl))⟩,
  ⟨9911, .support (SupportBatch35.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok33 (by rfl) (by rfl))⟩,
  ⟨9912, .support (SupportBatch35.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok33 (by rfl) (by rfl))⟩,
  ⟨9916, .support (SupportBatch35.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok34 (by rfl) (by rfl))⟩,
  ⟨9919, .support (SupportBatch35.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok34 (by rfl) (by rfl))⟩,
  ⟨9920, .support (SupportBatch35.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok34 (by rfl) (by rfl))⟩,
  ⟨9921, .support (SupportBatch35.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok34 (by rfl) (by rfl))⟩,
  ⟨9922, .support (SupportBatch35.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok35 (by rfl) (by rfl))⟩,
  ⟨9924, .support (SupportBatch35.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok35 (by rfl) (by rfl))⟩,
  ⟨9925, .support (SupportBatch35.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok35 (by rfl) (by rfl))⟩,
  ⟨9926, .support (SupportBatch35.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok35 (by rfl) (by rfl))⟩,
  ⟨9927, .support (SupportBatch35.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok36 (by rfl) (by rfl))⟩,
  ⟨9928, .support (SupportBatch35.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok36 (by rfl) (by rfl))⟩,
  ⟨9929, .support (SupportBatch35.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok36 (by rfl) (by rfl))⟩,
  ⟨9930, .support (SupportBatch35.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok36 (by rfl) (by rfl))⟩,
  ⟨9931, .positive (stress1Chunk_sound StressBatch2.ok6 9931 (by decide))⟩,
  ⟨9932, .support (SupportBatch35.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok37 (by rfl) (by rfl))⟩,
  ⟨9933, .support (SupportBatch35.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok37 (by rfl) (by rfl))⟩,
  ⟨9934, .support (SupportBatch35.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok37 (by rfl) (by rfl))⟩,
  ⟨9935, .support (SupportBatch35.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok37 (by rfl) (by rfl))⟩,
  ⟨9936, .support (SupportBatch35.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok38 (by rfl) (by rfl))⟩,
  ⟨9937, .support (SupportBatch35.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok38 (by rfl) (by rfl))⟩,
  ⟨9938, .support (SupportBatch35.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok38 (by rfl) (by rfl))⟩,
  ⟨9939, .support (SupportBatch35.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok38 (by rfl) (by rfl))⟩,
  ⟨9940, .support (SupportBatch35.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok39 (by rfl) (by rfl))⟩,
  ⟨9941, .support (SupportBatch35.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok39 (by rfl) (by rfl))⟩,
  ⟨9942, .support (SupportBatch35.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok39 (by rfl) (by rfl))⟩,
  ⟨9943, .positive (stress1Chunk_sound StressBatch2.ok6 9943 (by decide))⟩,
  ⟨9944, .support (SupportBatch35.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok39 (by rfl) (by rfl))⟩,
  ⟨9945, .support (SupportBatch35.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok40 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block158.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block158.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes158
