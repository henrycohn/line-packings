module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block225
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch47
public import LinePackings.Certificates.Cases.Order12.SupportBatch48

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes225
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12871, .support (SupportBatch47.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok35 (by rfl) (by rfl))⟩,
  ⟨12875, .support (SupportBatch47.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok35 (by rfl) (by rfl))⟩,
  ⟨12876, .support (SupportBatch47.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok35 (by rfl) (by rfl))⟩,
  ⟨12877, .support (SupportBatch47.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok35 (by rfl) (by rfl))⟩,
  ⟨12880, .support (SupportBatch47.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok36 (by rfl) (by rfl))⟩,
  ⟨12883, .support (SupportBatch47.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok36 (by rfl) (by rfl))⟩,
  ⟨12884, .support (SupportBatch47.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok36 (by rfl) (by rfl))⟩,
  ⟨12885, .support (SupportBatch47.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok36 (by rfl) (by rfl))⟩,
  ⟨12886, .support (SupportBatch47.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok37 (by rfl) (by rfl))⟩,
  ⟨12887, .support (SupportBatch47.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok37 (by rfl) (by rfl))⟩,
  ⟨12888, .positive (stress1Chunk_sound StressBatch2.ok11 12888 (by decide))⟩,
  ⟨12889, .support (SupportBatch47.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok37 (by rfl) (by rfl))⟩,
  ⟨12890, .support (SupportBatch47.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok37 (by rfl) (by rfl))⟩,
  ⟨12891, .support (SupportBatch47.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok38 (by rfl) (by rfl))⟩,
  ⟨12892, .support (SupportBatch47.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok38 (by rfl) (by rfl))⟩,
  ⟨12893, .support (SupportBatch47.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok38 (by rfl) (by rfl))⟩,
  ⟨12894, .support (SupportBatch47.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok38 (by rfl) (by rfl))⟩,
  ⟨12895, .support (SupportBatch47.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok39 (by rfl) (by rfl))⟩,
  ⟨12896, .support (SupportBatch47.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok39 (by rfl) (by rfl))⟩,
  ⟨12897, .support (SupportBatch47.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok39 (by rfl) (by rfl))⟩,
  ⟨12900, .support (SupportBatch47.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok40 (by rfl) (by rfl))⟩,
  ⟨12901, .support (SupportBatch47.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok40 (by rfl) (by rfl))⟩,
  ⟨12903, .support (SupportBatch47.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok41 (by rfl) (by rfl))⟩,
  ⟨12909, .support (SupportBatch48.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok0 (by rfl) (by rfl))⟩,
  ⟨12915, .support (SupportBatch48.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok1 (by rfl) (by rfl))⟩,
  ⟨12919, .support (SupportBatch48.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok2 (by rfl) (by rfl))⟩,
  ⟨12920, .support (SupportBatch48.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok2 (by rfl) (by rfl))⟩,
  ⟨12921, .support (SupportBatch48.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok3 (by rfl) (by rfl))⟩,
  ⟨12922, .support (SupportBatch48.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok3 (by rfl) (by rfl))⟩,
  ⟨12923, .support (SupportBatch48.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok3 (by rfl) (by rfl))⟩,
  ⟨12924, .support (SupportBatch48.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok3 (by rfl) (by rfl))⟩,
  ⟨12925, .support (SupportBatch48.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok4 (by rfl) (by rfl))⟩,
  ⟨12927, .support (SupportBatch48.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok4 (by rfl) (by rfl))⟩,
  ⟨12928, .support (SupportBatch48.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok4 (by rfl) (by rfl))⟩,
  ⟨12929, .support (SupportBatch48.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok4 (by rfl) (by rfl))⟩,
  ⟨12930, .support (SupportBatch48.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok5 (by rfl) (by rfl))⟩,
  ⟨12931, .support (SupportBatch48.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok5 (by rfl) (by rfl))⟩,
  ⟨12932, .support (SupportBatch48.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok5 (by rfl) (by rfl))⟩,
  ⟨12933, .support (SupportBatch48.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok5 (by rfl) (by rfl))⟩,
  ⟨12934, .support (SupportBatch48.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok6 (by rfl) (by rfl))⟩,
  ⟨12935, .support (SupportBatch48.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok6 (by rfl) (by rfl))⟩,
  ⟨12936, .support (SupportBatch48.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok6 (by rfl) (by rfl))⟩,
  ⟨12937, .support (SupportBatch48.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok6 (by rfl) (by rfl))⟩,
  ⟨12938, .support (SupportBatch48.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block225.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block225.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes225
