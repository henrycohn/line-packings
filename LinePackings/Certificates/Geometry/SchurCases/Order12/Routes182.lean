module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block182
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch39

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes182
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10908, .support (SupportBatch39.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok37 (by rfl) (by rfl))⟩,
  ⟨10909, .support (SupportBatch39.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok37 (by rfl) (by rfl))⟩,
  ⟨10910, .support (SupportBatch39.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok37 (by rfl) (by rfl))⟩,
  ⟨10911, .support (SupportBatch39.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok38 (by rfl) (by rfl))⟩,
  ⟨10913, .support (SupportBatch39.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok38 (by rfl) (by rfl))⟩,
  ⟨10914, .support (SupportBatch39.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok38 (by rfl) (by rfl))⟩,
  ⟨10916, .support (SupportBatch39.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok38 (by rfl) (by rfl))⟩,
  ⟨10917, .support (SupportBatch39.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok39 (by rfl) (by rfl))⟩,
  ⟨10918, .support (SupportBatch39.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok39 (by rfl) (by rfl))⟩,
  ⟨10919, .support (SupportBatch39.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok39 (by rfl) (by rfl))⟩,
  ⟨10920, .support (SupportBatch39.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok39 (by rfl) (by rfl))⟩,
  ⟨10921, .support (SupportBatch39.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok40 (by rfl) (by rfl))⟩,
  ⟨10923, .support (SupportBatch39.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok40 (by rfl) (by rfl))⟩,
  ⟨10924, .support (SupportBatch39.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok40 (by rfl) (by rfl))⟩,
  ⟨10925, .support (SupportBatch39.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok40 (by rfl) (by rfl))⟩,
  ⟨10926, .support (SupportBatch39.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok41 (by rfl) (by rfl))⟩,
  ⟨10927, .support (SupportBatch39.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok41 (by rfl) (by rfl))⟩,
  ⟨10928, .support (SupportBatch39.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok41 (by rfl) (by rfl))⟩,
  ⟨10929, .support (SupportBatch39.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok41 (by rfl) (by rfl))⟩,
  ⟨10931, .support (SupportBatch39.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok42 (by rfl) (by rfl))⟩,
  ⟨10932, .support (SupportBatch39.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok42 (by rfl) (by rfl))⟩,
  ⟨10934, .support (SupportBatch39.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok42 (by rfl) (by rfl))⟩,
  ⟨10936, .support (SupportBatch39.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok42 (by rfl) (by rfl))⟩,
  ⟨10940, .support (SupportBatch39.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok43 (by rfl) (by rfl))⟩,
  ⟨10941, .support (SupportBatch39.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok43 (by rfl) (by rfl))⟩,
  ⟨10943, .support (SupportBatch39.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok43 (by rfl) (by rfl))⟩,
  ⟨10944, .support (SupportBatch39.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok43 (by rfl) (by rfl))⟩,
  ⟨10945, .support (SupportBatch39.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok44 (by rfl) (by rfl))⟩,
  ⟨10946, .support (SupportBatch39.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok44 (by rfl) (by rfl))⟩,
  ⟨10948, .support (SupportBatch39.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok44 (by rfl) (by rfl))⟩,
  ⟨10949, .support (SupportBatch39.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok44 (by rfl) (by rfl))⟩,
  ⟨10950, .support (SupportBatch39.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok45 (by rfl) (by rfl))⟩,
  ⟨10951, .support (SupportBatch39.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok45 (by rfl) (by rfl))⟩,
  ⟨10952, .support (SupportBatch39.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok45 (by rfl) (by rfl))⟩,
  ⟨10956, .support (SupportBatch39.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok45 (by rfl) (by rfl))⟩,
  ⟨10957, .support (SupportBatch39.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok46 (by rfl) (by rfl))⟩,
  ⟨10958, .positive (stress1Chunk_sound StressBatch2.ok7 10958 (by decide))⟩,
  ⟨10959, .support (SupportBatch39.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok46 (by rfl) (by rfl))⟩,
  ⟨10960, .support (SupportBatch39.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok46 (by rfl) (by rfl))⟩,
  ⟨10961, .support (SupportBatch39.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok46 (by rfl) (by rfl))⟩,
  ⟨10962, .support (SupportBatch39.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok47 (by rfl) (by rfl))⟩,
  ⟨10963, .support (SupportBatch39.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok47 (by rfl) (by rfl))⟩,
  ⟨10964, .support (SupportBatch39.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block182.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block182.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes182
