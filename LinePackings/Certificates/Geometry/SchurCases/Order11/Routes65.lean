module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block65
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch21
public import LinePackings.Certificates.Cases.Order11.SupportBatch22

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes65
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨10925, .support (SupportBatch21.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok37 (by rfl) (by rfl))⟩,
  ⟨10926, .support (SupportBatch21.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok37 (by rfl) (by rfl))⟩,
  ⟨10928, .support (SupportBatch21.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok37 (by rfl) (by rfl))⟩,
  ⟨10929, .support (SupportBatch21.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok38 (by rfl) (by rfl))⟩,
  ⟨10930, .support (SupportBatch21.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok38 (by rfl) (by rfl))⟩,
  ⟨10931, .support (SupportBatch21.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok38 (by rfl) (by rfl))⟩,
  ⟨10932, .support (SupportBatch21.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok38 (by rfl) (by rfl))⟩,
  ⟨10933, .support (SupportBatch21.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok39 (by rfl) (by rfl))⟩,
  ⟨10935, .support (SupportBatch21.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok39 (by rfl) (by rfl))⟩,
  ⟨10936, .support (SupportBatch21.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok39 (by rfl) (by rfl))⟩,
  ⟨10937, .support (SupportBatch21.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok39 (by rfl) (by rfl))⟩,
  ⟨10938, .support (SupportBatch21.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok40 (by rfl) (by rfl))⟩,
  ⟨10939, .support (SupportBatch21.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok40 (by rfl) (by rfl))⟩,
  ⟨10940, .support (SupportBatch21.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok40 (by rfl) (by rfl))⟩,
  ⟨10941, .support (SupportBatch21.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok40 (by rfl) (by rfl))⟩,
  ⟨10942, .support (SupportBatch21.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok41 (by rfl) (by rfl))⟩,
  ⟨10943, .support (SupportBatch21.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok41 (by rfl) (by rfl))⟩,
  ⟨10944, .support (SupportBatch21.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok41 (by rfl) (by rfl))⟩,
  ⟨10945, .support (SupportBatch21.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok41 (by rfl) (by rfl))⟩,
  ⟨10946, .positive (stress1Chunk_sound StressBatch1.ok10 10946 (by decide))⟩,
  ⟨10947, .support (SupportBatch21.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok42 (by rfl) (by rfl))⟩,
  ⟨10948, .positive (stress1Chunk_sound StressBatch1.ok10 10948 (by decide))⟩,
  ⟨10949, .support (SupportBatch21.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok42 (by rfl) (by rfl))⟩,
  ⟨10950, .support (SupportBatch21.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok42 (by rfl) (by rfl))⟩,
  ⟨10951, .support (SupportBatch21.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok42 (by rfl) (by rfl))⟩,
  ⟨10952, .support (SupportBatch21.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok43 (by rfl) (by rfl))⟩,
  ⟨10953, .support (SupportBatch21.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok43 (by rfl) (by rfl))⟩,
  ⟨10954, .support (SupportBatch21.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok43 (by rfl) (by rfl))⟩,
  ⟨10955, .support (SupportBatch21.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok43 (by rfl) (by rfl))⟩,
  ⟨10956, .support (SupportBatch21.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok44 (by rfl) (by rfl))⟩,
  ⟨10958, .support (SupportBatch21.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok44 (by rfl) (by rfl))⟩,
  ⟨10959, .support (SupportBatch21.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok44 (by rfl) (by rfl))⟩,
  ⟨10961, .support (SupportBatch21.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok44 (by rfl) (by rfl))⟩,
  ⟨10962, .support (SupportBatch21.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok45 (by rfl) (by rfl))⟩,
  ⟨10963, .support (SupportBatch21.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok45 (by rfl) (by rfl))⟩,
  ⟨10964, .support (SupportBatch21.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok45 (by rfl) (by rfl))⟩,
  ⟨10965, .support (SupportBatch21.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok45 (by rfl) (by rfl))⟩,
  ⟨10966, .support (SupportBatch21.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok46 (by rfl) (by rfl))⟩,
  ⟨10967, .support (SupportBatch21.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok46 (by rfl) (by rfl))⟩,
  ⟨10968, .support (SupportBatch21.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok46 (by rfl) (by rfl))⟩,
  ⟨10969, .support (SupportBatch21.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok46 (by rfl) (by rfl))⟩,
  ⟨10970, .support (SupportBatch21.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok47 (by rfl) (by rfl))⟩,
  ⟨10971, .support (SupportBatch21.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok47 (by rfl) (by rfl))⟩,
  ⟨10973, .support (SupportBatch21.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok47 (by rfl) (by rfl))⟩,
  ⟨10974, .support (SupportBatch21.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok47 (by rfl) (by rfl))⟩,
  ⟨10975, .support (SupportBatch21.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok48 (by rfl) (by rfl))⟩,
  ⟨10976, .support (SupportBatch21.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok48 (by rfl) (by rfl))⟩,
  ⟨10977, .support (SupportBatch21.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok48 (by rfl) (by rfl))⟩,
  ⟨10978, .support (SupportBatch21.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok48 (by rfl) (by rfl))⟩,
  ⟨10980, .support (SupportBatch21.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok49 (by rfl) (by rfl))⟩,
  ⟨10981, .support (SupportBatch21.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok49 (by rfl) (by rfl))⟩,
  ⟨10982, .support (SupportBatch21.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok49 (by rfl) (by rfl))⟩,
  ⟨10983, .support (SupportBatch21.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok49 (by rfl) (by rfl))⟩,
  ⟨10984, .support (SupportBatch22.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok0 (by rfl) (by rfl))⟩,
  ⟨10985, .support (SupportBatch22.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok0 (by rfl) (by rfl))⟩,
  ⟨10986, .support (SupportBatch22.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok0 (by rfl) (by rfl))⟩,
  ⟨10987, .support (SupportBatch22.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok0 (by rfl) (by rfl))⟩,
  ⟨10988, .support (SupportBatch22.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok1 (by rfl) (by rfl))⟩,
  ⟨10989, .positive (stress1Chunk_sound StressBatch1.ok10 10989 (by decide))⟩,
  ⟨10990, .support (SupportBatch22.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok1 (by rfl) (by rfl))⟩,
  ⟨10991, .support (SupportBatch22.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok1 (by rfl) (by rfl))⟩,
  ⟨10992, .support (SupportBatch22.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok1 (by rfl) (by rfl))⟩,
  ⟨10993, .support (SupportBatch22.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok2 (by rfl) (by rfl))⟩,
  ⟨10994, .support (SupportBatch22.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok2 (by rfl) (by rfl))⟩,
  ⟨10995, .support (SupportBatch22.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block65.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block65.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes65
