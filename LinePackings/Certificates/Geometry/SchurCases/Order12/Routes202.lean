module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block202
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch43

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes202
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11900, .support (SupportBatch43.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok35 (by rfl) (by rfl))⟩,
  ⟨11901, .support (SupportBatch43.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok36 (by rfl) (by rfl))⟩,
  ⟨11902, .support (SupportBatch43.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok36 (by rfl) (by rfl))⟩,
  ⟨11903, .support (SupportBatch43.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok36 (by rfl) (by rfl))⟩,
  ⟨11904, .support (SupportBatch43.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok36 (by rfl) (by rfl))⟩,
  ⟨11905, .support (SupportBatch43.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok37 (by rfl) (by rfl))⟩,
  ⟨11906, .support (SupportBatch43.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok37 (by rfl) (by rfl))⟩,
  ⟨11907, .support (SupportBatch43.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok37 (by rfl) (by rfl))⟩,
  ⟨11908, .support (SupportBatch43.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok37 (by rfl) (by rfl))⟩,
  ⟨11909, .support (SupportBatch43.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok38 (by rfl) (by rfl))⟩,
  ⟨11910, .support (SupportBatch43.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok38 (by rfl) (by rfl))⟩,
  ⟨11911, .support (SupportBatch43.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok38 (by rfl) (by rfl))⟩,
  ⟨11912, .support (SupportBatch43.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok38 (by rfl) (by rfl))⟩,
  ⟨11913, .positive (stress1Chunk_sound StressBatch2.ok10 11913 (by decide))⟩,
  ⟨11914, .support (SupportBatch43.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok39 (by rfl) (by rfl))⟩,
  ⟨11915, .support (SupportBatch43.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok39 (by rfl) (by rfl))⟩,
  ⟨11916, .support (SupportBatch43.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok39 (by rfl) (by rfl))⟩,
  ⟨11917, .support (SupportBatch43.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok39 (by rfl) (by rfl))⟩,
  ⟨11918, .support (SupportBatch43.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok40 (by rfl) (by rfl))⟩,
  ⟨11919, .support (SupportBatch43.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok40 (by rfl) (by rfl))⟩,
  ⟨11920, .support (SupportBatch43.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok40 (by rfl) (by rfl))⟩,
  ⟨11921, .support (SupportBatch43.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok40 (by rfl) (by rfl))⟩,
  ⟨11923, .support (SupportBatch43.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok41 (by rfl) (by rfl))⟩,
  ⟨11924, .support (SupportBatch43.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok41 (by rfl) (by rfl))⟩,
  ⟨11925, .support (SupportBatch43.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok41 (by rfl) (by rfl))⟩,
  ⟨11926, .support (SupportBatch43.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok41 (by rfl) (by rfl))⟩,
  ⟨11927, .support (SupportBatch43.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok42 (by rfl) (by rfl))⟩,
  ⟨11928, .support (SupportBatch43.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok42 (by rfl) (by rfl))⟩,
  ⟨11929, .support (SupportBatch43.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok42 (by rfl) (by rfl))⟩,
  ⟨11930, .support (SupportBatch43.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok42 (by rfl) (by rfl))⟩,
  ⟨11931, .positive (stress1Chunk_sound StressBatch2.ok10 11931 (by decide))⟩,
  ⟨11932, .support (SupportBatch43.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok43 (by rfl) (by rfl))⟩,
  ⟨11933, .positive (stress1Chunk_sound StressBatch2.ok10 11933 (by decide))⟩,
  ⟨11934, .support (SupportBatch43.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok43 (by rfl) (by rfl))⟩,
  ⟨11935, .support (SupportBatch43.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok43 (by rfl) (by rfl))⟩,
  ⟨11936, .support (SupportBatch43.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok43 (by rfl) (by rfl))⟩,
  ⟨11937, .support (SupportBatch43.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok44 (by rfl) (by rfl))⟩,
  ⟨11938, .support (SupportBatch43.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok44 (by rfl) (by rfl))⟩,
  ⟨11939, .support (SupportBatch43.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok44 (by rfl) (by rfl))⟩,
  ⟨11940, .support (SupportBatch43.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok44 (by rfl) (by rfl))⟩,
  ⟨11941, .support (SupportBatch43.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok45 (by rfl) (by rfl))⟩,
  ⟨11942, .support (SupportBatch43.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok45 (by rfl) (by rfl))⟩,
  ⟨11943, .support (SupportBatch43.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok45 (by rfl) (by rfl))⟩,
  ⟨11944, .support (SupportBatch43.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok45 (by rfl) (by rfl))⟩,
  ⟨11945, .positive (stress1Chunk_sound StressBatch2.ok10 11945 (by decide))⟩,
  ⟨11946, .support (SupportBatch43.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok46 (by rfl) (by rfl))⟩,
  ⟨11947, .support (SupportBatch43.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok46 (by rfl) (by rfl))⟩,
  ⟨11948, .support (SupportBatch43.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok46 (by rfl) (by rfl))⟩,
  ⟨11949, .positive (stress1Chunk_sound StressBatch2.ok10 11949 (by decide))⟩,
  ⟨11950, .support (SupportBatch43.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok46 (by rfl) (by rfl))⟩,
  ⟨11951, .support (SupportBatch43.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok47 (by rfl) (by rfl))⟩,
  ⟨11952, .support (SupportBatch43.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok47 (by rfl) (by rfl))⟩,
  ⟨11953, .support (SupportBatch43.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok47 (by rfl) (by rfl))⟩,
  ⟨11954, .support (SupportBatch43.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok47 (by rfl) (by rfl))⟩,
  ⟨11955, .positive (stress1Chunk_sound StressBatch2.ok10 11955 (by decide))⟩,
  ⟨11956, .support (SupportBatch43.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok48 (by rfl) (by rfl))⟩,
  ⟨11957, .support (SupportBatch43.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block202.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block202.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes202
