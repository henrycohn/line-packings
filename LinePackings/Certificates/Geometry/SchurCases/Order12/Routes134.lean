module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block134
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch31

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes134
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8906, .support (SupportBatch31.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok35 (by rfl) (by rfl))⟩,
  ⟨8907, .support (SupportBatch31.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok36 (by rfl) (by rfl))⟩,
  ⟨8908, .support (SupportBatch31.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok36 (by rfl) (by rfl))⟩,
  ⟨8909, .support (SupportBatch31.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok36 (by rfl) (by rfl))⟩,
  ⟨8910, .support (SupportBatch31.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok36 (by rfl) (by rfl))⟩,
  ⟨8911, .support (SupportBatch31.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok37 (by rfl) (by rfl))⟩,
  ⟨8913, .support (SupportBatch31.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok37 (by rfl) (by rfl))⟩,
  ⟨8914, .support (SupportBatch31.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok37 (by rfl) (by rfl))⟩,
  ⟨8915, .support (SupportBatch31.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok37 (by rfl) (by rfl))⟩,
  ⟨8916, .support (SupportBatch31.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok38 (by rfl) (by rfl))⟩,
  ⟨8917, .support (SupportBatch31.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok38 (by rfl) (by rfl))⟩,
  ⟨8918, .support (SupportBatch31.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok38 (by rfl) (by rfl))⟩,
  ⟨8919, .support (SupportBatch31.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok38 (by rfl) (by rfl))⟩,
  ⟨8920, .support (SupportBatch31.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok39 (by rfl) (by rfl))⟩,
  ⟨8922, .support (SupportBatch31.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok39 (by rfl) (by rfl))⟩,
  ⟨8923, .support (SupportBatch31.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok39 (by rfl) (by rfl))⟩,
  ⟨8924, .support (SupportBatch31.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok39 (by rfl) (by rfl))⟩,
  ⟨8926, .support (SupportBatch31.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok40 (by rfl) (by rfl))⟩,
  ⟨8927, .support (SupportBatch31.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok40 (by rfl) (by rfl))⟩,
  ⟨8928, .support (SupportBatch31.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok40 (by rfl) (by rfl))⟩,
  ⟨8929, .support (SupportBatch31.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok40 (by rfl) (by rfl))⟩,
  ⟨8930, .support (SupportBatch31.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok41 (by rfl) (by rfl))⟩,
  ⟨8931, .support (SupportBatch31.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok41 (by rfl) (by rfl))⟩,
  ⟨8932, .support (SupportBatch31.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok41 (by rfl) (by rfl))⟩,
  ⟨8933, .positive (stress1Chunk_sound StressBatch2.ok5 8933 (by decide))⟩,
  ⟨8934, .support (SupportBatch31.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok41 (by rfl) (by rfl))⟩,
  ⟨8935, .support (SupportBatch31.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok42 (by rfl) (by rfl))⟩,
  ⟨8936, .support (SupportBatch31.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok42 (by rfl) (by rfl))⟩,
  ⟨8937, .support (SupportBatch31.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok42 (by rfl) (by rfl))⟩,
  ⟨8938, .positive (stress1Chunk_sound StressBatch2.ok5 8938 (by decide))⟩,
  ⟨8939, .support (SupportBatch31.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok42 (by rfl) (by rfl))⟩,
  ⟨8940, .support (SupportBatch31.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok43 (by rfl) (by rfl))⟩,
  ⟨8941, .support (SupportBatch31.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok43 (by rfl) (by rfl))⟩,
  ⟨8942, .support (SupportBatch31.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok43 (by rfl) (by rfl))⟩,
  ⟨8943, .support (SupportBatch31.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok43 (by rfl) (by rfl))⟩,
  ⟨8944, .support (SupportBatch31.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok44 (by rfl) (by rfl))⟩,
  ⟨8945, .support (SupportBatch31.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok44 (by rfl) (by rfl))⟩,
  ⟨8946, .support (SupportBatch31.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok44 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block134.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block134.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes134
