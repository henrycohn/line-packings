module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block87
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes87
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨11218, .support (SupportBatch9.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok31 (by rfl) (by rfl))⟩,
  ⟨11251, .support (SupportBatch9.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok31 (by rfl) (by rfl))⟩,
  ⟨11253, .support (SupportBatch9.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok31 (by rfl) (by rfl))⟩,
  ⟨11261, .support (SupportBatch9.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok32 (by rfl) (by rfl))⟩,
  ⟨11290, .support (SupportBatch9.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok33 (by rfl) (by rfl))⟩,
  ⟨11678, .support (SupportBatch9.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok34 (by rfl) (by rfl))⟩,
  ⟨11750, .support (SupportBatch9.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok34 (by rfl) (by rfl))⟩,
  ⟨11844, .support (SupportBatch9.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok35 (by rfl) (by rfl))⟩,
  ⟨11941, .support (SupportBatch9.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok36 (by rfl) (by rfl))⟩,
  ⟨11944, .positive (stress1Chunk_sound StressBatch0.ok12 11944 (by decide))⟩,
  ⟨11945, .support (SupportBatch9.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok37 (by rfl) (by rfl))⟩,
  ⟨11946, .positive (stress1Chunk_sound StressBatch0.ok12 11946 (by decide))⟩,
  ⟨11947, .positive (stress1Chunk_sound StressBatch0.ok12 11947 (by decide))⟩,
  ⟨11948, .positive (stress1Chunk_sound StressBatch0.ok12 11948 (by decide))⟩,
  ⟨11949, .support (SupportBatch9.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok37 (by rfl) (by rfl))⟩,
  ⟨11950, .support (SupportBatch9.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok37 (by rfl) (by rfl))⟩,
  ⟨11953, .positive (stress1Chunk_sound StressBatch0.ok12 11953 (by decide))⟩,
  ⟨11954, .positive (stress1Chunk_sound StressBatch0.ok12 11954 (by decide))⟩,
  ⟨11955, .positive (stress1Chunk_sound StressBatch0.ok13 11955 (by decide))⟩,
  ⟨11958, .support (SupportBatch9.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok38 (by rfl) (by rfl))⟩,
  ⟨11961, .positive (stress1Chunk_sound StressBatch0.ok13 11961 (by decide))⟩,
  ⟨11962, .support (SupportBatch9.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok38 (by rfl) (by rfl))⟩,
  ⟨11963, .support (SupportBatch9.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok39 (by rfl) (by rfl))⟩,
  ⟨11965, .positive (stress1Chunk_sound StressBatch0.ok13 11965 (by decide))⟩,
  ⟨11966, .support (SupportBatch9.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok39 (by rfl) (by rfl))⟩,
  ⟨11972, .positive (stress1Chunk_sound StressBatch0.ok13 11972 (by decide))⟩,
  ⟨11977, .support (SupportBatch9.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok40 (by rfl) (by rfl))⟩,
  ⟨11978, .support (SupportBatch9.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok40 (by rfl) (by rfl))⟩,
  ⟨11979, .support (SupportBatch9.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok40 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block87.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block87.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes87
