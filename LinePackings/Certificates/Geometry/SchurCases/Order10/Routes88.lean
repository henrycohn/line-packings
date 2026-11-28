module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block88
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes88
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨11990, .support (SupportBatch9.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok41 (by rfl) (by rfl))⟩,
  ⟨11994, .support (SupportBatch9.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok42 (by rfl) (by rfl))⟩,
  ⟨11996, .support (SupportBatch9.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok42 (by rfl) (by rfl))⟩,
  ⟨12014, .support (SupportBatch9.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok42 (by rfl) (by rfl))⟩,
  ⟨12016, .support (SupportBatch9.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok43 (by rfl) (by rfl))⟩,
  ⟨12019, .positive (stress1Chunk_sound StressBatch0.ok13 12019 (by decide))⟩,
  ⟨12021, .positive (stress1Chunk_sound StressBatch0.ok13 12021 (by decide))⟩,
  ⟨12022, .support (SupportBatch9.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok43 (by rfl) (by rfl))⟩,
  ⟨12023, .positive (stress1Chunk_sound StressBatch0.ok13 12023 (by decide))⟩,
  ⟨12026, .positive (stress1Chunk_sound StressBatch0.ok13 12026 (by decide))⟩,
  ⟨12027, .positive (stress1Chunk_sound StressBatch0.ok13 12027 (by decide))⟩,
  ⟨12030, .support (SupportBatch9.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok43 (by rfl) (by rfl))⟩,
  ⟨12040, .support (SupportBatch9.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok44 (by rfl) (by rfl))⟩,
  ⟨12057, .support (SupportBatch9.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok44 (by rfl) (by rfl))⟩,
  ⟨12059, .support (SupportBatch9.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok44 (by rfl) (by rfl))⟩,
  ⟨12060, .positive (stress1Chunk_sound StressBatch0.ok13 12060 (by decide))⟩,
  ⟨12061, .support (SupportBatch9.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok45 (by rfl) (by rfl))⟩,
  ⟨12088, .positive (stress1Chunk_sound StressBatch0.ok13 12088 (by decide))⟩,
  ⟨12090, .support (SupportBatch9.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok46 (by rfl) (by rfl))⟩,
  ⟨12091, .positive (stress1Chunk_sound StressBatch0.ok13 12091 (by decide))⟩,
  ⟨12097, .support (SupportBatch9.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block88.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block88.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes88
