module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block0
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch0

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes0
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨0, .positive (stress1Chunk_sound StressBatch0.ok0 0 (by decide))⟩,
  ⟨1, .support (SupportBatch0.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok0 (by rfl) (by rfl))⟩,
  ⟨6, .support (SupportBatch0.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok0 (by rfl) (by rfl))⟩,
  ⟨7, .support (SupportBatch0.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok0 (by rfl) (by rfl))⟩,
  ⟨8, .support (SupportBatch0.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok0 (by rfl) (by rfl))⟩,
  ⟨9, .support (SupportBatch0.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok1 (by rfl) (by rfl))⟩,
  ⟨10, .support (SupportBatch0.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok1 (by rfl) (by rfl))⟩,
  ⟨12, .support (SupportBatch0.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok1 (by rfl) (by rfl))⟩,
  ⟨17, .support (SupportBatch0.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok1 (by rfl) (by rfl))⟩,
  ⟨19, .positive (stress1Chunk_sound StressBatch0.ok0 19 (by decide))⟩,
  ⟨20, .support (SupportBatch0.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok2 (by rfl) (by rfl))⟩,
  ⟨21, .support (SupportBatch0.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok2 (by rfl) (by rfl))⟩,
  ⟨23, .support (SupportBatch0.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok2 (by rfl) (by rfl))⟩,
  ⟨24, .positive (stress1Chunk_sound StressBatch0.ok0 24 (by decide))⟩,
  ⟨25, .support (SupportBatch0.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok2 (by rfl) (by rfl))⟩,
  ⟨27, .support (SupportBatch0.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok3 (by rfl) (by rfl))⟩,
  ⟨28, .support (SupportBatch0.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok3 (by rfl) (by rfl))⟩,
  ⟨29, .support (SupportBatch0.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok3 (by rfl) (by rfl))⟩,
  ⟨30, .support (SupportBatch0.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok3 (by rfl) (by rfl))⟩,
  ⟨31, .support (SupportBatch0.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok4 (by rfl) (by rfl))⟩,
  ⟨33, .support (SupportBatch0.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok4 (by rfl) (by rfl))⟩,
  ⟨37, .support (SupportBatch0.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok4 (by rfl) (by rfl))⟩,
  ⟨39, .support (SupportBatch0.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok4 (by rfl) (by rfl))⟩,
  ⟨40, .support (SupportBatch0.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok5 (by rfl) (by rfl))⟩,
  ⟨43, .support (SupportBatch0.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok5 (by rfl) (by rfl))⟩,
  ⟨45, .support (SupportBatch0.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok5 (by rfl) (by rfl))⟩,
  ⟨107, .support (SupportBatch0.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok5 (by rfl) (by rfl))⟩,
  ⟨108, .support (SupportBatch0.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok6 (by rfl) (by rfl))⟩,
  ⟨110, .support (SupportBatch0.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok6 (by rfl) (by rfl))⟩,
  ⟨111, .support (SupportBatch0.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok6 (by rfl) (by rfl))⟩,
  ⟨112, .support (SupportBatch0.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok6 (by rfl) (by rfl))⟩,
  ⟨128, .positive (stress1Chunk_sound StressBatch0.ok0 128 (by decide))⟩]

theorem accepted : ∀ r ∈ Block0.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block0.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes0
