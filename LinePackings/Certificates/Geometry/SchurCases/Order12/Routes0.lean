module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block0
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch0

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes0
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨0, .positive (stress1Chunk_sound StressBatch0.ok0 0 (by decide))⟩,
  ⟨1, .positive (stress1Chunk_sound StressBatch0.ok0 1 (by decide))⟩,
  ⟨2, .support (SupportBatch0.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok0 (by rfl) (by rfl))⟩,
  ⟨3, .support (SupportBatch0.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok0 (by rfl) (by rfl))⟩,
  ⟨4, .support (SupportBatch0.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok0 (by rfl) (by rfl))⟩,
  ⟨5, .positive (stress1Chunk_sound StressBatch0.ok0 5 (by decide))⟩,
  ⟨6, .support (SupportBatch0.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok0 (by rfl) (by rfl))⟩,
  ⟨7, .positive (stress1Chunk_sound StressBatch0.ok0 7 (by decide))⟩,
  ⟨8, .support (SupportBatch0.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok1 (by rfl) (by rfl))⟩,
  ⟨9, .support (SupportBatch0.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok1 (by rfl) (by rfl))⟩,
  ⟨10, .positive (stress1Chunk_sound StressBatch0.ok0 10 (by decide))⟩,
  ⟨11, .support (SupportBatch0.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok1 (by rfl) (by rfl))⟩,
  ⟨12, .support (SupportBatch0.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok1 (by rfl) (by rfl))⟩,
  ⟨13, .positive (stress1Chunk_sound StressBatch0.ok0 13 (by decide))⟩,
  ⟨14, .support (SupportBatch0.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok2 (by rfl) (by rfl))⟩,
  ⟨15, .positive (stress1Chunk_sound StressBatch0.ok0 15 (by decide))⟩,
  ⟨16, .positive (stress1Chunk_sound StressBatch0.ok0 16 (by decide))⟩,
  ⟨17, .support (SupportBatch0.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok2 (by rfl) (by rfl))⟩,
  ⟨18, .positive (stress1Chunk_sound StressBatch0.ok0 18 (by decide))⟩,
  ⟨19, .positive (stress1Chunk_sound StressBatch0.ok0 19 (by decide))⟩,
  ⟨20, .positive (stress1Chunk_sound StressBatch0.ok0 20 (by decide))⟩,
  ⟨21, .support (SupportBatch0.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok2 (by rfl) (by rfl))⟩,
  ⟨22, .positive (stress1Chunk_sound StressBatch0.ok0 22 (by decide))⟩,
  ⟨23, .positive (stress1Chunk_sound StressBatch0.ok0 23 (by decide))⟩,
  ⟨24, .support (SupportBatch0.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok2 (by rfl) (by rfl))⟩,
  ⟨25, .support (SupportBatch0.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok3 (by rfl) (by rfl))⟩,
  ⟨26, .support (SupportBatch0.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok3 (by rfl) (by rfl))⟩,
  ⟨27, .positive (stress1Chunk_sound StressBatch0.ok0 27 (by decide))⟩,
  ⟨28, .positive (stress1Chunk_sound StressBatch0.ok0 28 (by decide))⟩,
  ⟨29, .support (SupportBatch0.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok3 (by rfl) (by rfl))⟩,
  ⟨30, .positive (stress1Chunk_sound StressBatch0.ok0 30 (by decide))⟩,
  ⟨31, .support (SupportBatch0.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok3 (by rfl) (by rfl))⟩,
  ⟨32, .support (SupportBatch0.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok4 (by rfl) (by rfl))⟩,
  ⟨33, .positive (stress1Chunk_sound StressBatch0.ok0 33 (by decide))⟩,
  ⟨34, .support (SupportBatch0.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok4 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block0.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block0.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes0
