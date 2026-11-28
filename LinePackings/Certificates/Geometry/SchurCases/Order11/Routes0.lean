module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block0
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch0
public import LinePackings.Certificates.Cases.Order11.SupportBatch0

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes0
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨0, .positive (stress1Chunk_sound StressBatch0.ok0 0 (by decide))⟩,
  ⟨1, .support (SupportBatch0.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok0 (by rfl) (by rfl))⟩,
  ⟨3, .support (SupportBatch0.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok0 (by rfl) (by rfl))⟩,
  ⟨4, .support (SupportBatch0.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok0 (by rfl) (by rfl))⟩,
  ⟨5, .support (SupportBatch0.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok0 (by rfl) (by rfl))⟩,
  ⟨6, .support (SupportBatch0.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok1 (by rfl) (by rfl))⟩,
  ⟨7, .support (SupportBatch0.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok1 (by rfl) (by rfl))⟩,
  ⟨11, .support (SupportBatch0.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok1 (by rfl) (by rfl))⟩,
  ⟨12, .positive (stress1Chunk_sound StressBatch0.ok0 12 (by decide))⟩,
  ⟨13, .support (SupportBatch0.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok1 (by rfl) (by rfl))⟩,
  ⟨14, .support (SupportBatch0.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok2 (by rfl) (by rfl))⟩,
  ⟨16, .support (SupportBatch0.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok2 (by rfl) (by rfl))⟩,
  ⟨17, .positive (stress1Chunk_sound StressBatch0.ok0 17 (by decide))⟩,
  ⟨18, .support (SupportBatch0.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok2 (by rfl) (by rfl))⟩,
  ⟨20, .support (SupportBatch0.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok2 (by rfl) (by rfl))⟩,
  ⟨21, .support (SupportBatch0.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok3 (by rfl) (by rfl))⟩,
  ⟨43, .support (SupportBatch0.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok3 (by rfl) (by rfl))⟩,
  ⟨44, .support (SupportBatch0.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok3 (by rfl) (by rfl))⟩,
  ⟨45, .support (SupportBatch0.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok3 (by rfl) (by rfl))⟩,
  ⟨46, .support (SupportBatch0.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok4 (by rfl) (by rfl))⟩,
  ⟨52, .positive (stress1Chunk_sound StressBatch0.ok0 52 (by decide))⟩,
  ⟨53, .positive (stress1Chunk_sound StressBatch0.ok0 53 (by decide))⟩,
  ⟨54, .support (SupportBatch0.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok4 (by rfl) (by rfl))⟩,
  ⟨55, .support (SupportBatch0.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok4 (by rfl) (by rfl))⟩,
  ⟨56, .positive (stress1Chunk_sound StressBatch0.ok0 56 (by decide))⟩,
  ⟨57, .positive (stress1Chunk_sound StressBatch0.ok0 57 (by decide))⟩,
  ⟨58, .positive (stress1Chunk_sound StressBatch0.ok0 58 (by decide))⟩,
  ⟨59, .positive (stress1Chunk_sound StressBatch0.ok0 59 (by decide))⟩,
  ⟨60, .positive (stress1Chunk_sound StressBatch0.ok0 60 (by decide))⟩,
  ⟨61, .positive (stress1Chunk_sound StressBatch0.ok0 61 (by decide))⟩,
  ⟨62, .support (SupportBatch0.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok4 (by rfl) (by rfl))⟩,
  ⟨63, .positive (stress1Chunk_sound StressBatch0.ok0 63 (by decide))⟩,
  ⟨64, .support (SupportBatch0.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok5 (by rfl) (by rfl))⟩,
  ⟨65, .positive (stress1Chunk_sound StressBatch0.ok0 65 (by decide))⟩,
  ⟨66, .positive (stress1Chunk_sound StressBatch0.ok0 66 (by decide))⟩,
  ⟨67, .positive (stress1Chunk_sound StressBatch0.ok0 67 (by decide))⟩,
  ⟨70, .positive (stress1Chunk_sound StressBatch0.ok0 70 (by decide))⟩,
  ⟨81, .positive (stress1Chunk_sound StressBatch0.ok1 81 (by decide))⟩,
  ⟨83, .positive (stress1Chunk_sound StressBatch0.ok1 83 (by decide))⟩,
  ⟨88, .positive (stress1Chunk_sound StressBatch0.ok1 88 (by decide))⟩,
  ⟨89, .support (SupportBatch0.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block0.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block0.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes0
