module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block44
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch5

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes44
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨3705, .support (SupportBatch5.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok10 (by rfl) (by rfl))⟩,
  ⟨3706, .support (SupportBatch5.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok10 (by rfl) (by rfl))⟩,
  ⟨3708, .support (SupportBatch5.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok10 (by rfl) (by rfl))⟩,
  ⟨3710, .positive (stress1Chunk_sound StressBatch0.ok9 3710 (by decide))⟩,
  ⟨3713, .support (SupportBatch5.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok11 (by rfl) (by rfl))⟩,
  ⟨3714, .support (SupportBatch5.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok11 (by rfl) (by rfl))⟩,
  ⟨3715, .positive (stress1Chunk_sound StressBatch0.ok9 3715 (by decide))⟩,
  ⟨3716, .positive (stress1Chunk_sound StressBatch0.ok9 3716 (by decide))⟩,
  ⟨3717, .positive (stress1Chunk_sound StressBatch0.ok9 3717 (by decide))⟩,
  ⟨3719, .support (SupportBatch5.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok11 (by rfl) (by rfl))⟩,
  ⟨3720, .support (SupportBatch5.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok11 (by rfl) (by rfl))⟩,
  ⟨3721, .support (SupportBatch5.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok12 (by rfl) (by rfl))⟩,
  ⟨3723, .positive (stress1Chunk_sound StressBatch0.ok10 3723 (by decide))⟩,
  ⟨3726, .support (SupportBatch5.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok12 (by rfl) (by rfl))⟩,
  ⟨3727, .positive (stress1Chunk_sound StressBatch0.ok10 3727 (by decide))⟩,
  ⟨3728, .support (SupportBatch5.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok12 (by rfl) (by rfl))⟩,
  ⟨3729, .support (SupportBatch5.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok13 (by rfl) (by rfl))⟩,
  ⟨3731, .positive (stress1Chunk_sound StressBatch0.ok10 3731 (by decide))⟩,
  ⟨3732, .support (SupportBatch5.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok13 (by rfl) (by rfl))⟩,
  ⟨3733, .positive (stress1Chunk_sound StressBatch0.ok10 3733 (by decide))⟩,
  ⟨3736, .support (SupportBatch5.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok13 (by rfl) (by rfl))⟩,
  ⟨3737, .support (SupportBatch5.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok13 (by rfl) (by rfl))⟩,
  ⟨3739, .support (SupportBatch5.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok14 (by rfl) (by rfl))⟩,
  ⟨3740, .positive (stress1Chunk_sound StressBatch0.ok10 3740 (by decide))⟩,
  ⟨3741, .support (SupportBatch5.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok14 (by rfl) (by rfl))⟩,
  ⟨3742, .support (SupportBatch5.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok14 (by rfl) (by rfl))⟩,
  ⟨3743, .positive (stress1Chunk_sound StressBatch0.ok10 3743 (by decide))⟩,
  ⟨3744, .support (SupportBatch5.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok15 (by rfl) (by rfl))⟩,
  ⟨3748, .support (SupportBatch5.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok15 (by rfl) (by rfl))⟩,
  ⟨3749, .positive (stress1Chunk_sound StressBatch0.ok10 3749 (by decide))⟩]

theorem accepted : ∀ r ∈ Block44.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block44.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes44
