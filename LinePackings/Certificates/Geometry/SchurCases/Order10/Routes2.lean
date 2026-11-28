module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block2
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch0

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes2
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨175, .support (SupportBatch0.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok13 (by rfl) (by rfl))⟩,
  ⟨176, .positive (stress1Chunk_sound StressBatch0.ok1 176 (by decide))⟩,
  ⟨177, .support (SupportBatch0.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok13 (by rfl) (by rfl))⟩,
  ⟨178, .support (SupportBatch0.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok14 (by rfl) (by rfl))⟩,
  ⟨179, .positive (stress1Chunk_sound StressBatch0.ok1 179 (by decide))⟩,
  ⟨181, .support (SupportBatch0.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok14 (by rfl) (by rfl))⟩,
  ⟨182, .support (SupportBatch0.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok14 (by rfl) (by rfl))⟩,
  ⟨183, .positive (stress1Chunk_sound StressBatch0.ok1 183 (by decide))⟩,
  ⟨184, .support (SupportBatch0.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok15 (by rfl) (by rfl))⟩,
  ⟨185, .positive (stress1Chunk_sound StressBatch0.ok1 185 (by decide))⟩,
  ⟨187, .support (SupportBatch0.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok15 (by rfl) (by rfl))⟩,
  ⟨188, .support (SupportBatch0.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok15 (by rfl) (by rfl))⟩,
  ⟨189, .positive (stress1Chunk_sound StressBatch0.ok1 189 (by decide))⟩,
  ⟨190, .support (SupportBatch0.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok16 (by rfl) (by rfl))⟩,
  ⟨191, .support (SupportBatch0.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok16 (by rfl) (by rfl))⟩,
  ⟨192, .positive (stress1Chunk_sound StressBatch0.ok1 192 (by decide))⟩,
  ⟨193, .support (SupportBatch0.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok16 (by rfl) (by rfl))⟩,
  ⟨194, .positive (stress1Chunk_sound StressBatch0.ok1 194 (by decide))⟩,
  ⟨195, .support (SupportBatch0.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok16 (by rfl) (by rfl))⟩,
  ⟨196, .support (SupportBatch0.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok17 (by rfl) (by rfl))⟩,
  ⟨197, .positive (stress1Chunk_sound StressBatch0.ok1 197 (by decide))⟩,
  ⟨199, .positive (stress1Chunk_sound StressBatch0.ok1 199 (by decide))⟩,
  ⟨204, .support (SupportBatch0.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok17 (by rfl) (by rfl))⟩,
  ⟨209, .positive (stress1Chunk_sound StressBatch0.ok1 209 (by decide))⟩,
  ⟨217, .positive (stress1Chunk_sound StressBatch0.ok1 217 (by decide))⟩,
  ⟨218, .support (SupportBatch0.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok17 (by rfl) (by rfl))⟩,
  ⟨227, .positive (stress1Chunk_sound StressBatch0.ok2 227 (by decide))⟩,
  ⟨228, .support (SupportBatch0.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok17 (by rfl) (by rfl))⟩,
  ⟨229, .positive (stress1Chunk_sound StressBatch0.ok2 229 (by decide))⟩,
  ⟨253, .positive (stress1Chunk_sound StressBatch0.ok2 253 (by decide))⟩,
  ⟨256, .support (SupportBatch0.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok18 (by rfl) (by rfl))⟩,
  ⟨258, .positive (stress1Chunk_sound StressBatch0.ok2 258 (by decide))⟩,
  ⟨266, .support (SupportBatch0.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok18 (by rfl) (by rfl))⟩,
  ⟨270, .positive (stress1Chunk_sound StressBatch0.ok2 270 (by decide))⟩]

theorem accepted : ∀ r ∈ Block2.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block2.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes2
