module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block1
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch0

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes1
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨129, .support (SupportBatch0.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok7 (by rfl) (by rfl))⟩,
  ⟨130, .positive (stress1Chunk_sound StressBatch0.ok0 130 (by decide))⟩,
  ⟨131, .support (SupportBatch0.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok7 (by rfl) (by rfl))⟩,
  ⟨132, .positive (stress1Chunk_sound StressBatch0.ok0 132 (by decide))⟩,
  ⟨133, .positive (stress1Chunk_sound StressBatch0.ok0 133 (by decide))⟩,
  ⟨134, .support (SupportBatch0.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok7 (by rfl) (by rfl))⟩,
  ⟨136, .support (SupportBatch0.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok7 (by rfl) (by rfl))⟩,
  ⟨137, .support (SupportBatch0.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok8 (by rfl) (by rfl))⟩,
  ⟨138, .support (SupportBatch0.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok8 (by rfl) (by rfl))⟩,
  ⟨140, .support (SupportBatch0.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok8 (by rfl) (by rfl))⟩,
  ⟨144, .support (SupportBatch0.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok9 (by rfl) (by rfl))⟩,
  ⟨145, .support (SupportBatch0.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok9 (by rfl) (by rfl))⟩,
  ⟨146, .positive (stress1Chunk_sound StressBatch0.ok0 146 (by decide))⟩,
  ⟨147, .positive (stress1Chunk_sound StressBatch0.ok0 147 (by decide))⟩,
  ⟨152, .positive (stress1Chunk_sound StressBatch0.ok0 152 (by decide))⟩,
  ⟨153, .support (SupportBatch0.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok10 (by rfl) (by rfl))⟩,
  ⟨154, .positive (stress1Chunk_sound StressBatch0.ok0 154 (by decide))⟩,
  ⟨155, .support (SupportBatch0.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok10 (by rfl) (by rfl))⟩,
  ⟨156, .positive (stress1Chunk_sound StressBatch0.ok0 156 (by decide))⟩,
  ⟨157, .support (SupportBatch0.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok10 (by rfl) (by rfl))⟩,
  ⟨160, .support (SupportBatch0.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok11 (by rfl) (by rfl))⟩,
  ⟨161, .support (SupportBatch0.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok11 (by rfl) (by rfl))⟩,
  ⟨162, .support (SupportBatch0.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok11 (by rfl) (by rfl))⟩,
  ⟨163, .support (SupportBatch0.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok12 (by rfl) (by rfl))⟩,
  ⟨164, .support (SupportBatch0.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok12 (by rfl) (by rfl))⟩,
  ⟨165, .positive (stress1Chunk_sound StressBatch0.ok1 165 (by decide))⟩,
  ⟨167, .positive (stress1Chunk_sound StressBatch0.ok1 167 (by decide))⟩,
  ⟨168, .support (SupportBatch0.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok12 (by rfl) (by rfl))⟩,
  ⟨169, .support (SupportBatch0.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok12 (by rfl) (by rfl))⟩,
  ⟨170, .positive (stress1Chunk_sound StressBatch0.ok1 170 (by decide))⟩,
  ⟨171, .support (SupportBatch0.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok13 (by rfl) (by rfl))⟩,
  ⟨172, .support (SupportBatch0.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok13 (by rfl) (by rfl))⟩,
  ⟨173, .positive (stress1Chunk_sound StressBatch0.ok1 173 (by decide))⟩,
  ⟨174, .positive (stress1Chunk_sound StressBatch0.ok1 174 (by decide))⟩]

theorem accepted : ∀ r ∈ Block1.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block1.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes1
