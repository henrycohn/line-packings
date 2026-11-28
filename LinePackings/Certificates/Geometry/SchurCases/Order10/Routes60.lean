module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block60
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes60
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨4476, .support (SupportBatch6.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok39 (by rfl) (by rfl))⟩,
  ⟨4477, .support (SupportBatch6.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok40 (by rfl) (by rfl))⟩,
  ⟨4481, .support (SupportBatch6.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok40 (by rfl) (by rfl))⟩,
  ⟨4483, .support (SupportBatch6.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok40 (by rfl) (by rfl))⟩,
  ⟨4484, .support (SupportBatch6.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok41 (by rfl) (by rfl))⟩,
  ⟨4485, .support (SupportBatch6.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok41 (by rfl) (by rfl))⟩,
  ⟨4486, .support (SupportBatch6.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok41 (by rfl) (by rfl))⟩,
  ⟨4487, .support (SupportBatch6.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok41 (by rfl) (by rfl))⟩,
  ⟨4489, .support (SupportBatch6.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok42 (by rfl) (by rfl))⟩,
  ⟨4490, .support (SupportBatch6.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok42 (by rfl) (by rfl))⟩,
  ⟨4491, .support (SupportBatch6.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok42 (by rfl) (by rfl))⟩,
  ⟨4492, .support (SupportBatch6.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok42 (by rfl) (by rfl))⟩,
  ⟨4493, .support (SupportBatch6.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok43 (by rfl) (by rfl))⟩,
  ⟨4496, .support (SupportBatch6.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok43 (by rfl) (by rfl))⟩,
  ⟨4497, .positive (stress1Chunk_sound StressBatch0.ok12 4497 (by decide))⟩,
  ⟨4498, .positive (stress1Chunk_sound StressBatch0.ok12 4498 (by decide))⟩,
  ⟨4499, .positive (stress1Chunk_sound StressBatch0.ok12 4499 (by decide))⟩,
  ⟨4500, .positive (stress1Chunk_sound StressBatch0.ok12 4500 (by decide))⟩,
  ⟨4504, .support (SupportBatch6.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok43 (by rfl) (by rfl))⟩,
  ⟨4510, .support (SupportBatch6.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok44 (by rfl) (by rfl))⟩,
  ⟨4522, .support (SupportBatch6.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok44 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block60.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block60.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes60
