module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block54
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes54
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨4219, .support (SupportBatch6.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok12 (by rfl) (by rfl))⟩,
  ⟨4220, .support (SupportBatch6.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok12 (by rfl) (by rfl))⟩,
  ⟨4221, .support (SupportBatch6.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok12 (by rfl) (by rfl))⟩,
  ⟨4222, .support (SupportBatch6.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok12 (by rfl) (by rfl))⟩,
  ⟨4224, .positive (stress1Chunk_sound StressBatch0.ok11 4224 (by decide))⟩,
  ⟨4225, .support (SupportBatch6.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok13 (by rfl) (by rfl))⟩,
  ⟨4226, .support (SupportBatch6.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok13 (by rfl) (by rfl))⟩,
  ⟨4227, .positive (stress1Chunk_sound StressBatch0.ok11 4227 (by decide))⟩,
  ⟨4231, .support (SupportBatch6.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok14 (by rfl) (by rfl))⟩,
  ⟨4233, .support (SupportBatch6.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok14 (by rfl) (by rfl))⟩,
  ⟨4235, .support (SupportBatch6.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok14 (by rfl) (by rfl))⟩,
  ⟨4237, .support (SupportBatch6.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok15 (by rfl) (by rfl))⟩,
  ⟨4241, .positive (stress1Chunk_sound StressBatch0.ok11 4241 (by decide))⟩,
  ⟨4242, .support (SupportBatch6.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok15 (by rfl) (by rfl))⟩,
  ⟨4243, .support (SupportBatch6.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok15 (by rfl) (by rfl))⟩,
  ⟨4244, .support (SupportBatch6.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok15 (by rfl) (by rfl))⟩,
  ⟨4250, .support (SupportBatch6.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok16 (by rfl) (by rfl))⟩,
  ⟨4252, .support (SupportBatch6.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok16 (by rfl) (by rfl))⟩,
  ⟨4259, .support (SupportBatch6.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block54.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block54.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes54
