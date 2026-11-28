module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block51
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch5
public import LinePackings.Certificates.Cases.Order10.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes51
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨4068, .support (SupportBatch5.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok46 (by rfl) (by rfl))⟩,
  ⟨4077, .support (SupportBatch5.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok46 (by rfl) (by rfl))⟩,
  ⟨4083, .support (SupportBatch5.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok47 (by rfl) (by rfl))⟩,
  ⟨4084, .positive (stress1Chunk_sound StressBatch0.ok11 4084 (by decide))⟩,
  ⟨4086, .support (SupportBatch5.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok47 (by rfl) (by rfl))⟩,
  ⟨4087, .support (SupportBatch5.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok48 (by rfl) (by rfl))⟩,
  ⟨4090, .support (SupportBatch5.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok48 (by rfl) (by rfl))⟩,
  ⟨4091, .support (SupportBatch5.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok48 (by rfl) (by rfl))⟩,
  ⟨4093, .support (SupportBatch5.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok48 (by rfl) (by rfl))⟩,
  ⟨4094, .support (SupportBatch5.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok49 (by rfl) (by rfl))⟩,
  ⟨4103, .support (SupportBatch5.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok49 (by rfl) (by rfl))⟩,
  ⟨4110, .support (SupportBatch5.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok49 (by rfl) (by rfl))⟩,
  ⟨4111, .support (SupportBatch6.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok0 (by rfl) (by rfl))⟩,
  ⟨4114, .support (SupportBatch6.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok0 (by rfl) (by rfl))⟩,
  ⟨4115, .support (SupportBatch6.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok0 (by rfl) (by rfl))⟩,
  ⟨4118, .support (SupportBatch6.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok1 (by rfl) (by rfl))⟩,
  ⟨4120, .support (SupportBatch6.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok1 (by rfl) (by rfl))⟩,
  ⟨4124, .positive (stress1Chunk_sound StressBatch0.ok11 4124 (by decide))⟩,
  ⟨4125, .support (SupportBatch6.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok1 (by rfl) (by rfl))⟩,
  ⟨4126, .support (SupportBatch6.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok1 (by rfl) (by rfl))⟩,
  ⟨4127, .support (SupportBatch6.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block51.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block51.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes51
