module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block8
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch1

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes8
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨536, .support (SupportBatch0.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok46 (by rfl) (by rfl))⟩,
  ⟨537, .support (SupportBatch0.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok46 (by rfl) (by rfl))⟩,
  ⟨538, .support (SupportBatch0.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok47 (by rfl) (by rfl))⟩,
  ⟨539, .support (SupportBatch0.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok47 (by rfl) (by rfl))⟩,
  ⟨541, .support (SupportBatch0.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok47 (by rfl) (by rfl))⟩,
  ⟨542, .support (SupportBatch0.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok47 (by rfl) (by rfl))⟩,
  ⟨543, .support (SupportBatch0.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok48 (by rfl) (by rfl))⟩,
  ⟨544, .support (SupportBatch0.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok48 (by rfl) (by rfl))⟩,
  ⟨547, .support (SupportBatch0.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok48 (by rfl) (by rfl))⟩,
  ⟨548, .support (SupportBatch0.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok49 (by rfl) (by rfl))⟩,
  ⟨556, .support (SupportBatch0.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok49 (by rfl) (by rfl))⟩,
  ⟨560, .support (SupportBatch0.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok49 (by rfl) (by rfl))⟩,
  ⟨562, .support (SupportBatch0.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok49 (by rfl) (by rfl))⟩,
  ⟨563, .support (SupportBatch1.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok0 (by rfl) (by rfl))⟩,
  ⟨565, .positive (stress1Chunk_sound StressBatch0.ok3 565 (by decide))⟩,
  ⟨566, .positive (stress1Chunk_sound StressBatch0.ok3 566 (by decide))⟩,
  ⟨567, .positive (stress1Chunk_sound StressBatch0.ok3 567 (by decide))⟩,
  ⟨568, .positive (stress1Chunk_sound StressBatch0.ok3 568 (by decide))⟩,
  ⟨569, .support (SupportBatch1.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok0 (by rfl) (by rfl))⟩,
  ⟨572, .support (SupportBatch1.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok0 (by rfl) (by rfl))⟩,
  ⟨573, .support (SupportBatch1.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok1 (by rfl) (by rfl))⟩,
  ⟨574, .support (SupportBatch1.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok1 (by rfl) (by rfl))⟩,
  ⟨576, .support (SupportBatch1.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok1 (by rfl) (by rfl))⟩,
  ⟨577, .support (SupportBatch1.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok1 (by rfl) (by rfl))⟩,
  ⟨579, .support (SupportBatch1.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block8.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block8.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes8
