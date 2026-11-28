module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block11
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch1

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes11
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨654, .support (SupportBatch1.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok12 (by rfl) (by rfl))⟩,
  ⟨655, .support (SupportBatch1.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok12 (by rfl) (by rfl))⟩,
  ⟨656, .support (SupportBatch1.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok12 (by rfl) (by rfl))⟩,
  ⟨659, .support (SupportBatch1.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok13 (by rfl) (by rfl))⟩,
  ⟨660, .support (SupportBatch1.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok13 (by rfl) (by rfl))⟩,
  ⟨662, .positive (stress1Chunk_sound StressBatch0.ok4 662 (by decide))⟩,
  ⟨663, .positive (stress1Chunk_sound StressBatch0.ok4 663 (by decide))⟩,
  ⟨664, .support (SupportBatch1.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok14 (by rfl) (by rfl))⟩,
  ⟨665, .support (SupportBatch1.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok14 (by rfl) (by rfl))⟩,
  ⟨667, .support (SupportBatch1.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok14 (by rfl) (by rfl))⟩,
  ⟨668, .support (SupportBatch1.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok14 (by rfl) (by rfl))⟩,
  ⟨670, .positive (stress1Chunk_sound StressBatch0.ok4 670 (by decide))⟩,
  ⟨671, .support (SupportBatch1.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok15 (by rfl) (by rfl))⟩,
  ⟨672, .positive (stress1Chunk_sound StressBatch0.ok4 672 (by decide))⟩,
  ⟨673, .support (SupportBatch1.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok15 (by rfl) (by rfl))⟩,
  ⟨675, .support (SupportBatch1.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok15 (by rfl) (by rfl))⟩,
  ⟨676, .support (SupportBatch1.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok16 (by rfl) (by rfl))⟩,
  ⟨678, .support (SupportBatch1.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok16 (by rfl) (by rfl))⟩,
  ⟨681, .support (SupportBatch1.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok17 (by rfl) (by rfl))⟩,
  ⟨682, .support (SupportBatch1.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok17 (by rfl) (by rfl))⟩,
  ⟨690, .support (SupportBatch1.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok17 (by rfl) (by rfl))⟩,
  ⟨703, .support (SupportBatch1.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok17 (by rfl) (by rfl))⟩,
  ⟨707, .support (SupportBatch1.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok18 (by rfl) (by rfl))⟩,
  ⟨710, .support (SupportBatch1.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok18 (by rfl) (by rfl))⟩,
  ⟨713, .support (SupportBatch1.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok18 (by rfl) (by rfl))⟩,
  ⟨717, .positive (stress1Chunk_sound StressBatch0.ok4 717 (by decide))⟩,
  ⟨720, .support (SupportBatch1.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok18 (by rfl) (by rfl))⟩,
  ⟨721, .support (SupportBatch1.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block11.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block11.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes11
