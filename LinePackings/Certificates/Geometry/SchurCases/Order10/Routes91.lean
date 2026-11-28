module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block91
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch1
public import LinePackings.Certificates.Cases.Order10.SupportBatch10

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes91
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨12659, .support (SupportBatch10.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok13 (by rfl) (by rfl))⟩,
  ⟨12661, .support (SupportBatch10.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok13 (by rfl) (by rfl))⟩,
  ⟨12663, .support (SupportBatch10.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok13 (by rfl) (by rfl))⟩,
  ⟨12665, .positive (stress1Chunk_sound StressBatch1.ok0 12665 (by decide))⟩,
  ⟨12672, .support (SupportBatch10.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok14 (by rfl) (by rfl))⟩,
  ⟨12674, .support (SupportBatch10.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok14 (by rfl) (by rfl))⟩,
  ⟨12676, .positive (stress1Chunk_sound StressBatch1.ok0 12676 (by decide))⟩,
  ⟨12677, .support (SupportBatch10.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok14 (by rfl) (by rfl))⟩,
  ⟨12678, .support (SupportBatch10.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok15 (by rfl) (by rfl))⟩,
  ⟨12679, .support (SupportBatch10.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok15 (by rfl) (by rfl))⟩,
  ⟨12680, .support (SupportBatch10.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok15 (by rfl) (by rfl))⟩,
  ⟨12681, .support (SupportBatch10.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok15 (by rfl) (by rfl))⟩,
  ⟨12683, .support (SupportBatch10.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok16 (by rfl) (by rfl))⟩,
  ⟨12684, .positive (stress1Chunk_sound StressBatch1.ok0 12684 (by decide))⟩,
  ⟨12685, .support (SupportBatch10.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok16 (by rfl) (by rfl))⟩,
  ⟨12688, .support (SupportBatch10.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok16 (by rfl) (by rfl))⟩,
  ⟨12689, .support (SupportBatch10.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok16 (by rfl) (by rfl))⟩,
  ⟨12692, .positive (stress1Chunk_sound StressBatch1.ok1 12692 (by decide))⟩,
  ⟨12693, .positive (stress1Chunk_sound StressBatch1.ok1 12693 (by decide))⟩,
  ⟨12700, .support (SupportBatch10.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok17 (by rfl) (by rfl))⟩,
  ⟨12703, .support (SupportBatch10.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok17 (by rfl) (by rfl))⟩,
  ⟨12705, .support (SupportBatch10.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok17 (by rfl) (by rfl))⟩,
  ⟨12708, .support (SupportBatch10.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok18 (by rfl) (by rfl))⟩,
  ⟨12714, .support (SupportBatch10.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok18 (by rfl) (by rfl))⟩,
  ⟨12715, .support (SupportBatch10.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok18 (by rfl) (by rfl))⟩,
  ⟨12717, .support (SupportBatch10.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok18 (by rfl) (by rfl))⟩,
  ⟨12719, .positive (stress1Chunk_sound StressBatch1.ok1 12719 (by decide))⟩,
  ⟨12720, .support (SupportBatch10.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok19 (by rfl) (by rfl))⟩,
  ⟨12721, .support (SupportBatch10.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok19 (by rfl) (by rfl))⟩,
  ⟨12722, .support (SupportBatch10.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok19 (by rfl) (by rfl))⟩,
  ⟨12725, .support (SupportBatch10.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok20 (by rfl) (by rfl))⟩,
  ⟨12727, .positive (stress1Chunk_sound StressBatch1.ok1 12727 (by decide))⟩,
  ⟨12728, .support (SupportBatch10.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok20 (by rfl) (by rfl))⟩,
  ⟨12729, .support (SupportBatch10.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok20 (by rfl) (by rfl))⟩,
  ⟨12730, .support (SupportBatch10.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block91.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block91.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes91
