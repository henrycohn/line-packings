module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block321
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch65

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes321
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18495, .support (SupportBatch65.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok14 (by rfl) (by rfl))⟩,
  ⟨18496, .support (SupportBatch65.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok14 (by rfl) (by rfl))⟩,
  ⟨18498, .support (SupportBatch65.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok14 (by rfl) (by rfl))⟩,
  ⟨18500, .support (SupportBatch65.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok14 (by rfl) (by rfl))⟩,
  ⟨18501, .support (SupportBatch65.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok15 (by rfl) (by rfl))⟩,
  ⟨18502, .support (SupportBatch65.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok15 (by rfl) (by rfl))⟩,
  ⟨18503, .support (SupportBatch65.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok15 (by rfl) (by rfl))⟩,
  ⟨18504, .support (SupportBatch65.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok15 (by rfl) (by rfl))⟩,
  ⟨18505, .support (SupportBatch65.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok16 (by rfl) (by rfl))⟩,
  ⟨18506, .support (SupportBatch65.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok16 (by rfl) (by rfl))⟩,
  ⟨18508, .support (SupportBatch65.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok16 (by rfl) (by rfl))⟩,
  ⟨18509, .support (SupportBatch65.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok16 (by rfl) (by rfl))⟩,
  ⟨18510, .support (SupportBatch65.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok17 (by rfl) (by rfl))⟩,
  ⟨18511, .support (SupportBatch65.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok17 (by rfl) (by rfl))⟩,
  ⟨18513, .support (SupportBatch65.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok17 (by rfl) (by rfl))⟩,
  ⟨18514, .support (SupportBatch65.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok17 (by rfl) (by rfl))⟩,
  ⟨18520, .support (SupportBatch65.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok18 (by rfl) (by rfl))⟩,
  ⟨18521, .support (SupportBatch65.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok18 (by rfl) (by rfl))⟩,
  ⟨18522, .support (SupportBatch65.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok18 (by rfl) (by rfl))⟩,
  ⟨18523, .support (SupportBatch65.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch65.ok18 (by rfl) (by rfl))⟩,
  ⟨18524, .support (SupportBatch65.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch65.ok19 (by rfl) (by rfl))⟩,
  ⟨18525, .support (SupportBatch65.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch65.ok19 (by rfl) (by rfl))⟩,
  ⟨18526, .support (SupportBatch65.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch65.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block321.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block321.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes321
