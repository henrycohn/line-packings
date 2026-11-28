module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block469
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.StressBatch3
public import LinePackings.Certificates.Cases.Order12.SupportBatch93

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes469
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨30290, .support (SupportBatch93.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok13 (by rfl) (by rfl))⟩,
  ⟨30291, .support (SupportBatch93.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok13 (by rfl) (by rfl))⟩,
  ⟨30293, .support (SupportBatch93.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok13 (by rfl) (by rfl))⟩,
  ⟨30294, .positive (stress1Chunk_sound StressBatch2.ok14 30294 (by decide))⟩,
  ⟨30295, .support (SupportBatch93.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok13 (by rfl) (by rfl))⟩,
  ⟨30296, .positive (stress1Chunk_sound StressBatch2.ok14 30296 (by decide))⟩,
  ⟨30297, .positive (stress1Chunk_sound StressBatch3.ok0 30297 (by decide))⟩,
  ⟨30298, .support (SupportBatch93.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok14 (by rfl) (by rfl))⟩,
  ⟨30299, .support (SupportBatch93.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok14 (by rfl) (by rfl))⟩,
  ⟨30309, .support (SupportBatch93.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok16 (by rfl) (by rfl))⟩,
  ⟨30310, .support (SupportBatch93.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok16 (by rfl) (by rfl))⟩,
  ⟨30315, .support (SupportBatch93.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok17 (by rfl) (by rfl))⟩,
  ⟨30317, .support (SupportBatch93.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok17 (by rfl) (by rfl))⟩,
  ⟨30318, .support (SupportBatch93.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok17 (by rfl) (by rfl))⟩,
  ⟨30319, .support (SupportBatch93.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok18 (by rfl) (by rfl))⟩,
  ⟨30320, .positive (stress1Chunk_sound StressBatch3.ok0 30320 (by decide))⟩,
  ⟨30322, .positive (stress1Chunk_sound StressBatch3.ok0 30322 (by decide))⟩,
  ⟨30324, .support (SupportBatch93.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch93.ok18 (by rfl) (by rfl))⟩,
  ⟨30332, .support (SupportBatch93.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok20 (by rfl) (by rfl))⟩,
  ⟨30333, .support (SupportBatch93.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok20 (by rfl) (by rfl))⟩,
  ⟨30338, .support (SupportBatch93.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok21 (by rfl) (by rfl))⟩,
  ⟨30346, .support (SupportBatch93.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok22 (by rfl) (by rfl))⟩,
  ⟨30347, .support (SupportBatch93.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok23 (by rfl) (by rfl))⟩,
  ⟨30349, .support (SupportBatch93.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch93.ok23 (by rfl) (by rfl))⟩,
  ⟨30352, .support (SupportBatch93.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch93.ok23 (by rfl) (by rfl))⟩,
  ⟨30357, .support (SupportBatch93.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch93.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block469.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block469.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes469
