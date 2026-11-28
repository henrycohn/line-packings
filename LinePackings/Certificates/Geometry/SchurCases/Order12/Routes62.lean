module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block62
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch15

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes62
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4364, .support (SupportBatch15.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok11 (by rfl) (by rfl))⟩,
  ⟨4375, .support (SupportBatch15.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok11 (by rfl) (by rfl))⟩,
  ⟨4378, .support (SupportBatch15.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok11 (by rfl) (by rfl))⟩,
  ⟨4385, .support (SupportBatch15.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok11 (by rfl) (by rfl))⟩,
  ⟨4391, .support (SupportBatch15.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok12 (by rfl) (by rfl))⟩,
  ⟨4394, .support (SupportBatch15.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok12 (by rfl) (by rfl))⟩,
  ⟨4395, .support (SupportBatch15.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok12 (by rfl) (by rfl))⟩,
  ⟨4396, .support (SupportBatch15.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok12 (by rfl) (by rfl))⟩,
  ⟨4397, .support (SupportBatch15.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok13 (by rfl) (by rfl))⟩,
  ⟨4398, .support (SupportBatch15.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok13 (by rfl) (by rfl))⟩,
  ⟨4404, .support (SupportBatch15.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok13 (by rfl) (by rfl))⟩,
  ⟨4405, .support (SupportBatch15.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok13 (by rfl) (by rfl))⟩,
  ⟨4407, .support (SupportBatch15.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok14 (by rfl) (by rfl))⟩,
  ⟨4413, .support (SupportBatch15.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok14 (by rfl) (by rfl))⟩,
  ⟨4417, .support (SupportBatch15.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok14 (by rfl) (by rfl))⟩,
  ⟨4433, .support (SupportBatch15.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok14 (by rfl) (by rfl))⟩,
  ⟨4435, .support (SupportBatch15.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok15 (by rfl) (by rfl))⟩,
  ⟨4437, .support (SupportBatch15.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok15 (by rfl) (by rfl))⟩,
  ⟨4438, .support (SupportBatch15.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok15 (by rfl) (by rfl))⟩,
  ⟨4439, .support (SupportBatch15.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok15 (by rfl) (by rfl))⟩,
  ⟨4440, .support (SupportBatch15.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok16 (by rfl) (by rfl))⟩,
  ⟨4441, .support (SupportBatch15.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok16 (by rfl) (by rfl))⟩,
  ⟨4443, .support (SupportBatch15.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok16 (by rfl) (by rfl))⟩,
  ⟨4444, .support (SupportBatch15.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok16 (by rfl) (by rfl))⟩,
  ⟨4447, .support (SupportBatch15.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok17 (by rfl) (by rfl))⟩,
  ⟨4449, .support (SupportBatch15.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok17 (by rfl) (by rfl))⟩,
  ⟨4453, .support (SupportBatch15.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok17 (by rfl) (by rfl))⟩,
  ⟨4457, .support (SupportBatch15.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok17 (by rfl) (by rfl))⟩,
  ⟨4459, .support (SupportBatch15.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok18 (by rfl) (by rfl))⟩,
  ⟨4461, .support (SupportBatch15.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok18 (by rfl) (by rfl))⟩,
  ⟨4463, .support (SupportBatch15.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok18 (by rfl) (by rfl))⟩,
  ⟨4467, .support (SupportBatch15.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok18 (by rfl) (by rfl))⟩,
  ⟨4471, .support (SupportBatch15.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok19 (by rfl) (by rfl))⟩,
  ⟨4473, .support (SupportBatch15.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok19 (by rfl) (by rfl))⟩,
  ⟨4475, .support (SupportBatch15.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok19 (by rfl) (by rfl))⟩,
  ⟨4497, .support (SupportBatch15.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok19 (by rfl) (by rfl))⟩,
  ⟨4498, .positive (stress1Chunk_sound StressBatch1.ok2 4498 (by decide))⟩,
  ⟨4499, .support (SupportBatch15.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok20 (by rfl) (by rfl))⟩,
  ⟨4500, .support (SupportBatch15.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok20 (by rfl) (by rfl))⟩,
  ⟨4501, .support (SupportBatch15.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok20 (by rfl) (by rfl))⟩,
  ⟨4502, .support (SupportBatch15.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block62.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block62.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes62
