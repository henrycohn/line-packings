module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block88
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch21

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes88
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5907, .support (SupportBatch21.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok13 (by rfl) (by rfl))⟩,
  ⟨5908, .support (SupportBatch21.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok13 (by rfl) (by rfl))⟩,
  ⟨5909, .support (SupportBatch21.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok14 (by rfl) (by rfl))⟩,
  ⟨5910, .support (SupportBatch21.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok14 (by rfl) (by rfl))⟩,
  ⟨5911, .support (SupportBatch21.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok14 (by rfl) (by rfl))⟩,
  ⟨5912, .support (SupportBatch21.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok14 (by rfl) (by rfl))⟩,
  ⟨5913, .support (SupportBatch21.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok15 (by rfl) (by rfl))⟩,
  ⟨5915, .support (SupportBatch21.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok15 (by rfl) (by rfl))⟩,
  ⟨5916, .support (SupportBatch21.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok15 (by rfl) (by rfl))⟩,
  ⟨5917, .support (SupportBatch21.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok15 (by rfl) (by rfl))⟩,
  ⟨5918, .support (SupportBatch21.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok16 (by rfl) (by rfl))⟩,
  ⟨5919, .support (SupportBatch21.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok16 (by rfl) (by rfl))⟩,
  ⟨5920, .support (SupportBatch21.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok16 (by rfl) (by rfl))⟩,
  ⟨5921, .support (SupportBatch21.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok16 (by rfl) (by rfl))⟩,
  ⟨5922, .support (SupportBatch21.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok17 (by rfl) (by rfl))⟩,
  ⟨5923, .support (SupportBatch21.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok17 (by rfl) (by rfl))⟩,
  ⟨5924, .support (SupportBatch21.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok17 (by rfl) (by rfl))⟩,
  ⟨5925, .support (SupportBatch21.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok17 (by rfl) (by rfl))⟩,
  ⟨5926, .support (SupportBatch21.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok18 (by rfl) (by rfl))⟩,
  ⟨5930, .support (SupportBatch21.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok18 (by rfl) (by rfl))⟩,
  ⟨5932, .support (SupportBatch21.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok18 (by rfl) (by rfl))⟩,
  ⟨5934, .support (SupportBatch21.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok18 (by rfl) (by rfl))⟩,
  ⟨5935, .support (SupportBatch21.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok19 (by rfl) (by rfl))⟩,
  ⟨5936, .support (SupportBatch21.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok19 (by rfl) (by rfl))⟩,
  ⟨5937, .support (SupportBatch21.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok19 (by rfl) (by rfl))⟩,
  ⟨5938, .support (SupportBatch21.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok19 (by rfl) (by rfl))⟩,
  ⟨5939, .support (SupportBatch21.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok20 (by rfl) (by rfl))⟩,
  ⟨5940, .support (SupportBatch21.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok20 (by rfl) (by rfl))⟩,
  ⟨5941, .support (SupportBatch21.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block88.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block88.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes88
