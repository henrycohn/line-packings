module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block347
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch69
public import LinePackings.Certificates.Cases.Order12.SupportBatch70

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes347
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19482, .support (SupportBatch69.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok29 (by rfl) (by rfl))⟩,
  ⟨19483, .support (SupportBatch69.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok30 (by rfl) (by rfl))⟩,
  ⟨19484, .support (SupportBatch69.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok30 (by rfl) (by rfl))⟩,
  ⟨19486, .support (SupportBatch69.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok30 (by rfl) (by rfl))⟩,
  ⟨19494, .support (SupportBatch69.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok30 (by rfl) (by rfl))⟩,
  ⟨19495, .support (SupportBatch69.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok31 (by rfl) (by rfl))⟩,
  ⟨19496, .support (SupportBatch69.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok31 (by rfl) (by rfl))⟩,
  ⟨19497, .support (SupportBatch69.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok31 (by rfl) (by rfl))⟩,
  ⟨19499, .support (SupportBatch69.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok31 (by rfl) (by rfl))⟩,
  ⟨19500, .support (SupportBatch69.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok32 (by rfl) (by rfl))⟩,
  ⟨19501, .support (SupportBatch69.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok32 (by rfl) (by rfl))⟩,
  ⟨19502, .support (SupportBatch69.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok32 (by rfl) (by rfl))⟩,
  ⟨19503, .support (SupportBatch69.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok32 (by rfl) (by rfl))⟩,
  ⟨19504, .support (SupportBatch69.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok33 (by rfl) (by rfl))⟩,
  ⟨19505, .support (SupportBatch70.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok0 (by rfl) (by rfl))⟩,
  ⟨19506, .support (SupportBatch70.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok0 (by rfl) (by rfl))⟩,
  ⟨19508, .support (SupportBatch70.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok0 (by rfl) (by rfl))⟩,
  ⟨19509, .support (SupportBatch70.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok0 (by rfl) (by rfl))⟩,
  ⟨19510, .support (SupportBatch70.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok1 (by rfl) (by rfl))⟩,
  ⟨19511, .support (SupportBatch70.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok1 (by rfl) (by rfl))⟩,
  ⟨19512, .support (SupportBatch70.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok1 (by rfl) (by rfl))⟩,
  ⟨19513, .support (SupportBatch70.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok1 (by rfl) (by rfl))⟩,
  ⟨19515, .support (SupportBatch70.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok2 (by rfl) (by rfl))⟩,
  ⟨19516, .support (SupportBatch70.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block347.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block347.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes347
