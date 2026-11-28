module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block275
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch57

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes275
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15887, .support (SupportBatch57.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok28 (by rfl) (by rfl))⟩,
  ⟨15888, .support (SupportBatch57.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok28 (by rfl) (by rfl))⟩,
  ⟨15890, .support (SupportBatch57.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok29 (by rfl) (by rfl))⟩,
  ⟨15892, .support (SupportBatch57.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok29 (by rfl) (by rfl))⟩,
  ⟨15893, .support (SupportBatch57.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok29 (by rfl) (by rfl))⟩,
  ⟨15895, .support (SupportBatch57.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok29 (by rfl) (by rfl))⟩,
  ⟨15896, .support (SupportBatch57.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok30 (by rfl) (by rfl))⟩,
  ⟨15897, .support (SupportBatch57.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok30 (by rfl) (by rfl))⟩,
  ⟨15898, .support (SupportBatch57.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok30 (by rfl) (by rfl))⟩,
  ⟨15899, .support (SupportBatch57.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok30 (by rfl) (by rfl))⟩,
  ⟨15900, .support (SupportBatch57.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok31 (by rfl) (by rfl))⟩,
  ⟨15901, .support (SupportBatch57.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok31 (by rfl) (by rfl))⟩,
  ⟨15902, .support (SupportBatch57.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok31 (by rfl) (by rfl))⟩,
  ⟨15905, .support (SupportBatch57.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok32 (by rfl) (by rfl))⟩,
  ⟨15907, .support (SupportBatch57.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok32 (by rfl) (by rfl))⟩,
  ⟨15908, .support (SupportBatch57.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok32 (by rfl) (by rfl))⟩,
  ⟨15910, .support (SupportBatch57.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok33 (by rfl) (by rfl))⟩,
  ⟨15911, .support (SupportBatch57.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok33 (by rfl) (by rfl))⟩,
  ⟨15912, .support (SupportBatch57.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok33 (by rfl) (by rfl))⟩,
  ⟨15913, .support (SupportBatch57.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok33 (by rfl) (by rfl))⟩,
  ⟨15914, .support (SupportBatch57.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok34 (by rfl) (by rfl))⟩,
  ⟨15915, .support (SupportBatch57.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok34 (by rfl) (by rfl))⟩,
  ⟨15916, .support (SupportBatch57.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok34 (by rfl) (by rfl))⟩,
  ⟨15917, .support (SupportBatch57.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok34 (by rfl) (by rfl))⟩,
  ⟨15919, .support (SupportBatch57.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block275.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block275.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes275
