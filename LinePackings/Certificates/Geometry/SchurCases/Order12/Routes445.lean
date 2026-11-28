module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block445
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch87

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes445
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨26829, .support (SupportBatch87.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok30 (by rfl) (by rfl))⟩,
  ⟨26830, .support (SupportBatch87.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok31 (by rfl) (by rfl))⟩,
  ⟨26832, .support (SupportBatch87.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok31 (by rfl) (by rfl))⟩,
  ⟨26833, .support (SupportBatch87.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok31 (by rfl) (by rfl))⟩,
  ⟨26834, .support (SupportBatch87.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok32 (by rfl) (by rfl))⟩,
  ⟨26839, .support (SupportBatch87.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok32 (by rfl) (by rfl))⟩,
  ⟨26841, .support (SupportBatch87.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok33 (by rfl) (by rfl))⟩,
  ⟨26842, .support (SupportBatch87.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok33 (by rfl) (by rfl))⟩,
  ⟨26844, .support (SupportBatch87.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok33 (by rfl) (by rfl))⟩,
  ⟨26845, .support (SupportBatch87.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok33 (by rfl) (by rfl))⟩,
  ⟨26849, .support (SupportBatch87.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok34 (by rfl) (by rfl))⟩,
  ⟨26850, .support (SupportBatch87.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok34 (by rfl) (by rfl))⟩,
  ⟨26851, .support (SupportBatch87.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok34 (by rfl) (by rfl))⟩,
  ⟨26854, .support (SupportBatch87.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok34 (by rfl) (by rfl))⟩,
  ⟨26855, .support (SupportBatch87.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok35 (by rfl) (by rfl))⟩,
  ⟨26856, .support (SupportBatch87.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok35 (by rfl) (by rfl))⟩,
  ⟨26857, .support (SupportBatch87.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok35 (by rfl) (by rfl))⟩,
  ⟨26860, .support (SupportBatch87.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok35 (by rfl) (by rfl))⟩,
  ⟨26874, .support (SupportBatch87.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok36 (by rfl) (by rfl))⟩,
  ⟨26875, .support (SupportBatch87.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok37 (by rfl) (by rfl))⟩,
  ⟨26877, .support (SupportBatch87.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok37 (by rfl) (by rfl))⟩,
  ⟨26885, .support (SupportBatch87.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok37 (by rfl) (by rfl))⟩,
  ⟨26891, .support (SupportBatch87.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok38 (by rfl) (by rfl))⟩,
  ⟨26892, .support (SupportBatch87.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok38 (by rfl) (by rfl))⟩,
  ⟨26899, .support (SupportBatch87.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block445.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block445.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes445
