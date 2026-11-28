module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block337
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch68

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes337
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19075, .support (SupportBatch68.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok9 (by rfl) (by rfl))⟩,
  ⟨19076, .support (SupportBatch68.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok9 (by rfl) (by rfl))⟩,
  ⟨19077, .support (SupportBatch68.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok10 (by rfl) (by rfl))⟩,
  ⟨19078, .support (SupportBatch68.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok10 (by rfl) (by rfl))⟩,
  ⟨19079, .support (SupportBatch68.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok10 (by rfl) (by rfl))⟩,
  ⟨19080, .support (SupportBatch68.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok10 (by rfl) (by rfl))⟩,
  ⟨19082, .support (SupportBatch68.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok11 (by rfl) (by rfl))⟩,
  ⟨19083, .support (SupportBatch68.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok11 (by rfl) (by rfl))⟩,
  ⟨19084, .support (SupportBatch68.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok11 (by rfl) (by rfl))⟩,
  ⟨19085, .support (SupportBatch68.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok11 (by rfl) (by rfl))⟩,
  ⟨19089, .support (SupportBatch68.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok12 (by rfl) (by rfl))⟩,
  ⟨19091, .support (SupportBatch68.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok12 (by rfl) (by rfl))⟩,
  ⟨19093, .support (SupportBatch68.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok12 (by rfl) (by rfl))⟩,
  ⟨19095, .support (SupportBatch68.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch68.ok12 (by rfl) (by rfl))⟩,
  ⟨19096, .support (SupportBatch68.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok13 (by rfl) (by rfl))⟩,
  ⟨19098, .support (SupportBatch68.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok13 (by rfl) (by rfl))⟩,
  ⟨19100, .support (SupportBatch68.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok13 (by rfl) (by rfl))⟩,
  ⟨19105, .support (SupportBatch68.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok14 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block337.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block337.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes337
