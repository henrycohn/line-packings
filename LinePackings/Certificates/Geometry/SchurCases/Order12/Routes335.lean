module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block335
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch67
public import LinePackings.Certificates.Cases.Order12.SupportBatch68

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes335
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19003, .support (SupportBatch67.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok42 (by rfl) (by rfl))⟩,
  ⟨19004, .support (SupportBatch67.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok42 (by rfl) (by rfl))⟩,
  ⟨19005, .support (SupportBatch67.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok42 (by rfl) (by rfl))⟩,
  ⟨19006, .support (SupportBatch67.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok42 (by rfl) (by rfl))⟩,
  ⟨19007, .support (SupportBatch67.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok43 (by rfl) (by rfl))⟩,
  ⟨19008, .support (SupportBatch67.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok43 (by rfl) (by rfl))⟩,
  ⟨19009, .support (SupportBatch67.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok43 (by rfl) (by rfl))⟩,
  ⟨19011, .support (SupportBatch67.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok43 (by rfl) (by rfl))⟩,
  ⟨19013, .support (SupportBatch67.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok44 (by rfl) (by rfl))⟩,
  ⟨19014, .support (SupportBatch67.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok44 (by rfl) (by rfl))⟩,
  ⟨19017, .support (SupportBatch67.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok45 (by rfl) (by rfl))⟩,
  ⟨19023, .support (SupportBatch68.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch68.ok0 (by rfl) (by rfl))⟩,
  ⟨19028, .support (SupportBatch68.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch68.ok1 (by rfl) (by rfl))⟩,
  ⟨19030, .support (SupportBatch68.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch68.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block335.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block335.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes335
