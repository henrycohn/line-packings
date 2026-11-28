module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block260
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch54
public import LinePackings.Certificates.Cases.Order12.SupportBatch55

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes260
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15166, .support (SupportBatch54.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok38 (by rfl) (by rfl))⟩,
  ⟨15167, .support (SupportBatch54.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok38 (by rfl) (by rfl))⟩,
  ⟨15169, .support (SupportBatch54.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok39 (by rfl) (by rfl))⟩,
  ⟨15170, .support (SupportBatch54.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok39 (by rfl) (by rfl))⟩,
  ⟨15177, .support (SupportBatch54.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok39 (by rfl) (by rfl))⟩,
  ⟨15184, .support (SupportBatch54.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok39 (by rfl) (by rfl))⟩,
  ⟨15191, .support (SupportBatch54.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok40 (by rfl) (by rfl))⟩,
  ⟨15193, .support (SupportBatch54.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok40 (by rfl) (by rfl))⟩,
  ⟨15194, .support (SupportBatch54.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok40 (by rfl) (by rfl))⟩,
  ⟨15195, .support (SupportBatch54.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok40 (by rfl) (by rfl))⟩,
  ⟨15197, .support (SupportBatch54.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok41 (by rfl) (by rfl))⟩,
  ⟨15198, .support (SupportBatch54.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok41 (by rfl) (by rfl))⟩,
  ⟨15199, .support (SupportBatch54.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok41 (by rfl) (by rfl))⟩,
  ⟨15200, .support (SupportBatch54.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok41 (by rfl) (by rfl))⟩,
  ⟨15201, .support (SupportBatch54.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok42 (by rfl) (by rfl))⟩,
  ⟨15202, .support (SupportBatch54.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok42 (by rfl) (by rfl))⟩,
  ⟨15203, .support (SupportBatch54.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok42 (by rfl) (by rfl))⟩,
  ⟨15204, .support (SupportBatch54.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok42 (by rfl) (by rfl))⟩,
  ⟨15206, .support (SupportBatch54.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok43 (by rfl) (by rfl))⟩,
  ⟨15207, .support (SupportBatch54.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok43 (by rfl) (by rfl))⟩,
  ⟨15208, .support (SupportBatch54.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok43 (by rfl) (by rfl))⟩,
  ⟨15210, .support (SupportBatch55.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok0 (by rfl) (by rfl))⟩,
  ⟨15214, .support (SupportBatch55.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok0 (by rfl) (by rfl))⟩,
  ⟨15219, .support (SupportBatch55.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok1 (by rfl) (by rfl))⟩,
  ⟨15224, .support (SupportBatch55.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok1 (by rfl) (by rfl))⟩,
  ⟨15225, .support (SupportBatch55.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok2 (by rfl) (by rfl))⟩,
  ⟨15227, .support (SupportBatch55.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok2 (by rfl) (by rfl))⟩,
  ⟨15228, .support (SupportBatch55.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block260.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block260.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes260
