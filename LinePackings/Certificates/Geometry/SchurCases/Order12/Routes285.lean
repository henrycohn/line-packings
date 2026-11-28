module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block285
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch59

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes285
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨16906, .support (SupportBatch59.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok38 (by rfl) (by rfl))⟩,
  ⟨16907, .support (SupportBatch59.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok38 (by rfl) (by rfl))⟩,
  ⟨16908, .support (SupportBatch59.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok38 (by rfl) (by rfl))⟩,
  ⟨16909, .support (SupportBatch59.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok38 (by rfl) (by rfl))⟩,
  ⟨16911, .support (SupportBatch59.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok39 (by rfl) (by rfl))⟩,
  ⟨16912, .support (SupportBatch59.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok39 (by rfl) (by rfl))⟩,
  ⟨16913, .support (SupportBatch59.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok39 (by rfl) (by rfl))⟩,
  ⟨16916, .support (SupportBatch59.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok39 (by rfl) (by rfl))⟩,
  ⟨16922, .support (SupportBatch59.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok40 (by rfl) (by rfl))⟩,
  ⟨16924, .support (SupportBatch59.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok40 (by rfl) (by rfl))⟩,
  ⟨16925, .support (SupportBatch59.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok40 (by rfl) (by rfl))⟩,
  ⟨16927, .support (SupportBatch59.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok40 (by rfl) (by rfl))⟩,
  ⟨16929, .support (SupportBatch59.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok41 (by rfl) (by rfl))⟩,
  ⟨16933, .support (SupportBatch59.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok41 (by rfl) (by rfl))⟩,
  ⟨16935, .support (SupportBatch59.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok41 (by rfl) (by rfl))⟩,
  ⟨16936, .support (SupportBatch59.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok41 (by rfl) (by rfl))⟩,
  ⟨16937, .support (SupportBatch59.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok42 (by rfl) (by rfl))⟩,
  ⟨16939, .support (SupportBatch59.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok42 (by rfl) (by rfl))⟩,
  ⟨16940, .support (SupportBatch59.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok42 (by rfl) (by rfl))⟩,
  ⟨16941, .support (SupportBatch59.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok42 (by rfl) (by rfl))⟩,
  ⟨16947, .support (SupportBatch59.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok43 (by rfl) (by rfl))⟩,
  ⟨16948, .support (SupportBatch59.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok43 (by rfl) (by rfl))⟩,
  ⟨16949, .support (SupportBatch59.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok43 (by rfl) (by rfl))⟩,
  ⟨16950, .support (SupportBatch59.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok44 (by rfl) (by rfl))⟩,
  ⟨16951, .support (SupportBatch59.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok44 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block285.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block285.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes285
