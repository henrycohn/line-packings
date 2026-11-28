module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block141
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch32

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes141
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9150, .support (SupportBatch32.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok37 (by rfl) (by rfl))⟩,
  ⟨9151, .support (SupportBatch32.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok37 (by rfl) (by rfl))⟩,
  ⟨9153, .support (SupportBatch32.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok37 (by rfl) (by rfl))⟩,
  ⟨9154, .support (SupportBatch32.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok37 (by rfl) (by rfl))⟩,
  ⟨9159, .support (SupportBatch32.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok38 (by rfl) (by rfl))⟩,
  ⟨9160, .support (SupportBatch32.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok38 (by rfl) (by rfl))⟩,
  ⟨9161, .support (SupportBatch32.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok38 (by rfl) (by rfl))⟩,
  ⟨9162, .support (SupportBatch32.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok38 (by rfl) (by rfl))⟩,
  ⟨9164, .support (SupportBatch32.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok39 (by rfl) (by rfl))⟩,
  ⟨9165, .support (SupportBatch32.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok39 (by rfl) (by rfl))⟩,
  ⟨9166, .support (SupportBatch32.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok39 (by rfl) (by rfl))⟩,
  ⟨9168, .support (SupportBatch32.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok39 (by rfl) (by rfl))⟩,
  ⟨9169, .support (SupportBatch32.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok40 (by rfl) (by rfl))⟩,
  ⟨9170, .support (SupportBatch32.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok40 (by rfl) (by rfl))⟩,
  ⟨9174, .support (SupportBatch32.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok40 (by rfl) (by rfl))⟩,
  ⟨9175, .support (SupportBatch32.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok40 (by rfl) (by rfl))⟩,
  ⟨9177, .support (SupportBatch32.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok41 (by rfl) (by rfl))⟩,
  ⟨9178, .support (SupportBatch32.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok41 (by rfl) (by rfl))⟩,
  ⟨9180, .support (SupportBatch32.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok41 (by rfl) (by rfl))⟩,
  ⟨9181, .support (SupportBatch32.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok41 (by rfl) (by rfl))⟩,
  ⟨9182, .support (SupportBatch32.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok42 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block141.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block141.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes141
