module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block365
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch72

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes365
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20159, .support (SupportBatch72.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok30 (by rfl) (by rfl))⟩,
  ⟨20165, .support (SupportBatch72.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok30 (by rfl) (by rfl))⟩,
  ⟨20168, .support (SupportBatch72.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok30 (by rfl) (by rfl))⟩,
  ⟨20171, .support (SupportBatch72.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok30 (by rfl) (by rfl))⟩,
  ⟨20176, .support (SupportBatch72.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok31 (by rfl) (by rfl))⟩,
  ⟨20178, .support (SupportBatch72.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok31 (by rfl) (by rfl))⟩,
  ⟨20190, .support (SupportBatch72.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok31 (by rfl) (by rfl))⟩,
  ⟨20192, .support (SupportBatch72.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok32 (by rfl) (by rfl))⟩,
  ⟨20194, .support (SupportBatch72.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok32 (by rfl) (by rfl))⟩,
  ⟨20195, .support (SupportBatch72.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok32 (by rfl) (by rfl))⟩,
  ⟨20197, .support (SupportBatch72.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok32 (by rfl) (by rfl))⟩,
  ⟨20198, .support (SupportBatch72.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok33 (by rfl) (by rfl))⟩,
  ⟨20199, .support (SupportBatch72.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok33 (by rfl) (by rfl))⟩,
  ⟨20200, .support (SupportBatch72.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok33 (by rfl) (by rfl))⟩,
  ⟨20201, .support (SupportBatch72.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok33 (by rfl) (by rfl))⟩,
  ⟨20202, .support (SupportBatch72.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block365.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block365.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes365
