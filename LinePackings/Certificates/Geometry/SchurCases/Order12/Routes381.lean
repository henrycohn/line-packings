module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block381
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch75

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes381
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21229, .support (SupportBatch75.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok4 (by rfl) (by rfl))⟩,
  ⟨21233, .support (SupportBatch75.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok4 (by rfl) (by rfl))⟩,
  ⟨21234, .support (SupportBatch75.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok4 (by rfl) (by rfl))⟩,
  ⟨21235, .support (SupportBatch75.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok5 (by rfl) (by rfl))⟩,
  ⟨21237, .support (SupportBatch75.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok5 (by rfl) (by rfl))⟩,
  ⟨21239, .support (SupportBatch75.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok5 (by rfl) (by rfl))⟩,
  ⟨21240, .support (SupportBatch75.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok5 (by rfl) (by rfl))⟩,
  ⟨21241, .support (SupportBatch75.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok6 (by rfl) (by rfl))⟩,
  ⟨21242, .support (SupportBatch75.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok6 (by rfl) (by rfl))⟩,
  ⟨21248, .support (SupportBatch75.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok6 (by rfl) (by rfl))⟩,
  ⟨21251, .support (SupportBatch75.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok6 (by rfl) (by rfl))⟩,
  ⟨21255, .support (SupportBatch75.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok7 (by rfl) (by rfl))⟩,
  ⟨21265, .support (SupportBatch75.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok7 (by rfl) (by rfl))⟩,
  ⟨21291, .support (SupportBatch75.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok7 (by rfl) (by rfl))⟩,
  ⟨21293, .support (SupportBatch75.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok7 (by rfl) (by rfl))⟩,
  ⟨21296, .support (SupportBatch75.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok8 (by rfl) (by rfl))⟩,
  ⟨21297, .support (SupportBatch75.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok8 (by rfl) (by rfl))⟩,
  ⟨21301, .support (SupportBatch75.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok8 (by rfl) (by rfl))⟩,
  ⟨21315, .support (SupportBatch75.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok8 (by rfl) (by rfl))⟩,
  ⟨21322, .support (SupportBatch75.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block381.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block381.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes381
