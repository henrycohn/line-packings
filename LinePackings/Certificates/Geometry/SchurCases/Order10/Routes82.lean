module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block82
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes82
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨9208, .support (SupportBatch9.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok3 (by rfl) (by rfl))⟩,
  ⟨9209, .support (SupportBatch9.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok4 (by rfl) (by rfl))⟩,
  ⟨9210, .support (SupportBatch9.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok4 (by rfl) (by rfl))⟩,
  ⟨9213, .support (SupportBatch9.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok4 (by rfl) (by rfl))⟩,
  ⟨9313, .support (SupportBatch9.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok5 (by rfl) (by rfl))⟩,
  ⟨9316, .support (SupportBatch9.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok5 (by rfl) (by rfl))⟩,
  ⟨9365, .support (SupportBatch9.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok5 (by rfl) (by rfl))⟩,
  ⟨9376, .support (SupportBatch9.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok6 (by rfl) (by rfl))⟩,
  ⟨9450, .support (SupportBatch9.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok6 (by rfl) (by rfl))⟩,
  ⟨9622, .support (SupportBatch9.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok6 (by rfl) (by rfl))⟩,
  ⟨9835, .support (SupportBatch9.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok7 (by rfl) (by rfl))⟩,
  ⟨9841, .support (SupportBatch9.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok7 (by rfl) (by rfl))⟩,
  ⟨9849, .support (SupportBatch9.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok7 (by rfl) (by rfl))⟩,
  ⟨9853, .support (SupportBatch9.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok8 (by rfl) (by rfl))⟩,
  ⟨9861, .support (SupportBatch9.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok8 (by rfl) (by rfl))⟩,
  ⟨9870, .support (SupportBatch9.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok8 (by rfl) (by rfl))⟩,
  ⟨9874, .support (SupportBatch9.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok8 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block82.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block82.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes82
