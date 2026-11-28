module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block56
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch14

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes56
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4015, .support (SupportBatch14.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok3 (by rfl) (by rfl))⟩,
  ⟨4016, .support (SupportBatch14.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok3 (by rfl) (by rfl))⟩,
  ⟨4017, .support (SupportBatch14.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok4 (by rfl) (by rfl))⟩,
  ⟨4018, .support (SupportBatch14.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok4 (by rfl) (by rfl))⟩,
  ⟨4019, .support (SupportBatch14.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok4 (by rfl) (by rfl))⟩,
  ⟨4020, .support (SupportBatch14.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok4 (by rfl) (by rfl))⟩,
  ⟨4021, .support (SupportBatch14.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok5 (by rfl) (by rfl))⟩,
  ⟨4022, .support (SupportBatch14.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok5 (by rfl) (by rfl))⟩,
  ⟨4023, .support (SupportBatch14.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok5 (by rfl) (by rfl))⟩,
  ⟨4024, .support (SupportBatch14.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok5 (by rfl) (by rfl))⟩,
  ⟨4025, .support (SupportBatch14.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok6 (by rfl) (by rfl))⟩,
  ⟨4026, .support (SupportBatch14.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok6 (by rfl) (by rfl))⟩,
  ⟨4027, .support (SupportBatch14.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok6 (by rfl) (by rfl))⟩,
  ⟨4028, .support (SupportBatch14.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok6 (by rfl) (by rfl))⟩,
  ⟨4029, .support (SupportBatch14.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok7 (by rfl) (by rfl))⟩,
  ⟨4030, .support (SupportBatch14.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok7 (by rfl) (by rfl))⟩,
  ⟨4031, .support (SupportBatch14.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok7 (by rfl) (by rfl))⟩,
  ⟨4032, .support (SupportBatch14.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok7 (by rfl) (by rfl))⟩,
  ⟨4034, .support (SupportBatch14.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok8 (by rfl) (by rfl))⟩,
  ⟨4035, .support (SupportBatch14.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok8 (by rfl) (by rfl))⟩,
  ⟨4036, .support (SupportBatch14.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok8 (by rfl) (by rfl))⟩,
  ⟨4037, .support (SupportBatch14.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok8 (by rfl) (by rfl))⟩,
  ⟨4038, .support (SupportBatch14.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok9 (by rfl) (by rfl))⟩,
  ⟨4040, .support (SupportBatch14.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok9 (by rfl) (by rfl))⟩,
  ⟨4042, .support (SupportBatch14.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok9 (by rfl) (by rfl))⟩,
  ⟨4043, .support (SupportBatch14.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok9 (by rfl) (by rfl))⟩,
  ⟨4044, .support (SupportBatch14.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok10 (by rfl) (by rfl))⟩,
  ⟨4045, .support (SupportBatch14.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok10 (by rfl) (by rfl))⟩,
  ⟨4046, .support (SupportBatch14.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block56.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block56.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes56
