module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block61
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch14
public import LinePackings.Certificates.Cases.Order12.SupportBatch15

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes61
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4248, .support (SupportBatch14.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok43 (by rfl) (by rfl))⟩,
  ⟨4261, .support (SupportBatch14.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok43 (by rfl) (by rfl))⟩,
  ⟨4264, .support (SupportBatch14.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok43 (by rfl) (by rfl))⟩,
  ⟨4266, .support (SupportBatch14.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok44 (by rfl) (by rfl))⟩,
  ⟨4279, .support (SupportBatch15.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok0 (by rfl) (by rfl))⟩,
  ⟨4293, .support (SupportBatch15.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok0 (by rfl) (by rfl))⟩,
  ⟨4295, .support (SupportBatch15.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok0 (by rfl) (by rfl))⟩,
  ⟨4296, .support (SupportBatch15.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok1 (by rfl) (by rfl))⟩,
  ⟨4299, .support (SupportBatch15.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok1 (by rfl) (by rfl))⟩,
  ⟨4301, .support (SupportBatch15.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok1 (by rfl) (by rfl))⟩,
  ⟨4302, .support (SupportBatch15.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok1 (by rfl) (by rfl))⟩,
  ⟨4305, .support (SupportBatch15.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok2 (by rfl) (by rfl))⟩,
  ⟨4307, .support (SupportBatch15.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok2 (by rfl) (by rfl))⟩,
  ⟨4308, .support (SupportBatch15.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok2 (by rfl) (by rfl))⟩,
  ⟨4314, .support (SupportBatch15.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok2 (by rfl) (by rfl))⟩,
  ⟨4315, .support (SupportBatch15.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok3 (by rfl) (by rfl))⟩,
  ⟨4316, .support (SupportBatch15.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok3 (by rfl) (by rfl))⟩,
  ⟨4317, .support (SupportBatch15.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok3 (by rfl) (by rfl))⟩,
  ⟨4318, .support (SupportBatch15.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok3 (by rfl) (by rfl))⟩,
  ⟨4319, .support (SupportBatch15.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok4 (by rfl) (by rfl))⟩,
  ⟨4320, .support (SupportBatch15.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok4 (by rfl) (by rfl))⟩,
  ⟨4321, .support (SupportBatch15.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok4 (by rfl) (by rfl))⟩,
  ⟨4322, .support (SupportBatch15.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok4 (by rfl) (by rfl))⟩,
  ⟨4324, .support (SupportBatch15.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok5 (by rfl) (by rfl))⟩,
  ⟨4326, .support (SupportBatch15.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok5 (by rfl) (by rfl))⟩,
  ⟨4327, .support (SupportBatch15.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok5 (by rfl) (by rfl))⟩,
  ⟨4328, .support (SupportBatch15.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok5 (by rfl) (by rfl))⟩,
  ⟨4329, .support (SupportBatch15.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok6 (by rfl) (by rfl))⟩,
  ⟨4330, .support (SupportBatch15.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok6 (by rfl) (by rfl))⟩,
  ⟨4331, .support (SupportBatch15.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok6 (by rfl) (by rfl))⟩,
  ⟨4332, .support (SupportBatch15.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok6 (by rfl) (by rfl))⟩,
  ⟨4334, .support (SupportBatch15.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok7 (by rfl) (by rfl))⟩,
  ⟨4336, .support (SupportBatch15.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok7 (by rfl) (by rfl))⟩,
  ⟨4340, .support (SupportBatch15.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok7 (by rfl) (by rfl))⟩,
  ⟨4342, .support (SupportBatch15.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok7 (by rfl) (by rfl))⟩,
  ⟨4345, .support (SupportBatch15.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok8 (by rfl) (by rfl))⟩,
  ⟨4349, .support (SupportBatch15.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok8 (by rfl) (by rfl))⟩,
  ⟨4353, .support (SupportBatch15.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok9 (by rfl) (by rfl))⟩,
  ⟨4356, .support (SupportBatch15.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok9 (by rfl) (by rfl))⟩,
  ⟨4358, .support (SupportBatch15.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok9 (by rfl) (by rfl))⟩,
  ⟨4359, .support (SupportBatch15.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok9 (by rfl) (by rfl))⟩,
  ⟨4360, .support (SupportBatch15.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok10 (by rfl) (by rfl))⟩,
  ⟨4361, .support (SupportBatch15.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok10 (by rfl) (by rfl))⟩,
  ⟨4363, .support (SupportBatch15.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block61.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block61.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes61
