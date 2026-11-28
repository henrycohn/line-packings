module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block60
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch14

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes60
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4164, .support (SupportBatch14.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok33 (by rfl) (by rfl))⟩,
  ⟨4165, .support (SupportBatch14.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok33 (by rfl) (by rfl))⟩,
  ⟨4166, .support (SupportBatch14.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok33 (by rfl) (by rfl))⟩,
  ⟨4167, .support (SupportBatch14.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok34 (by rfl) (by rfl))⟩,
  ⟨4168, .support (SupportBatch14.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok34 (by rfl) (by rfl))⟩,
  ⟨4170, .support (SupportBatch14.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok34 (by rfl) (by rfl))⟩,
  ⟨4171, .support (SupportBatch14.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok34 (by rfl) (by rfl))⟩,
  ⟨4172, .support (SupportBatch14.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok35 (by rfl) (by rfl))⟩,
  ⟨4173, .support (SupportBatch14.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok35 (by rfl) (by rfl))⟩,
  ⟨4174, .support (SupportBatch14.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok35 (by rfl) (by rfl))⟩,
  ⟨4175, .support (SupportBatch14.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok35 (by rfl) (by rfl))⟩,
  ⟨4176, .support (SupportBatch14.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok36 (by rfl) (by rfl))⟩,
  ⟨4177, .support (SupportBatch14.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok36 (by rfl) (by rfl))⟩,
  ⟨4178, .support (SupportBatch14.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok36 (by rfl) (by rfl))⟩,
  ⟨4182, .support (SupportBatch14.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok36 (by rfl) (by rfl))⟩,
  ⟨4184, .support (SupportBatch14.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok37 (by rfl) (by rfl))⟩,
  ⟨4188, .support (SupportBatch14.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok37 (by rfl) (by rfl))⟩,
  ⟨4192, .support (SupportBatch14.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok37 (by rfl) (by rfl))⟩,
  ⟨4193, .support (SupportBatch14.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok37 (by rfl) (by rfl))⟩,
  ⟨4195, .support (SupportBatch14.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok38 (by rfl) (by rfl))⟩,
  ⟨4196, .support (SupportBatch14.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok38 (by rfl) (by rfl))⟩,
  ⟨4197, .support (SupportBatch14.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok38 (by rfl) (by rfl))⟩,
  ⟨4198, .support (SupportBatch14.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok38 (by rfl) (by rfl))⟩,
  ⟨4200, .support (SupportBatch14.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok39 (by rfl) (by rfl))⟩,
  ⟨4201, .support (SupportBatch14.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok39 (by rfl) (by rfl))⟩,
  ⟨4202, .support (SupportBatch14.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok39 (by rfl) (by rfl))⟩,
  ⟨4204, .support (SupportBatch14.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok39 (by rfl) (by rfl))⟩,
  ⟨4205, .support (SupportBatch14.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok40 (by rfl) (by rfl))⟩,
  ⟨4206, .support (SupportBatch14.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok40 (by rfl) (by rfl))⟩,
  ⟨4207, .support (SupportBatch14.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok40 (by rfl) (by rfl))⟩,
  ⟨4209, .support (SupportBatch14.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok40 (by rfl) (by rfl))⟩,
  ⟨4211, .support (SupportBatch14.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok41 (by rfl) (by rfl))⟩,
  ⟨4213, .support (SupportBatch14.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok41 (by rfl) (by rfl))⟩,
  ⟨4214, .support (SupportBatch14.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok41 (by rfl) (by rfl))⟩,
  ⟨4216, .support (SupportBatch14.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok41 (by rfl) (by rfl))⟩,
  ⟨4220, .support (SupportBatch14.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok42 (by rfl) (by rfl))⟩,
  ⟨4227, .support (SupportBatch14.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok42 (by rfl) (by rfl))⟩,
  ⟨4229, .support (SupportBatch14.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok42 (by rfl) (by rfl))⟩,
  ⟨4233, .support (SupportBatch14.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok42 (by rfl) (by rfl))⟩,
  ⟨4238, .support (SupportBatch14.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok43 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block60.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block60.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes60
