module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block167
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch48

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes167
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨24226, .support (SupportBatch48.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok38 (by rfl) (by rfl))⟩,
  ⟨24228, .support (SupportBatch48.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok39 (by rfl) (by rfl))⟩,
  ⟨24230, .support (SupportBatch48.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok39 (by rfl) (by rfl))⟩,
  ⟨24231, .support (SupportBatch48.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok39 (by rfl) (by rfl))⟩,
  ⟨24233, .support (SupportBatch48.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok40 (by rfl) (by rfl))⟩,
  ⟨24234, .support (SupportBatch48.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok40 (by rfl) (by rfl))⟩,
  ⟨24235, .support (SupportBatch48.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok40 (by rfl) (by rfl))⟩,
  ⟨24237, .support (SupportBatch48.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok40 (by rfl) (by rfl))⟩,
  ⟨24238, .support (SupportBatch48.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok41 (by rfl) (by rfl))⟩,
  ⟨24239, .support (SupportBatch48.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok41 (by rfl) (by rfl))⟩,
  ⟨24240, .support (SupportBatch48.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok41 (by rfl) (by rfl))⟩,
  ⟨24241, .support (SupportBatch48.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok41 (by rfl) (by rfl))⟩,
  ⟨24243, .support (SupportBatch48.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok42 (by rfl) (by rfl))⟩,
  ⟨24246, .support (SupportBatch48.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok42 (by rfl) (by rfl))⟩,
  ⟨24247, .support (SupportBatch48.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok42 (by rfl) (by rfl))⟩,
  ⟨24248, .support (SupportBatch48.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok42 (by rfl) (by rfl))⟩,
  ⟨24250, .support (SupportBatch48.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok43 (by rfl) (by rfl))⟩,
  ⟨24251, .support (SupportBatch48.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok43 (by rfl) (by rfl))⟩,
  ⟨24252, .support (SupportBatch48.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok43 (by rfl) (by rfl))⟩,
  ⟨24253, .support (SupportBatch48.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok43 (by rfl) (by rfl))⟩,
  ⟨24255, .support (SupportBatch48.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok44 (by rfl) (by rfl))⟩,
  ⟨24259, .support (SupportBatch48.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok44 (by rfl) (by rfl))⟩,
  ⟨24262, .support (SupportBatch48.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok44 (by rfl) (by rfl))⟩,
  ⟨24263, .support (SupportBatch48.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok44 (by rfl) (by rfl))⟩,
  ⟨24266, .support (SupportBatch48.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok45 (by rfl) (by rfl))⟩,
  ⟨24272, .support (SupportBatch48.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok45 (by rfl) (by rfl))⟩,
  ⟨24275, .support (SupportBatch48.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok45 (by rfl) (by rfl))⟩,
  ⟨24277, .support (SupportBatch48.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok46 (by rfl) (by rfl))⟩,
  ⟨24278, .support (SupportBatch48.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok46 (by rfl) (by rfl))⟩,
  ⟨24280, .support (SupportBatch48.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok46 (by rfl) (by rfl))⟩,
  ⟨24282, .support (SupportBatch48.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok46 (by rfl) (by rfl))⟩,
  ⟨24283, .support (SupportBatch48.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok47 (by rfl) (by rfl))⟩,
  ⟨24288, .support (SupportBatch48.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok47 (by rfl) (by rfl))⟩,
  ⟨24289, .support (SupportBatch48.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block167.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block167.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes167
