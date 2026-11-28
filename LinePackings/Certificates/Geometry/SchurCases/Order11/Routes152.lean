module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block152
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch45

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes152
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨22016, .support (SupportBatch45.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok37 (by rfl) (by rfl))⟩,
  ⟨22018, .support (SupportBatch45.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok37 (by rfl) (by rfl))⟩,
  ⟨22023, .support (SupportBatch45.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok37 (by rfl) (by rfl))⟩,
  ⟨22031, .support (SupportBatch45.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok38 (by rfl) (by rfl))⟩,
  ⟨22033, .support (SupportBatch45.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok38 (by rfl) (by rfl))⟩,
  ⟨22034, .support (SupportBatch45.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok38 (by rfl) (by rfl))⟩,
  ⟨22036, .support (SupportBatch45.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok38 (by rfl) (by rfl))⟩,
  ⟨22038, .support (SupportBatch45.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok39 (by rfl) (by rfl))⟩,
  ⟨22040, .support (SupportBatch45.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok39 (by rfl) (by rfl))⟩,
  ⟨22041, .support (SupportBatch45.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok39 (by rfl) (by rfl))⟩,
  ⟨22064, .support (SupportBatch45.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok39 (by rfl) (by rfl))⟩,
  ⟨22069, .support (SupportBatch45.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok40 (by rfl) (by rfl))⟩,
  ⟨22074, .support (SupportBatch45.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok40 (by rfl) (by rfl))⟩,
  ⟨22076, .support (SupportBatch45.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok40 (by rfl) (by rfl))⟩,
  ⟨22078, .support (SupportBatch45.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok40 (by rfl) (by rfl))⟩,
  ⟨22079, .support (SupportBatch45.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok41 (by rfl) (by rfl))⟩,
  ⟨22082, .support (SupportBatch45.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok41 (by rfl) (by rfl))⟩,
  ⟨22084, .support (SupportBatch45.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok41 (by rfl) (by rfl))⟩,
  ⟨22091, .support (SupportBatch45.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok41 (by rfl) (by rfl))⟩,
  ⟨22101, .support (SupportBatch45.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok42 (by rfl) (by rfl))⟩,
  ⟨22139, .support (SupportBatch45.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok42 (by rfl) (by rfl))⟩,
  ⟨22145, .support (SupportBatch45.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok42 (by rfl) (by rfl))⟩,
  ⟨22147, .support (SupportBatch45.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok42 (by rfl) (by rfl))⟩,
  ⟨22153, .support (SupportBatch45.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok43 (by rfl) (by rfl))⟩,
  ⟨22161, .support (SupportBatch45.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok43 (by rfl) (by rfl))⟩,
  ⟨22165, .support (SupportBatch45.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok43 (by rfl) (by rfl))⟩,
  ⟨22169, .support (SupportBatch45.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok43 (by rfl) (by rfl))⟩,
  ⟨22191, .support (SupportBatch45.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok44 (by rfl) (by rfl))⟩,
  ⟨22247, .support (SupportBatch45.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok44 (by rfl) (by rfl))⟩,
  ⟨22248, .support (SupportBatch45.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok45 (by rfl) (by rfl))⟩,
  ⟨22251, .support (SupportBatch45.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok45 (by rfl) (by rfl))⟩,
  ⟨22252, .support (SupportBatch45.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok45 (by rfl) (by rfl))⟩,
  ⟨22255, .support (SupportBatch45.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok46 (by rfl) (by rfl))⟩,
  ⟨22257, .support (SupportBatch45.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok46 (by rfl) (by rfl))⟩,
  ⟨22258, .support (SupportBatch45.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok46 (by rfl) (by rfl))⟩,
  ⟨22264, .support (SupportBatch45.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block152.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block152.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes152
