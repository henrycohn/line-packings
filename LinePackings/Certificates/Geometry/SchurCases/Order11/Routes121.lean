module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block121
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch37

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes121
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨17002, .support (SupportBatch37.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok34 (by rfl) (by rfl))⟩,
  ⟨17004, .support (SupportBatch37.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok35 (by rfl) (by rfl))⟩,
  ⟨17005, .support (SupportBatch37.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok35 (by rfl) (by rfl))⟩,
  ⟨17007, .support (SupportBatch37.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok35 (by rfl) (by rfl))⟩,
  ⟨17011, .support (SupportBatch37.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok35 (by rfl) (by rfl))⟩,
  ⟨17012, .support (SupportBatch37.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok36 (by rfl) (by rfl))⟩,
  ⟨17013, .support (SupportBatch37.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok36 (by rfl) (by rfl))⟩,
  ⟨17015, .support (SupportBatch37.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok36 (by rfl) (by rfl))⟩,
  ⟨17016, .support (SupportBatch37.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok36 (by rfl) (by rfl))⟩,
  ⟨17017, .support (SupportBatch37.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok37 (by rfl) (by rfl))⟩,
  ⟨17018, .support (SupportBatch37.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok37 (by rfl) (by rfl))⟩,
  ⟨17019, .support (SupportBatch37.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok37 (by rfl) (by rfl))⟩,
  ⟨17020, .support (SupportBatch37.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok37 (by rfl) (by rfl))⟩,
  ⟨17021, .support (SupportBatch37.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok38 (by rfl) (by rfl))⟩,
  ⟨17022, .support (SupportBatch37.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok38 (by rfl) (by rfl))⟩,
  ⟨17023, .support (SupportBatch37.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok38 (by rfl) (by rfl))⟩,
  ⟨17024, .support (SupportBatch37.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok38 (by rfl) (by rfl))⟩,
  ⟨17025, .support (SupportBatch37.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok39 (by rfl) (by rfl))⟩,
  ⟨17026, .support (SupportBatch37.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok39 (by rfl) (by rfl))⟩,
  ⟨17028, .support (SupportBatch37.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok39 (by rfl) (by rfl))⟩,
  ⟨17029, .support (SupportBatch37.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok40 (by rfl) (by rfl))⟩,
  ⟨17030, .support (SupportBatch37.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok40 (by rfl) (by rfl))⟩,
  ⟨17031, .support (SupportBatch37.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok40 (by rfl) (by rfl))⟩,
  ⟨17032, .support (SupportBatch37.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok40 (by rfl) (by rfl))⟩,
  ⟨17033, .support (SupportBatch37.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok41 (by rfl) (by rfl))⟩,
  ⟨17035, .support (SupportBatch37.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok41 (by rfl) (by rfl))⟩,
  ⟨17036, .support (SupportBatch37.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok41 (by rfl) (by rfl))⟩,
  ⟨17037, .support (SupportBatch37.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok41 (by rfl) (by rfl))⟩,
  ⟨17038, .support (SupportBatch37.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok42 (by rfl) (by rfl))⟩,
  ⟨17039, .support (SupportBatch37.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok42 (by rfl) (by rfl))⟩,
  ⟨17040, .support (SupportBatch37.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok42 (by rfl) (by rfl))⟩,
  ⟨17041, .support (SupportBatch37.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok42 (by rfl) (by rfl))⟩,
  ⟨17042, .support (SupportBatch37.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok43 (by rfl) (by rfl))⟩,
  ⟨17043, .support (SupportBatch37.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok43 (by rfl) (by rfl))⟩,
  ⟨17044, .support (SupportBatch37.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok43 (by rfl) (by rfl))⟩,
  ⟨17045, .support (SupportBatch37.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok43 (by rfl) (by rfl))⟩,
  ⟨17046, .support (SupportBatch37.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok44 (by rfl) (by rfl))⟩,
  ⟨17047, .support (SupportBatch37.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok44 (by rfl) (by rfl))⟩,
  ⟨17048, .support (SupportBatch37.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok44 (by rfl) (by rfl))⟩,
  ⟨17049, .support (SupportBatch37.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok44 (by rfl) (by rfl))⟩,
  ⟨17050, .support (SupportBatch37.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok45 (by rfl) (by rfl))⟩,
  ⟨17051, .support (SupportBatch37.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok45 (by rfl) (by rfl))⟩,
  ⟨17052, .support (SupportBatch37.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok45 (by rfl) (by rfl))⟩,
  ⟨17053, .support (SupportBatch37.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok45 (by rfl) (by rfl))⟩,
  ⟨17055, .support (SupportBatch37.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok46 (by rfl) (by rfl))⟩,
  ⟨17056, .support (SupportBatch37.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok46 (by rfl) (by rfl))⟩,
  ⟨17057, .support (SupportBatch37.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok46 (by rfl) (by rfl))⟩,
  ⟨17058, .support (SupportBatch37.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok46 (by rfl) (by rfl))⟩,
  ⟨17059, .support (SupportBatch37.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block121.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block121.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes121
