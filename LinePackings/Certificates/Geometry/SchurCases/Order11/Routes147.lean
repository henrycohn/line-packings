module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block147
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch44

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes147
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨20900, .support (SupportBatch44.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok33 (by rfl) (by rfl))⟩,
  ⟨20901, .support (SupportBatch44.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok33 (by rfl) (by rfl))⟩,
  ⟨20905, .support (SupportBatch44.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok33 (by rfl) (by rfl))⟩,
  ⟨20908, .support (SupportBatch44.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok33 (by rfl) (by rfl))⟩,
  ⟨20909, .support (SupportBatch44.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok34 (by rfl) (by rfl))⟩,
  ⟨20914, .support (SupportBatch44.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok34 (by rfl) (by rfl))⟩,
  ⟨20916, .support (SupportBatch44.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok34 (by rfl) (by rfl))⟩,
  ⟨20918, .support (SupportBatch44.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok34 (by rfl) (by rfl))⟩,
  ⟨20919, .support (SupportBatch44.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok35 (by rfl) (by rfl))⟩,
  ⟨20921, .support (SupportBatch44.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok35 (by rfl) (by rfl))⟩,
  ⟨20925, .support (SupportBatch44.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok35 (by rfl) (by rfl))⟩,
  ⟨20926, .support (SupportBatch44.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok35 (by rfl) (by rfl))⟩,
  ⟨20928, .support (SupportBatch44.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok36 (by rfl) (by rfl))⟩,
  ⟨20930, .support (SupportBatch44.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok36 (by rfl) (by rfl))⟩,
  ⟨20933, .support (SupportBatch44.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok36 (by rfl) (by rfl))⟩,
  ⟨20934, .support (SupportBatch44.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok37 (by rfl) (by rfl))⟩,
  ⟨20939, .support (SupportBatch44.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok37 (by rfl) (by rfl))⟩,
  ⟨20945, .support (SupportBatch44.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok37 (by rfl) (by rfl))⟩,
  ⟨20959, .support (SupportBatch44.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok37 (by rfl) (by rfl))⟩,
  ⟨20964, .support (SupportBatch44.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok38 (by rfl) (by rfl))⟩,
  ⟨20981, .support (SupportBatch44.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok38 (by rfl) (by rfl))⟩,
  ⟨21067, .support (SupportBatch44.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok38 (by rfl) (by rfl))⟩,
  ⟨21070, .support (SupportBatch44.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok39 (by rfl) (by rfl))⟩,
  ⟨21097, .support (SupportBatch44.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok39 (by rfl) (by rfl))⟩,
  ⟨21100, .support (SupportBatch44.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok39 (by rfl) (by rfl))⟩,
  ⟨21102, .support (SupportBatch44.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok39 (by rfl) (by rfl))⟩,
  ⟨21103, .support (SupportBatch44.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok40 (by rfl) (by rfl))⟩,
  ⟨21104, .support (SupportBatch44.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok40 (by rfl) (by rfl))⟩,
  ⟨21106, .support (SupportBatch44.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok40 (by rfl) (by rfl))⟩,
  ⟨21108, .support (SupportBatch44.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok40 (by rfl) (by rfl))⟩,
  ⟨21110, .support (SupportBatch44.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok41 (by rfl) (by rfl))⟩,
  ⟨21130, .support (SupportBatch44.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok41 (by rfl) (by rfl))⟩,
  ⟨21154, .support (SupportBatch44.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok41 (by rfl) (by rfl))⟩,
  ⟨21182, .support (SupportBatch44.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok42 (by rfl) (by rfl))⟩,
  ⟨21195, .support (SupportBatch44.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok42 (by rfl) (by rfl))⟩,
  ⟨21199, .support (SupportBatch44.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok42 (by rfl) (by rfl))⟩,
  ⟨21200, .support (SupportBatch44.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok42 (by rfl) (by rfl))⟩,
  ⟨21224, .support (SupportBatch44.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok43 (by rfl) (by rfl))⟩,
  ⟨21226, .support (SupportBatch44.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok43 (by rfl) (by rfl))⟩,
  ⟨21231, .support (SupportBatch44.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok43 (by rfl) (by rfl))⟩,
  ⟨21237, .support (SupportBatch44.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok43 (by rfl) (by rfl))⟩,
  ⟨21262, .support (SupportBatch44.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok44 (by rfl) (by rfl))⟩,
  ⟨21267, .support (SupportBatch44.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok44 (by rfl) (by rfl))⟩,
  ⟨21268, .support (SupportBatch44.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok44 (by rfl) (by rfl))⟩,
  ⟨21270, .support (SupportBatch44.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok44 (by rfl) (by rfl))⟩,
  ⟨21272, .support (SupportBatch44.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok45 (by rfl) (by rfl))⟩,
  ⟨21275, .support (SupportBatch44.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok45 (by rfl) (by rfl))⟩,
  ⟨21295, .support (SupportBatch44.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok45 (by rfl) (by rfl))⟩,
  ⟨21300, .support (SupportBatch44.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok45 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block147.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block147.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes147
