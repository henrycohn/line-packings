module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block254
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch53

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes254
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨14815, .support (SupportBatch53.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok37 (by rfl) (by rfl))⟩,
  ⟨14822, .support (SupportBatch53.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok38 (by rfl) (by rfl))⟩,
  ⟨14825, .support (SupportBatch53.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok38 (by rfl) (by rfl))⟩,
  ⟨14829, .support (SupportBatch53.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok38 (by rfl) (by rfl))⟩,
  ⟨14830, .support (SupportBatch53.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok38 (by rfl) (by rfl))⟩,
  ⟨14836, .support (SupportBatch53.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok39 (by rfl) (by rfl))⟩,
  ⟨14837, .support (SupportBatch53.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok39 (by rfl) (by rfl))⟩,
  ⟨14840, .support (SupportBatch53.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok39 (by rfl) (by rfl))⟩,
  ⟨14841, .support (SupportBatch53.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok40 (by rfl) (by rfl))⟩,
  ⟨14842, .support (SupportBatch53.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok40 (by rfl) (by rfl))⟩,
  ⟨14845, .support (SupportBatch53.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok40 (by rfl) (by rfl))⟩,
  ⟨14846, .support (SupportBatch53.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok41 (by rfl) (by rfl))⟩,
  ⟨14847, .support (SupportBatch53.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok41 (by rfl) (by rfl))⟩,
  ⟨14849, .support (SupportBatch53.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok41 (by rfl) (by rfl))⟩,
  ⟨14851, .support (SupportBatch53.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok41 (by rfl) (by rfl))⟩,
  ⟨14852, .support (SupportBatch53.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok42 (by rfl) (by rfl))⟩,
  ⟨14857, .support (SupportBatch53.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok42 (by rfl) (by rfl))⟩,
  ⟨14858, .support (SupportBatch53.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok42 (by rfl) (by rfl))⟩,
  ⟨14860, .support (SupportBatch53.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok42 (by rfl) (by rfl))⟩,
  ⟨14862, .support (SupportBatch53.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok43 (by rfl) (by rfl))⟩,
  ⟨14865, .support (SupportBatch53.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok43 (by rfl) (by rfl))⟩,
  ⟨14866, .support (SupportBatch53.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok43 (by rfl) (by rfl))⟩,
  ⟨14867, .support (SupportBatch53.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok43 (by rfl) (by rfl))⟩,
  ⟨14869, .support (SupportBatch53.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok44 (by rfl) (by rfl))⟩,
  ⟨14870, .support (SupportBatch53.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok44 (by rfl) (by rfl))⟩,
  ⟨14871, .support (SupportBatch53.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok44 (by rfl) (by rfl))⟩,
  ⟨14872, .support (SupportBatch53.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok44 (by rfl) (by rfl))⟩,
  ⟨14873, .support (SupportBatch53.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok45 (by rfl) (by rfl))⟩,
  ⟨14874, .support (SupportBatch53.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok45 (by rfl) (by rfl))⟩,
  ⟨14875, .support (SupportBatch53.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok45 (by rfl) (by rfl))⟩,
  ⟨14877, .support (SupportBatch53.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok45 (by rfl) (by rfl))⟩,
  ⟨14878, .support (SupportBatch53.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok46 (by rfl) (by rfl))⟩,
  ⟨14879, .support (SupportBatch53.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok46 (by rfl) (by rfl))⟩,
  ⟨14885, .support (SupportBatch53.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block254.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block254.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes254
