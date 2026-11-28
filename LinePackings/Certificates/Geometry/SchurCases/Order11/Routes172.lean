module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block172
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch49

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes172
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨24787, .support (SupportBatch49.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok36 (by rfl) (by rfl))⟩,
  ⟨24788, .support (SupportBatch49.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok36 (by rfl) (by rfl))⟩,
  ⟨24789, .support (SupportBatch49.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok36 (by rfl) (by rfl))⟩,
  ⟨24790, .support (SupportBatch49.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok36 (by rfl) (by rfl))⟩,
  ⟨24792, .support (SupportBatch49.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok37 (by rfl) (by rfl))⟩,
  ⟨24796, .support (SupportBatch49.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok37 (by rfl) (by rfl))⟩,
  ⟨24798, .support (SupportBatch49.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok37 (by rfl) (by rfl))⟩,
  ⟨24809, .support (SupportBatch49.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok37 (by rfl) (by rfl))⟩,
  ⟨24812, .support (SupportBatch49.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok38 (by rfl) (by rfl))⟩,
  ⟨24817, .support (SupportBatch49.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok38 (by rfl) (by rfl))⟩,
  ⟨24818, .support (SupportBatch49.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok38 (by rfl) (by rfl))⟩,
  ⟨24820, .support (SupportBatch49.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok39 (by rfl) (by rfl))⟩,
  ⟨24821, .support (SupportBatch49.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok39 (by rfl) (by rfl))⟩,
  ⟨24823, .support (SupportBatch49.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok39 (by rfl) (by rfl))⟩,
  ⟨24826, .support (SupportBatch49.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok40 (by rfl) (by rfl))⟩,
  ⟨24827, .support (SupportBatch49.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok40 (by rfl) (by rfl))⟩,
  ⟨24829, .support (SupportBatch49.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok40 (by rfl) (by rfl))⟩,
  ⟨24831, .support (SupportBatch49.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok40 (by rfl) (by rfl))⟩,
  ⟨24854, .support (SupportBatch49.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok41 (by rfl) (by rfl))⟩,
  ⟨24858, .support (SupportBatch49.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok41 (by rfl) (by rfl))⟩,
  ⟨24870, .support (SupportBatch49.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok41 (by rfl) (by rfl))⟩,
  ⟨24875, .support (SupportBatch49.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok41 (by rfl) (by rfl))⟩,
  ⟨24880, .support (SupportBatch49.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok42 (by rfl) (by rfl))⟩,
  ⟨24886, .support (SupportBatch49.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok42 (by rfl) (by rfl))⟩,
  ⟨24890, .support (SupportBatch49.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok42 (by rfl) (by rfl))⟩,
  ⟨24891, .support (SupportBatch49.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok42 (by rfl) (by rfl))⟩,
  ⟨24895, .support (SupportBatch49.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok43 (by rfl) (by rfl))⟩,
  ⟨24897, .support (SupportBatch49.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok43 (by rfl) (by rfl))⟩,
  ⟨24898, .support (SupportBatch49.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok43 (by rfl) (by rfl))⟩,
  ⟨24899, .support (SupportBatch49.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok43 (by rfl) (by rfl))⟩,
  ⟨24912, .support (SupportBatch49.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok44 (by rfl) (by rfl))⟩,
  ⟨24914, .support (SupportBatch49.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok44 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block172.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block172.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes172
