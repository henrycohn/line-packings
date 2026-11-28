module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block462
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch91

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes462
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨28848, .support (SupportBatch91.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok39 (by rfl) (by rfl))⟩,
  ⟨28867, .support (SupportBatch91.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok39 (by rfl) (by rfl))⟩,
  ⟨28870, .support (SupportBatch91.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok40 (by rfl) (by rfl))⟩,
  ⟨28875, .support (SupportBatch91.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok40 (by rfl) (by rfl))⟩,
  ⟨28876, .support (SupportBatch91.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok40 (by rfl) (by rfl))⟩,
  ⟨28895, .support (SupportBatch91.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok40 (by rfl) (by rfl))⟩,
  ⟨28897, .support (SupportBatch91.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok41 (by rfl) (by rfl))⟩,
  ⟨28923, .support (SupportBatch91.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok42 (by rfl) (by rfl))⟩,
  ⟨28931, .support (SupportBatch91.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok42 (by rfl) (by rfl))⟩,
  ⟨28934, .support (SupportBatch91.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok42 (by rfl) (by rfl))⟩,
  ⟨28935, .support (SupportBatch91.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok42 (by rfl) (by rfl))⟩,
  ⟨28937, .support (SupportBatch91.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok43 (by rfl) (by rfl))⟩,
  ⟨28969, .support (SupportBatch91.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok43 (by rfl) (by rfl))⟩,
  ⟨28971, .support (SupportBatch91.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok43 (by rfl) (by rfl))⟩,
  ⟨28987, .support (SupportBatch91.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok43 (by rfl) (by rfl))⟩,
  ⟨28992, .support (SupportBatch91.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok44 (by rfl) (by rfl))⟩,
  ⟨29049, .support (SupportBatch91.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok44 (by rfl) (by rfl))⟩,
  ⟨29065, .support (SupportBatch91.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok45 (by rfl) (by rfl))⟩,
  ⟨29067, .support (SupportBatch91.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok45 (by rfl) (by rfl))⟩,
  ⟨29122, .support (SupportBatch91.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok46 (by rfl) (by rfl))⟩,
  ⟨29128, .support (SupportBatch91.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok46 (by rfl) (by rfl))⟩,
  ⟨29135, .support (SupportBatch91.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok46 (by rfl) (by rfl))⟩,
  ⟨29138, .support (SupportBatch91.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok46 (by rfl) (by rfl))⟩,
  ⟨29146, .support (SupportBatch91.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok47 (by rfl) (by rfl))⟩,
  ⟨29147, .support (SupportBatch91.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok47 (by rfl) (by rfl))⟩,
  ⟨29173, .support (SupportBatch91.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block462.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block462.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes462
