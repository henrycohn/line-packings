module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block373
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch73
public import LinePackings.Certificates.Cases.Order12.SupportBatch74

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes373
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20634, .support (SupportBatch73.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok40 (by rfl) (by rfl))⟩,
  ⟨20636, .support (SupportBatch73.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok40 (by rfl) (by rfl))⟩,
  ⟨20637, .support (SupportBatch73.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok40 (by rfl) (by rfl))⟩,
  ⟨20638, .support (SupportBatch73.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok41 (by rfl) (by rfl))⟩,
  ⟨20639, .support (SupportBatch73.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok41 (by rfl) (by rfl))⟩,
  ⟨20640, .support (SupportBatch73.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok41 (by rfl) (by rfl))⟩,
  ⟨20642, .support (SupportBatch73.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok41 (by rfl) (by rfl))⟩,
  ⟨20644, .support (SupportBatch73.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok42 (by rfl) (by rfl))⟩,
  ⟨20645, .support (SupportBatch73.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok42 (by rfl) (by rfl))⟩,
  ⟨20646, .support (SupportBatch73.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok42 (by rfl) (by rfl))⟩,
  ⟨20651, .support (SupportBatch73.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok43 (by rfl) (by rfl))⟩,
  ⟨20653, .support (SupportBatch73.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok43 (by rfl) (by rfl))⟩,
  ⟨20656, .support (SupportBatch73.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok43 (by rfl) (by rfl))⟩,
  ⟨20660, .support (SupportBatch73.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok43 (by rfl) (by rfl))⟩,
  ⟨20661, .support (SupportBatch73.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok44 (by rfl) (by rfl))⟩,
  ⟨20662, .support (SupportBatch73.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok44 (by rfl) (by rfl))⟩,
  ⟨20663, .support (SupportBatch73.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok44 (by rfl) (by rfl))⟩,
  ⟨20664, .support (SupportBatch74.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok0 (by rfl) (by rfl))⟩,
  ⟨20667, .support (SupportBatch74.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok0 (by rfl) (by rfl))⟩,
  ⟨20669, .support (SupportBatch74.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok0 (by rfl) (by rfl))⟩,
  ⟨20670, .support (SupportBatch74.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok0 (by rfl) (by rfl))⟩,
  ⟨20673, .support (SupportBatch74.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok1 (by rfl) (by rfl))⟩,
  ⟨20674, .support (SupportBatch74.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok1 (by rfl) (by rfl))⟩,
  ⟨20677, .support (SupportBatch74.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok1 (by rfl) (by rfl))⟩,
  ⟨20679, .support (SupportBatch74.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok1 (by rfl) (by rfl))⟩,
  ⟨20681, .support (SupportBatch74.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok2 (by rfl) (by rfl))⟩,
  ⟨20691, .support (SupportBatch74.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block373.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block373.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes373
