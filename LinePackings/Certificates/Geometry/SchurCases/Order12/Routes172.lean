module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block172
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch37
public import LinePackings.Certificates.Cases.Order12.SupportBatch38

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes172
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10421, .support (SupportBatch37.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok41 (by rfl) (by rfl))⟩,
  ⟨10422, .support (SupportBatch37.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok41 (by rfl) (by rfl))⟩,
  ⟨10423, .support (SupportBatch37.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok41 (by rfl) (by rfl))⟩,
  ⟨10424, .support (SupportBatch37.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok41 (by rfl) (by rfl))⟩,
  ⟨10425, .support (SupportBatch37.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok42 (by rfl) (by rfl))⟩,
  ⟨10426, .support (SupportBatch37.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok42 (by rfl) (by rfl))⟩,
  ⟨10427, .support (SupportBatch37.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok42 (by rfl) (by rfl))⟩,
  ⟨10428, .support (SupportBatch37.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok42 (by rfl) (by rfl))⟩,
  ⟨10429, .support (SupportBatch37.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok43 (by rfl) (by rfl))⟩,
  ⟨10430, .support (SupportBatch37.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok43 (by rfl) (by rfl))⟩,
  ⟨10431, .support (SupportBatch37.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok43 (by rfl) (by rfl))⟩,
  ⟨10432, .support (SupportBatch37.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok43 (by rfl) (by rfl))⟩,
  ⟨10433, .support (SupportBatch37.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok44 (by rfl) (by rfl))⟩,
  ⟨10435, .support (SupportBatch37.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok44 (by rfl) (by rfl))⟩,
  ⟨10439, .support (SupportBatch37.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok45 (by rfl) (by rfl))⟩,
  ⟨10441, .support (SupportBatch37.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok45 (by rfl) (by rfl))⟩,
  ⟨10442, .support (SupportBatch37.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok45 (by rfl) (by rfl))⟩,
  ⟨10443, .support (SupportBatch37.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok45 (by rfl) (by rfl))⟩,
  ⟨10448, .support (SupportBatch37.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok46 (by rfl) (by rfl))⟩,
  ⟨10450, .support (SupportBatch37.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok46 (by rfl) (by rfl))⟩,
  ⟨10454, .support (SupportBatch37.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok47 (by rfl) (by rfl))⟩,
  ⟨10456, .support (SupportBatch38.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block172.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block172.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes172
