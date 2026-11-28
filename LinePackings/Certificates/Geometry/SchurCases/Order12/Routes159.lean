module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block159
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch35

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes159
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9946, .support (SupportBatch35.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok40 (by rfl) (by rfl))⟩,
  ⟨9947, .support (SupportBatch35.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok40 (by rfl) (by rfl))⟩,
  ⟨9948, .support (SupportBatch35.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok40 (by rfl) (by rfl))⟩,
  ⟨9949, .support (SupportBatch35.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok41 (by rfl) (by rfl))⟩,
  ⟨9950, .support (SupportBatch35.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok41 (by rfl) (by rfl))⟩,
  ⟨9951, .support (SupportBatch35.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok41 (by rfl) (by rfl))⟩,
  ⟨9952, .support (SupportBatch35.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok41 (by rfl) (by rfl))⟩,
  ⟨9953, .support (SupportBatch35.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok42 (by rfl) (by rfl))⟩,
  ⟨9954, .support (SupportBatch35.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok42 (by rfl) (by rfl))⟩,
  ⟨9955, .support (SupportBatch35.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok42 (by rfl) (by rfl))⟩,
  ⟨9956, .support (SupportBatch35.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok42 (by rfl) (by rfl))⟩,
  ⟨9957, .support (SupportBatch35.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok43 (by rfl) (by rfl))⟩,
  ⟨9958, .support (SupportBatch35.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok43 (by rfl) (by rfl))⟩,
  ⟨9960, .support (SupportBatch35.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok43 (by rfl) (by rfl))⟩,
  ⟨9961, .support (SupportBatch35.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok44 (by rfl) (by rfl))⟩,
  ⟨9962, .support (SupportBatch35.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok44 (by rfl) (by rfl))⟩,
  ⟨9963, .support (SupportBatch35.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok44 (by rfl) (by rfl))⟩,
  ⟨9964, .support (SupportBatch35.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok44 (by rfl) (by rfl))⟩,
  ⟨9965, .support (SupportBatch35.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok45 (by rfl) (by rfl))⟩,
  ⟨9966, .support (SupportBatch35.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok45 (by rfl) (by rfl))⟩,
  ⟨9968, .support (SupportBatch35.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok45 (by rfl) (by rfl))⟩,
  ⟨9969, .support (SupportBatch35.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok45 (by rfl) (by rfl))⟩,
  ⟨9970, .support (SupportBatch35.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok46 (by rfl) (by rfl))⟩,
  ⟨9971, .support (SupportBatch35.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok46 (by rfl) (by rfl))⟩,
  ⟨9972, .support (SupportBatch35.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok46 (by rfl) (by rfl))⟩,
  ⟨9975, .support (SupportBatch35.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok47 (by rfl) (by rfl))⟩,
  ⟨9976, .support (SupportBatch35.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok47 (by rfl) (by rfl))⟩,
  ⟨9977, .support (SupportBatch35.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok47 (by rfl) (by rfl))⟩,
  ⟨9981, .support (SupportBatch35.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok48 (by rfl) (by rfl))⟩,
  ⟨9982, .support (SupportBatch35.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok48 (by rfl) (by rfl))⟩,
  ⟨9983, .support (SupportBatch35.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok49 (by rfl) (by rfl))⟩,
  ⟨9985, .support (SupportBatch35.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok49 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block159.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block159.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes159
