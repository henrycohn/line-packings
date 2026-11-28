module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block446
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch87
public import LinePackings.Certificates.Cases.Order12.SupportBatch88

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes446
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨26910, .support (SupportBatch87.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok39 (by rfl) (by rfl))⟩,
  ⟨26911, .support (SupportBatch87.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok39 (by rfl) (by rfl))⟩,
  ⟨26913, .support (SupportBatch88.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok0 (by rfl) (by rfl))⟩,
  ⟨26916, .support (SupportBatch88.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok0 (by rfl) (by rfl))⟩,
  ⟨26917, .support (SupportBatch88.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok0 (by rfl) (by rfl))⟩,
  ⟨26923, .support (SupportBatch88.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok0 (by rfl) (by rfl))⟩,
  ⟨26924, .support (SupportBatch88.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok1 (by rfl) (by rfl))⟩,
  ⟨26928, .support (SupportBatch88.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok1 (by rfl) (by rfl))⟩,
  ⟨26931, .support (SupportBatch88.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok1 (by rfl) (by rfl))⟩,
  ⟨26932, .support (SupportBatch88.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok1 (by rfl) (by rfl))⟩,
  ⟨26936, .support (SupportBatch88.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok2 (by rfl) (by rfl))⟩,
  ⟨26938, .support (SupportBatch88.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok2 (by rfl) (by rfl))⟩,
  ⟨26940, .support (SupportBatch88.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok2 (by rfl) (by rfl))⟩,
  ⟨26943, .support (SupportBatch88.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok2 (by rfl) (by rfl))⟩,
  ⟨26947, .support (SupportBatch88.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok3 (by rfl) (by rfl))⟩,
  ⟨26948, .support (SupportBatch88.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok3 (by rfl) (by rfl))⟩,
  ⟨26960, .support (SupportBatch88.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok3 (by rfl) (by rfl))⟩,
  ⟨26965, .support (SupportBatch88.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok3 (by rfl) (by rfl))⟩,
  ⟨26966, .support (SupportBatch88.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok4 (by rfl) (by rfl))⟩,
  ⟨26969, .support (SupportBatch88.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok4 (by rfl) (by rfl))⟩,
  ⟨26971, .support (SupportBatch88.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok4 (by rfl) (by rfl))⟩,
  ⟨26973, .support (SupportBatch88.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok4 (by rfl) (by rfl))⟩,
  ⟨26974, .support (SupportBatch88.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok5 (by rfl) (by rfl))⟩,
  ⟨26977, .support (SupportBatch88.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok5 (by rfl) (by rfl))⟩,
  ⟨26979, .support (SupportBatch88.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok5 (by rfl) (by rfl))⟩,
  ⟨26980, .support (SupportBatch88.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok5 (by rfl) (by rfl))⟩,
  ⟨26986, .support (SupportBatch88.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block446.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block446.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes446
