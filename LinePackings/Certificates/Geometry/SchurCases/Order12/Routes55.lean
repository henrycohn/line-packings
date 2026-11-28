module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block55
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch13
public import LinePackings.Certificates.Cases.Order12.SupportBatch14

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes55
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3985, .support (SupportBatch13.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok41 (by rfl) (by rfl))⟩,
  ⟨3986, .support (SupportBatch13.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok41 (by rfl) (by rfl))⟩,
  ⟨3987, .support (SupportBatch13.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok41 (by rfl) (by rfl))⟩,
  ⟨3988, .support (SupportBatch13.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok42 (by rfl) (by rfl))⟩,
  ⟨3989, .support (SupportBatch13.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok42 (by rfl) (by rfl))⟩,
  ⟨3990, .support (SupportBatch13.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok42 (by rfl) (by rfl))⟩,
  ⟨3992, .support (SupportBatch13.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok42 (by rfl) (by rfl))⟩,
  ⟨3993, .support (SupportBatch14.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok0 (by rfl) (by rfl))⟩,
  ⟨3997, .support (SupportBatch14.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok0 (by rfl) (by rfl))⟩,
  ⟨4001, .support (SupportBatch14.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok0 (by rfl) (by rfl))⟩,
  ⟨4002, .support (SupportBatch14.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok0 (by rfl) (by rfl))⟩,
  ⟨4003, .support (SupportBatch14.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok1 (by rfl) (by rfl))⟩,
  ⟨4005, .support (SupportBatch14.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok1 (by rfl) (by rfl))⟩,
  ⟨4006, .support (SupportBatch14.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok1 (by rfl) (by rfl))⟩,
  ⟨4007, .support (SupportBatch14.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok1 (by rfl) (by rfl))⟩,
  ⟨4008, .support (SupportBatch14.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok2 (by rfl) (by rfl))⟩,
  ⟨4009, .support (SupportBatch14.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok2 (by rfl) (by rfl))⟩,
  ⟨4010, .support (SupportBatch14.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok2 (by rfl) (by rfl))⟩,
  ⟨4011, .support (SupportBatch14.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok2 (by rfl) (by rfl))⟩,
  ⟨4013, .support (SupportBatch14.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok3 (by rfl) (by rfl))⟩,
  ⟨4014, .support (SupportBatch14.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok3 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block55.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block55.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes55
