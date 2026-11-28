module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block54
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch13

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes54
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3931, .support (SupportBatch13.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok29 (by rfl) (by rfl))⟩,
  ⟨3933, .support (SupportBatch13.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok29 (by rfl) (by rfl))⟩,
  ⟨3935, .support (SupportBatch13.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok29 (by rfl) (by rfl))⟩,
  ⟨3937, .support (SupportBatch13.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok30 (by rfl) (by rfl))⟩,
  ⟨3939, .support (SupportBatch13.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok30 (by rfl) (by rfl))⟩,
  ⟨3940, .support (SupportBatch13.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok30 (by rfl) (by rfl))⟩,
  ⟨3941, .support (SupportBatch13.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok30 (by rfl) (by rfl))⟩,
  ⟨3942, .support (SupportBatch13.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok31 (by rfl) (by rfl))⟩,
  ⟨3943, .support (SupportBatch13.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok31 (by rfl) (by rfl))⟩,
  ⟨3944, .support (SupportBatch13.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok31 (by rfl) (by rfl))⟩,
  ⟨3945, .support (SupportBatch13.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok31 (by rfl) (by rfl))⟩,
  ⟨3946, .support (SupportBatch13.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok32 (by rfl) (by rfl))⟩,
  ⟨3947, .support (SupportBatch13.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok32 (by rfl) (by rfl))⟩,
  ⟨3948, .support (SupportBatch13.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok32 (by rfl) (by rfl))⟩,
  ⟨3949, .support (SupportBatch13.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok32 (by rfl) (by rfl))⟩,
  ⟨3950, .support (SupportBatch13.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok33 (by rfl) (by rfl))⟩,
  ⟨3951, .support (SupportBatch13.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok33 (by rfl) (by rfl))⟩,
  ⟨3952, .support (SupportBatch13.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok33 (by rfl) (by rfl))⟩,
  ⟨3953, .support (SupportBatch13.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok33 (by rfl) (by rfl))⟩,
  ⟨3954, .support (SupportBatch13.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok34 (by rfl) (by rfl))⟩,
  ⟨3955, .support (SupportBatch13.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok34 (by rfl) (by rfl))⟩,
  ⟨3956, .support (SupportBatch13.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok34 (by rfl) (by rfl))⟩,
  ⟨3957, .support (SupportBatch13.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok34 (by rfl) (by rfl))⟩,
  ⟨3958, .support (SupportBatch13.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok35 (by rfl) (by rfl))⟩,
  ⟨3960, .support (SupportBatch13.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok35 (by rfl) (by rfl))⟩,
  ⟨3961, .support (SupportBatch13.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok35 (by rfl) (by rfl))⟩,
  ⟨3962, .support (SupportBatch13.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok36 (by rfl) (by rfl))⟩,
  ⟨3963, .support (SupportBatch13.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok36 (by rfl) (by rfl))⟩,
  ⟨3964, .support (SupportBatch13.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok36 (by rfl) (by rfl))⟩,
  ⟨3965, .support (SupportBatch13.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok36 (by rfl) (by rfl))⟩,
  ⟨3966, .support (SupportBatch13.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok37 (by rfl) (by rfl))⟩,
  ⟨3967, .support (SupportBatch13.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok37 (by rfl) (by rfl))⟩,
  ⟨3968, .support (SupportBatch13.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok37 (by rfl) (by rfl))⟩,
  ⟨3969, .support (SupportBatch13.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok37 (by rfl) (by rfl))⟩,
  ⟨3970, .support (SupportBatch13.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok38 (by rfl) (by rfl))⟩,
  ⟨3971, .support (SupportBatch13.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok38 (by rfl) (by rfl))⟩,
  ⟨3972, .support (SupportBatch13.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok38 (by rfl) (by rfl))⟩,
  ⟨3973, .support (SupportBatch13.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok38 (by rfl) (by rfl))⟩,
  ⟨3975, .support (SupportBatch13.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok39 (by rfl) (by rfl))⟩,
  ⟨3976, .support (SupportBatch13.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok39 (by rfl) (by rfl))⟩,
  ⟨3977, .support (SupportBatch13.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok39 (by rfl) (by rfl))⟩,
  ⟨3978, .support (SupportBatch13.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok39 (by rfl) (by rfl))⟩,
  ⟨3979, .support (SupportBatch13.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok40 (by rfl) (by rfl))⟩,
  ⟨3980, .support (SupportBatch13.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok40 (by rfl) (by rfl))⟩,
  ⟨3981, .support (SupportBatch13.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok40 (by rfl) (by rfl))⟩,
  ⟨3983, .support (SupportBatch13.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok40 (by rfl) (by rfl))⟩,
  ⟨3984, .support (SupportBatch13.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok41 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block54.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block54.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes54
