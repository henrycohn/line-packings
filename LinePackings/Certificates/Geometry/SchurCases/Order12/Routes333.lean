module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block333
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch67

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes333
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18937, .support (SupportBatch67.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok30 (by rfl) (by rfl))⟩,
  ⟨18938, .support (SupportBatch67.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok30 (by rfl) (by rfl))⟩,
  ⟨18939, .support (SupportBatch67.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok30 (by rfl) (by rfl))⟩,
  ⟨18940, .support (SupportBatch67.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok30 (by rfl) (by rfl))⟩,
  ⟨18941, .support (SupportBatch67.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok31 (by rfl) (by rfl))⟩,
  ⟨18943, .support (SupportBatch67.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok31 (by rfl) (by rfl))⟩,
  ⟨18944, .support (SupportBatch67.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok31 (by rfl) (by rfl))⟩,
  ⟨18945, .support (SupportBatch67.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok31 (by rfl) (by rfl))⟩,
  ⟨18946, .support (SupportBatch67.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok32 (by rfl) (by rfl))⟩,
  ⟨18947, .support (SupportBatch67.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok32 (by rfl) (by rfl))⟩,
  ⟨18948, .support (SupportBatch67.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok32 (by rfl) (by rfl))⟩,
  ⟨18951, .support (SupportBatch67.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok33 (by rfl) (by rfl))⟩,
  ⟨18958, .support (SupportBatch67.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok33 (by rfl) (by rfl))⟩,
  ⟨18960, .support (SupportBatch67.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok33 (by rfl) (by rfl))⟩,
  ⟨18962, .support (SupportBatch67.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok33 (by rfl) (by rfl))⟩,
  ⟨18969, .support (SupportBatch67.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok35 (by rfl) (by rfl))⟩,
  ⟨18970, .support (SupportBatch67.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok35 (by rfl) (by rfl))⟩,
  ⟨18971, .support (SupportBatch67.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block333.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block333.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes333
