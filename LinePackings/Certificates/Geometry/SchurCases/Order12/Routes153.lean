module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block153
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch34

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes153
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9633, .support (SupportBatch34.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok29 (by rfl) (by rfl))⟩,
  ⟨9634, .support (SupportBatch34.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok29 (by rfl) (by rfl))⟩,
  ⟨9635, .support (SupportBatch34.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok29 (by rfl) (by rfl))⟩,
  ⟨9636, .support (SupportBatch34.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok29 (by rfl) (by rfl))⟩,
  ⟨9637, .support (SupportBatch34.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok30 (by rfl) (by rfl))⟩,
  ⟨9638, .support (SupportBatch34.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok30 (by rfl) (by rfl))⟩,
  ⟨9639, .support (SupportBatch34.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok30 (by rfl) (by rfl))⟩,
  ⟨9640, .support (SupportBatch34.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok30 (by rfl) (by rfl))⟩,
  ⟨9641, .support (SupportBatch34.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok31 (by rfl) (by rfl))⟩,
  ⟨9642, .support (SupportBatch34.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok31 (by rfl) (by rfl))⟩,
  ⟨9643, .support (SupportBatch34.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok31 (by rfl) (by rfl))⟩,
  ⟨9645, .support (SupportBatch34.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok31 (by rfl) (by rfl))⟩,
  ⟨9646, .support (SupportBatch34.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok32 (by rfl) (by rfl))⟩,
  ⟨9647, .support (SupportBatch34.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok32 (by rfl) (by rfl))⟩,
  ⟨9648, .support (SupportBatch34.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok32 (by rfl) (by rfl))⟩,
  ⟨9649, .support (SupportBatch34.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok32 (by rfl) (by rfl))⟩,
  ⟨9650, .support (SupportBatch34.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok33 (by rfl) (by rfl))⟩,
  ⟨9652, .support (SupportBatch34.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok33 (by rfl) (by rfl))⟩,
  ⟨9653, .support (SupportBatch34.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok33 (by rfl) (by rfl))⟩,
  ⟨9654, .support (SupportBatch34.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok33 (by rfl) (by rfl))⟩,
  ⟨9655, .support (SupportBatch34.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok34 (by rfl) (by rfl))⟩,
  ⟨9656, .support (SupportBatch34.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok34 (by rfl) (by rfl))⟩,
  ⟨9657, .support (SupportBatch34.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok34 (by rfl) (by rfl))⟩,
  ⟨9659, .support (SupportBatch34.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok34 (by rfl) (by rfl))⟩,
  ⟨9660, .support (SupportBatch34.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok35 (by rfl) (by rfl))⟩,
  ⟨9661, .support (SupportBatch34.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok35 (by rfl) (by rfl))⟩,
  ⟨9662, .support (SupportBatch34.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok35 (by rfl) (by rfl))⟩,
  ⟨9663, .support (SupportBatch34.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok35 (by rfl) (by rfl))⟩,
  ⟨9664, .support (SupportBatch34.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok36 (by rfl) (by rfl))⟩,
  ⟨9665, .support (SupportBatch34.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok36 (by rfl) (by rfl))⟩,
  ⟨9666, .support (SupportBatch34.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok36 (by rfl) (by rfl))⟩,
  ⟨9667, .support (SupportBatch34.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok36 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block153.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block153.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes153
