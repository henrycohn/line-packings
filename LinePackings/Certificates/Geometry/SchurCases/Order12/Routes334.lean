module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block334
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch67

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes334
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18982, .support (SupportBatch67.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok37 (by rfl) (by rfl))⟩,
  ⟨18983, .support (SupportBatch67.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok38 (by rfl) (by rfl))⟩,
  ⟨18984, .support (SupportBatch67.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok38 (by rfl) (by rfl))⟩,
  ⟨18986, .support (SupportBatch67.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok38 (by rfl) (by rfl))⟩,
  ⟨18987, .support (SupportBatch67.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok38 (by rfl) (by rfl))⟩,
  ⟨18988, .support (SupportBatch67.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok39 (by rfl) (by rfl))⟩,
  ⟨18989, .support (SupportBatch67.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok39 (by rfl) (by rfl))⟩,
  ⟨18991, .support (SupportBatch67.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok39 (by rfl) (by rfl))⟩,
  ⟨18992, .support (SupportBatch67.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok39 (by rfl) (by rfl))⟩,
  ⟨18993, .support (SupportBatch67.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok40 (by rfl) (by rfl))⟩,
  ⟨18994, .support (SupportBatch67.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok40 (by rfl) (by rfl))⟩,
  ⟨18995, .support (SupportBatch67.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok40 (by rfl) (by rfl))⟩,
  ⟨18996, .support (SupportBatch67.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok40 (by rfl) (by rfl))⟩,
  ⟨18997, .support (SupportBatch67.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok41 (by rfl) (by rfl))⟩,
  ⟨18998, .support (SupportBatch67.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok41 (by rfl) (by rfl))⟩,
  ⟨18999, .support (SupportBatch67.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok41 (by rfl) (by rfl))⟩,
  ⟨19001, .support (SupportBatch67.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok41 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block334.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block334.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes334
