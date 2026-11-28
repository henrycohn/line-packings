module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block201
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch43

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes201
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11865, .support (SupportBatch43.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok28 (by rfl) (by rfl))⟩,
  ⟨11866, .support (SupportBatch43.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok28 (by rfl) (by rfl))⟩,
  ⟨11867, .support (SupportBatch43.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok29 (by rfl) (by rfl))⟩,
  ⟨11868, .support (SupportBatch43.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok29 (by rfl) (by rfl))⟩,
  ⟨11869, .support (SupportBatch43.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok29 (by rfl) (by rfl))⟩,
  ⟨11870, .support (SupportBatch43.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok29 (by rfl) (by rfl))⟩,
  ⟨11871, .support (SupportBatch43.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok30 (by rfl) (by rfl))⟩,
  ⟨11872, .support (SupportBatch43.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok30 (by rfl) (by rfl))⟩,
  ⟨11873, .support (SupportBatch43.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok30 (by rfl) (by rfl))⟩,
  ⟨11874, .support (SupportBatch43.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok30 (by rfl) (by rfl))⟩,
  ⟨11875, .support (SupportBatch43.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok31 (by rfl) (by rfl))⟩,
  ⟨11877, .support (SupportBatch43.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok31 (by rfl) (by rfl))⟩,
  ⟨11878, .support (SupportBatch43.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok31 (by rfl) (by rfl))⟩,
  ⟨11879, .support (SupportBatch43.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok31 (by rfl) (by rfl))⟩,
  ⟨11880, .support (SupportBatch43.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok32 (by rfl) (by rfl))⟩,
  ⟨11881, .support (SupportBatch43.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok32 (by rfl) (by rfl))⟩,
  ⟨11882, .support (SupportBatch43.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok32 (by rfl) (by rfl))⟩,
  ⟨11883, .support (SupportBatch43.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok32 (by rfl) (by rfl))⟩,
  ⟨11884, .support (SupportBatch43.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok33 (by rfl) (by rfl))⟩,
  ⟨11885, .support (SupportBatch43.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok33 (by rfl) (by rfl))⟩,
  ⟨11889, .support (SupportBatch43.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok33 (by rfl) (by rfl))⟩,
  ⟨11890, .support (SupportBatch43.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok33 (by rfl) (by rfl))⟩,
  ⟨11891, .positive (stress1Chunk_sound StressBatch2.ok10 11891 (by decide))⟩,
  ⟨11892, .support (SupportBatch43.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok34 (by rfl) (by rfl))⟩,
  ⟨11893, .support (SupportBatch43.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok34 (by rfl) (by rfl))⟩,
  ⟨11895, .support (SupportBatch43.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok34 (by rfl) (by rfl))⟩,
  ⟨11896, .support (SupportBatch43.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok34 (by rfl) (by rfl))⟩,
  ⟨11897, .support (SupportBatch43.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok35 (by rfl) (by rfl))⟩,
  ⟨11898, .support (SupportBatch43.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok35 (by rfl) (by rfl))⟩,
  ⟨11899, .support (SupportBatch43.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block201.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block201.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes201
