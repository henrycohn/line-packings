module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block133
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch31

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes133
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8864, .support (SupportBatch31.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok26 (by rfl) (by rfl))⟩,
  ⟨8865, .support (SupportBatch31.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok26 (by rfl) (by rfl))⟩,
  ⟨8866, .support (SupportBatch31.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok26 (by rfl) (by rfl))⟩,
  ⟨8867, .support (SupportBatch31.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok26 (by rfl) (by rfl))⟩,
  ⟨8868, .support (SupportBatch31.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok27 (by rfl) (by rfl))⟩,
  ⟨8869, .positive (stress1Chunk_sound StressBatch2.ok5 8869 (by decide))⟩,
  ⟨8870, .support (SupportBatch31.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok27 (by rfl) (by rfl))⟩,
  ⟨8871, .support (SupportBatch31.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok27 (by rfl) (by rfl))⟩,
  ⟨8872, .support (SupportBatch31.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok27 (by rfl) (by rfl))⟩,
  ⟨8873, .support (SupportBatch31.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok28 (by rfl) (by rfl))⟩,
  ⟨8874, .support (SupportBatch31.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok28 (by rfl) (by rfl))⟩,
  ⟨8875, .support (SupportBatch31.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok28 (by rfl) (by rfl))⟩,
  ⟨8876, .support (SupportBatch31.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok28 (by rfl) (by rfl))⟩,
  ⟨8877, .support (SupportBatch31.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok29 (by rfl) (by rfl))⟩,
  ⟨8878, .support (SupportBatch31.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok29 (by rfl) (by rfl))⟩,
  ⟨8879, .support (SupportBatch31.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok29 (by rfl) (by rfl))⟩,
  ⟨8880, .support (SupportBatch31.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok29 (by rfl) (by rfl))⟩,
  ⟨8881, .support (SupportBatch31.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok30 (by rfl) (by rfl))⟩,
  ⟨8883, .support (SupportBatch31.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok30 (by rfl) (by rfl))⟩,
  ⟨8884, .support (SupportBatch31.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok30 (by rfl) (by rfl))⟩,
  ⟨8885, .support (SupportBatch31.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok30 (by rfl) (by rfl))⟩,
  ⟨8886, .support (SupportBatch31.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok31 (by rfl) (by rfl))⟩,
  ⟨8887, .support (SupportBatch31.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok31 (by rfl) (by rfl))⟩,
  ⟨8888, .support (SupportBatch31.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok31 (by rfl) (by rfl))⟩,
  ⟨8889, .support (SupportBatch31.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok31 (by rfl) (by rfl))⟩,
  ⟨8890, .support (SupportBatch31.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok32 (by rfl) (by rfl))⟩,
  ⟨8891, .support (SupportBatch31.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok32 (by rfl) (by rfl))⟩,
  ⟨8892, .support (SupportBatch31.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok32 (by rfl) (by rfl))⟩,
  ⟨8893, .positive (stress1Chunk_sound StressBatch2.ok5 8893 (by decide))⟩,
  ⟨8894, .support (SupportBatch31.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok32 (by rfl) (by rfl))⟩,
  ⟨8895, .support (SupportBatch31.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok33 (by rfl) (by rfl))⟩,
  ⟨8896, .support (SupportBatch31.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok33 (by rfl) (by rfl))⟩,
  ⟨8897, .support (SupportBatch31.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok33 (by rfl) (by rfl))⟩,
  ⟨8898, .support (SupportBatch31.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok33 (by rfl) (by rfl))⟩,
  ⟨8899, .support (SupportBatch31.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok34 (by rfl) (by rfl))⟩,
  ⟨8900, .support (SupportBatch31.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok34 (by rfl) (by rfl))⟩,
  ⟨8901, .support (SupportBatch31.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok34 (by rfl) (by rfl))⟩,
  ⟨8902, .support (SupportBatch31.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok34 (by rfl) (by rfl))⟩,
  ⟨8903, .support (SupportBatch31.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok35 (by rfl) (by rfl))⟩,
  ⟨8904, .support (SupportBatch31.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok35 (by rfl) (by rfl))⟩,
  ⟨8905, .support (SupportBatch31.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block133.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block133.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes133
