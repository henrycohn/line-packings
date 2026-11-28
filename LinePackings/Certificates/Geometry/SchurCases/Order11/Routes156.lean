module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block156
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch46

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes156
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨22980, .support (SupportBatch46.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok28 (by rfl) (by rfl))⟩,
  ⟨22981, .support (SupportBatch46.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok28 (by rfl) (by rfl))⟩,
  ⟨22982, .support (SupportBatch46.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok28 (by rfl) (by rfl))⟩,
  ⟨22983, .support (SupportBatch46.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok28 (by rfl) (by rfl))⟩,
  ⟨22984, .support (SupportBatch46.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok29 (by rfl) (by rfl))⟩,
  ⟨22985, .support (SupportBatch46.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok29 (by rfl) (by rfl))⟩,
  ⟨22986, .support (SupportBatch46.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok29 (by rfl) (by rfl))⟩,
  ⟨22987, .support (SupportBatch46.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok29 (by rfl) (by rfl))⟩,
  ⟨22988, .support (SupportBatch46.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok30 (by rfl) (by rfl))⟩,
  ⟨22989, .support (SupportBatch46.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok30 (by rfl) (by rfl))⟩,
  ⟨22990, .support (SupportBatch46.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok30 (by rfl) (by rfl))⟩,
  ⟨22992, .support (SupportBatch46.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok30 (by rfl) (by rfl))⟩,
  ⟨22993, .support (SupportBatch46.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok31 (by rfl) (by rfl))⟩,
  ⟨22994, .support (SupportBatch46.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok31 (by rfl) (by rfl))⟩,
  ⟨22995, .support (SupportBatch46.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok31 (by rfl) (by rfl))⟩,
  ⟨22996, .support (SupportBatch46.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok31 (by rfl) (by rfl))⟩,
  ⟨22997, .support (SupportBatch46.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok32 (by rfl) (by rfl))⟩,
  ⟨23000, .support (SupportBatch46.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok32 (by rfl) (by rfl))⟩,
  ⟨23006, .support (SupportBatch46.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok32 (by rfl) (by rfl))⟩,
  ⟨23007, .support (SupportBatch46.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok32 (by rfl) (by rfl))⟩,
  ⟨23013, .support (SupportBatch46.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok33 (by rfl) (by rfl))⟩,
  ⟨23019, .support (SupportBatch46.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok33 (by rfl) (by rfl))⟩,
  ⟨23021, .support (SupportBatch46.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok33 (by rfl) (by rfl))⟩,
  ⟨23022, .support (SupportBatch46.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok34 (by rfl) (by rfl))⟩,
  ⟨23023, .support (SupportBatch46.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok34 (by rfl) (by rfl))⟩,
  ⟨23032, .support (SupportBatch46.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok34 (by rfl) (by rfl))⟩,
  ⟨23033, .support (SupportBatch46.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok34 (by rfl) (by rfl))⟩,
  ⟨23039, .support (SupportBatch46.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok35 (by rfl) (by rfl))⟩,
  ⟨23043, .support (SupportBatch46.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok35 (by rfl) (by rfl))⟩,
  ⟨23048, .support (SupportBatch46.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok35 (by rfl) (by rfl))⟩,
  ⟨23061, .support (SupportBatch46.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok35 (by rfl) (by rfl))⟩,
  ⟨23062, .support (SupportBatch46.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok36 (by rfl) (by rfl))⟩,
  ⟨23080, .support (SupportBatch46.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok36 (by rfl) (by rfl))⟩,
  ⟨23087, .support (SupportBatch46.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok37 (by rfl) (by rfl))⟩,
  ⟨23096, .support (SupportBatch46.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok37 (by rfl) (by rfl))⟩,
  ⟨23101, .support (SupportBatch46.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok37 (by rfl) (by rfl))⟩,
  ⟨23102, .support (SupportBatch46.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok38 (by rfl) (by rfl))⟩,
  ⟨23103, .support (SupportBatch46.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok38 (by rfl) (by rfl))⟩,
  ⟨23106, .support (SupportBatch46.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok38 (by rfl) (by rfl))⟩,
  ⟨23110, .support (SupportBatch46.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block156.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block156.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes156
