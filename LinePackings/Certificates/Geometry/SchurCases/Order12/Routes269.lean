module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block269
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch56

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes269
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15623, .support (SupportBatch56.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok18 (by rfl) (by rfl))⟩,
  ⟨15624, .support (SupportBatch56.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok18 (by rfl) (by rfl))⟩,
  ⟨15629, .support (SupportBatch56.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok19 (by rfl) (by rfl))⟩,
  ⟨15630, .support (SupportBatch56.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok19 (by rfl) (by rfl))⟩,
  ⟨15631, .support (SupportBatch56.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok19 (by rfl) (by rfl))⟩,
  ⟨15632, .support (SupportBatch56.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok19 (by rfl) (by rfl))⟩,
  ⟨15634, .support (SupportBatch56.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok20 (by rfl) (by rfl))⟩,
  ⟨15635, .support (SupportBatch56.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok20 (by rfl) (by rfl))⟩,
  ⟨15636, .support (SupportBatch56.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok20 (by rfl) (by rfl))⟩,
  ⟨15637, .support (SupportBatch56.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok20 (by rfl) (by rfl))⟩,
  ⟨15639, .support (SupportBatch56.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok21 (by rfl) (by rfl))⟩,
  ⟨15640, .support (SupportBatch56.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok21 (by rfl) (by rfl))⟩,
  ⟨15641, .support (SupportBatch56.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok21 (by rfl) (by rfl))⟩,
  ⟨15643, .support (SupportBatch56.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok21 (by rfl) (by rfl))⟩,
  ⟨15644, .support (SupportBatch56.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok22 (by rfl) (by rfl))⟩,
  ⟨15645, .support (SupportBatch56.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok22 (by rfl) (by rfl))⟩,
  ⟨15646, .support (SupportBatch56.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok22 (by rfl) (by rfl))⟩,
  ⟨15647, .support (SupportBatch56.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok22 (by rfl) (by rfl))⟩,
  ⟨15648, .support (SupportBatch56.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block269.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block269.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes269
