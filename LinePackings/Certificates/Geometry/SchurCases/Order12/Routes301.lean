module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block301
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch62

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes301
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17881, .support (SupportBatch62.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok18 (by rfl) (by rfl))⟩,
  ⟨17882, .support (SupportBatch62.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok19 (by rfl) (by rfl))⟩,
  ⟨17883, .support (SupportBatch62.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok19 (by rfl) (by rfl))⟩,
  ⟨17884, .support (SupportBatch62.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok19 (by rfl) (by rfl))⟩,
  ⟨17885, .support (SupportBatch62.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok19 (by rfl) (by rfl))⟩,
  ⟨17887, .support (SupportBatch62.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok20 (by rfl) (by rfl))⟩,
  ⟨17889, .support (SupportBatch62.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok20 (by rfl) (by rfl))⟩,
  ⟨17893, .support (SupportBatch62.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok20 (by rfl) (by rfl))⟩,
  ⟨17900, .support (SupportBatch62.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok20 (by rfl) (by rfl))⟩,
  ⟨17902, .support (SupportBatch62.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok21 (by rfl) (by rfl))⟩,
  ⟨17903, .support (SupportBatch62.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok21 (by rfl) (by rfl))⟩,
  ⟨17905, .support (SupportBatch62.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok21 (by rfl) (by rfl))⟩,
  ⟨17907, .support (SupportBatch62.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok21 (by rfl) (by rfl))⟩,
  ⟨17912, .support (SupportBatch62.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok22 (by rfl) (by rfl))⟩,
  ⟨17913, .support (SupportBatch62.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok22 (by rfl) (by rfl))⟩,
  ⟨17915, .support (SupportBatch62.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok22 (by rfl) (by rfl))⟩,
  ⟨17918, .support (SupportBatch62.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok22 (by rfl) (by rfl))⟩,
  ⟨17922, .support (SupportBatch62.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok23 (by rfl) (by rfl))⟩,
  ⟨17927, .support (SupportBatch62.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok23 (by rfl) (by rfl))⟩,
  ⟨17928, .support (SupportBatch62.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok23 (by rfl) (by rfl))⟩,
  ⟨17929, .support (SupportBatch62.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok23 (by rfl) (by rfl))⟩,
  ⟨17930, .support (SupportBatch62.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok24 (by rfl) (by rfl))⟩,
  ⟨17931, .support (SupportBatch62.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok24 (by rfl) (by rfl))⟩,
  ⟨17932, .support (SupportBatch62.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok24 (by rfl) (by rfl))⟩,
  ⟨17933, .support (SupportBatch62.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok24 (by rfl) (by rfl))⟩,
  ⟨17934, .support (SupportBatch62.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok25 (by rfl) (by rfl))⟩,
  ⟨17935, .support (SupportBatch62.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok25 (by rfl) (by rfl))⟩,
  ⟨17936, .support (SupportBatch62.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block301.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block301.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes301
