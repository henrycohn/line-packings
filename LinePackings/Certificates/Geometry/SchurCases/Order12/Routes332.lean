module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block332
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch67

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes332
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18894, .support (SupportBatch67.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok20 (by rfl) (by rfl))⟩,
  ⟨18895, .support (SupportBatch67.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok20 (by rfl) (by rfl))⟩,
  ⟨18896, .support (SupportBatch67.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok20 (by rfl) (by rfl))⟩,
  ⟨18897, .support (SupportBatch67.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok20 (by rfl) (by rfl))⟩,
  ⟨18898, .support (SupportBatch67.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok21 (by rfl) (by rfl))⟩,
  ⟨18899, .support (SupportBatch67.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok21 (by rfl) (by rfl))⟩,
  ⟨18900, .support (SupportBatch67.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok21 (by rfl) (by rfl))⟩,
  ⟨18901, .support (SupportBatch67.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok21 (by rfl) (by rfl))⟩,
  ⟨18902, .support (SupportBatch67.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok22 (by rfl) (by rfl))⟩,
  ⟨18903, .support (SupportBatch67.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok22 (by rfl) (by rfl))⟩,
  ⟨18904, .support (SupportBatch67.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok22 (by rfl) (by rfl))⟩,
  ⟨18905, .support (SupportBatch67.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok22 (by rfl) (by rfl))⟩,
  ⟨18907, .support (SupportBatch67.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok23 (by rfl) (by rfl))⟩,
  ⟨18910, .support (SupportBatch67.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok24 (by rfl) (by rfl))⟩,
  ⟨18911, .support (SupportBatch67.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok24 (by rfl) (by rfl))⟩,
  ⟨18912, .support (SupportBatch67.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok24 (by rfl) (by rfl))⟩,
  ⟨18913, .support (SupportBatch67.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok24 (by rfl) (by rfl))⟩,
  ⟨18914, .support (SupportBatch67.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok25 (by rfl) (by rfl))⟩,
  ⟨18916, .support (SupportBatch67.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok25 (by rfl) (by rfl))⟩,
  ⟨18917, .support (SupportBatch67.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok25 (by rfl) (by rfl))⟩,
  ⟨18918, .support (SupportBatch67.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok26 (by rfl) (by rfl))⟩,
  ⟨18919, .support (SupportBatch67.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok26 (by rfl) (by rfl))⟩,
  ⟨18920, .support (SupportBatch67.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok26 (by rfl) (by rfl))⟩,
  ⟨18922, .support (SupportBatch67.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok27 (by rfl) (by rfl))⟩,
  ⟨18923, .support (SupportBatch67.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok27 (by rfl) (by rfl))⟩,
  ⟨18924, .support (SupportBatch67.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok27 (by rfl) (by rfl))⟩,
  ⟨18925, .support (SupportBatch67.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok27 (by rfl) (by rfl))⟩,
  ⟨18926, .support (SupportBatch67.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok28 (by rfl) (by rfl))⟩,
  ⟨18927, .support (SupportBatch67.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok28 (by rfl) (by rfl))⟩,
  ⟨18928, .support (SupportBatch67.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok28 (by rfl) (by rfl))⟩,
  ⟨18930, .support (SupportBatch67.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok28 (by rfl) (by rfl))⟩,
  ⟨18931, .support (SupportBatch67.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok29 (by rfl) (by rfl))⟩,
  ⟨18932, .support (SupportBatch67.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok29 (by rfl) (by rfl))⟩,
  ⟨18936, .support (SupportBatch67.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block332.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block332.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes332
