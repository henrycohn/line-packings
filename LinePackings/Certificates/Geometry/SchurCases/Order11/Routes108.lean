module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block108
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch34

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes108
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨16020, .support (SupportBatch34.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok22 (by rfl) (by rfl))⟩,
  ⟨16021, .support (SupportBatch34.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok23 (by rfl) (by rfl))⟩,
  ⟨16022, .support (SupportBatch34.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok23 (by rfl) (by rfl))⟩,
  ⟨16024, .support (SupportBatch34.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok23 (by rfl) (by rfl))⟩,
  ⟨16025, .support (SupportBatch34.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok23 (by rfl) (by rfl))⟩,
  ⟨16026, .support (SupportBatch34.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok24 (by rfl) (by rfl))⟩,
  ⟨16028, .support (SupportBatch34.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok24 (by rfl) (by rfl))⟩,
  ⟨16029, .support (SupportBatch34.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok24 (by rfl) (by rfl))⟩,
  ⟨16030, .support (SupportBatch34.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok24 (by rfl) (by rfl))⟩,
  ⟨16031, .support (SupportBatch34.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok25 (by rfl) (by rfl))⟩,
  ⟨16032, .support (SupportBatch34.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok25 (by rfl) (by rfl))⟩,
  ⟨16036, .support (SupportBatch34.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok26 (by rfl) (by rfl))⟩,
  ⟨16037, .support (SupportBatch34.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok26 (by rfl) (by rfl))⟩,
  ⟨16038, .support (SupportBatch34.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok26 (by rfl) (by rfl))⟩,
  ⟨16039, .support (SupportBatch34.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok26 (by rfl) (by rfl))⟩,
  ⟨16042, .support (SupportBatch34.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok27 (by rfl) (by rfl))⟩,
  ⟨16044, .support (SupportBatch34.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok27 (by rfl) (by rfl))⟩,
  ⟨16045, .support (SupportBatch34.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok27 (by rfl) (by rfl))⟩,
  ⟨16055, .support (SupportBatch34.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok27 (by rfl) (by rfl))⟩,
  ⟨16056, .support (SupportBatch34.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok28 (by rfl) (by rfl))⟩,
  ⟨16057, .support (SupportBatch34.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok28 (by rfl) (by rfl))⟩,
  ⟨16058, .support (SupportBatch34.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok28 (by rfl) (by rfl))⟩,
  ⟨16059, .support (SupportBatch34.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok28 (by rfl) (by rfl))⟩,
  ⟨16060, .support (SupportBatch34.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok29 (by rfl) (by rfl))⟩,
  ⟨16061, .support (SupportBatch34.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok29 (by rfl) (by rfl))⟩,
  ⟨16066, .support (SupportBatch34.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok29 (by rfl) (by rfl))⟩,
  ⟨16069, .support (SupportBatch34.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok29 (by rfl) (by rfl))⟩,
  ⟨16071, .support (SupportBatch34.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok30 (by rfl) (by rfl))⟩,
  ⟨16073, .support (SupportBatch34.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok30 (by rfl) (by rfl))⟩,
  ⟨16075, .support (SupportBatch34.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok30 (by rfl) (by rfl))⟩,
  ⟨16077, .support (SupportBatch34.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok31 (by rfl) (by rfl))⟩,
  ⟨16078, .support (SupportBatch34.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok31 (by rfl) (by rfl))⟩,
  ⟨16079, .support (SupportBatch34.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok31 (by rfl) (by rfl))⟩,
  ⟨16081, .support (SupportBatch34.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok31 (by rfl) (by rfl))⟩,
  ⟨16083, .support (SupportBatch34.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok32 (by rfl) (by rfl))⟩,
  ⟨16089, .support (SupportBatch34.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok32 (by rfl) (by rfl))⟩,
  ⟨16090, .support (SupportBatch34.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok32 (by rfl) (by rfl))⟩,
  ⟨16091, .support (SupportBatch34.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok32 (by rfl) (by rfl))⟩,
  ⟨16100, .support (SupportBatch34.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok33 (by rfl) (by rfl))⟩,
  ⟨16102, .support (SupportBatch34.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok33 (by rfl) (by rfl))⟩,
  ⟨16103, .support (SupportBatch34.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok33 (by rfl) (by rfl))⟩,
  ⟨16104, .support (SupportBatch34.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok34 (by rfl) (by rfl))⟩,
  ⟨16105, .support (SupportBatch34.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok34 (by rfl) (by rfl))⟩,
  ⟨16109, .support (SupportBatch34.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok34 (by rfl) (by rfl))⟩,
  ⟨16110, .support (SupportBatch34.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok35 (by rfl) (by rfl))⟩,
  ⟨16111, .support (SupportBatch34.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block108.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block108.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes108
