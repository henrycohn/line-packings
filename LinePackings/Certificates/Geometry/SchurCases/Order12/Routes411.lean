module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block411
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch80
public import LinePackings.Certificates.Cases.Order12.SupportBatch81

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes411
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23035, .support (SupportBatch80.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok23 (by rfl) (by rfl))⟩,
  ⟨23036, .support (SupportBatch80.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok23 (by rfl) (by rfl))⟩,
  ⟨23037, .support (SupportBatch80.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok23 (by rfl) (by rfl))⟩,
  ⟨23039, .support (SupportBatch80.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok24 (by rfl) (by rfl))⟩,
  ⟨23040, .support (SupportBatch80.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok24 (by rfl) (by rfl))⟩,
  ⟨23043, .support (SupportBatch80.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok25 (by rfl) (by rfl))⟩,
  ⟨23047, .support (SupportBatch80.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok25 (by rfl) (by rfl))⟩,
  ⟨23050, .support (SupportBatch80.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok26 (by rfl) (by rfl))⟩,
  ⟨23051, .support (SupportBatch80.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok26 (by rfl) (by rfl))⟩,
  ⟨23053, .support (SupportBatch80.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok26 (by rfl) (by rfl))⟩,
  ⟨23054, .support (SupportBatch80.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok27 (by rfl) (by rfl))⟩,
  ⟨23055, .support (SupportBatch80.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok27 (by rfl) (by rfl))⟩,
  ⟨23056, .support (SupportBatch80.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok27 (by rfl) (by rfl))⟩,
  ⟨23058, .support (SupportBatch80.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch80.ok27 (by rfl) (by rfl))⟩,
  ⟨23059, .support (SupportBatch80.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok28 (by rfl) (by rfl))⟩,
  ⟨23060, .support (SupportBatch80.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok28 (by rfl) (by rfl))⟩,
  ⟨23061, .support (SupportBatch80.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok28 (by rfl) (by rfl))⟩,
  ⟨23065, .support (SupportBatch80.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch80.ok29 (by rfl) (by rfl))⟩,
  ⟨23066, .support (SupportBatch80.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok29 (by rfl) (by rfl))⟩,
  ⟨23067, .support (SupportBatch80.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch80.ok29 (by rfl) (by rfl))⟩,
  ⟨23070, .support (SupportBatch80.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok30 (by rfl) (by rfl))⟩,
  ⟨23074, .support (SupportBatch80.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok31 (by rfl) (by rfl))⟩,
  ⟨23081, .support (SupportBatch80.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok32 (by rfl) (by rfl))⟩,
  ⟨23085, .support (SupportBatch80.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch80.ok33 (by rfl) (by rfl))⟩,
  ⟨23086, .support (SupportBatch81.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok0 (by rfl) (by rfl))⟩,
  ⟨23087, .support (SupportBatch81.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok0 (by rfl) (by rfl))⟩,
  ⟨23088, .support (SupportBatch81.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok0 (by rfl) (by rfl))⟩,
  ⟨23089, .support (SupportBatch81.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block411.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block411.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes411
