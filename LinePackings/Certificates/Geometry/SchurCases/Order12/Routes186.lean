module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block186
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch40

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes186
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11088, .support (SupportBatch40.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok21 (by rfl) (by rfl))⟩,
  ⟨11090, .support (SupportBatch40.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok21 (by rfl) (by rfl))⟩,
  ⟨11091, .support (SupportBatch40.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok22 (by rfl) (by rfl))⟩,
  ⟨11092, .support (SupportBatch40.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok22 (by rfl) (by rfl))⟩,
  ⟨11093, .support (SupportBatch40.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok22 (by rfl) (by rfl))⟩,
  ⟨11094, .support (SupportBatch40.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok22 (by rfl) (by rfl))⟩,
  ⟨11095, .support (SupportBatch40.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok23 (by rfl) (by rfl))⟩,
  ⟨11099, .support (SupportBatch40.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok23 (by rfl) (by rfl))⟩,
  ⟨11101, .support (SupportBatch40.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok23 (by rfl) (by rfl))⟩,
  ⟨11103, .support (SupportBatch40.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok23 (by rfl) (by rfl))⟩,
  ⟨11108, .support (SupportBatch40.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok25 (by rfl) (by rfl))⟩,
  ⟨11113, .support (SupportBatch40.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok26 (by rfl) (by rfl))⟩,
  ⟨11114, .support (SupportBatch40.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok26 (by rfl) (by rfl))⟩,
  ⟨11115, .support (SupportBatch40.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok26 (by rfl) (by rfl))⟩,
  ⟨11119, .support (SupportBatch40.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok27 (by rfl) (by rfl))⟩,
  ⟨11120, .support (SupportBatch40.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok27 (by rfl) (by rfl))⟩,
  ⟨11121, .support (SupportBatch40.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok28 (by rfl) (by rfl))⟩,
  ⟨11122, .support (SupportBatch40.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok28 (by rfl) (by rfl))⟩,
  ⟨11123, .positive (stress1Chunk_sound StressBatch2.ok7 11123 (by decide))⟩,
  ⟨11124, .support (SupportBatch40.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok28 (by rfl) (by rfl))⟩,
  ⟨11125, .support (SupportBatch40.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok28 (by rfl) (by rfl))⟩,
  ⟨11126, .support (SupportBatch40.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok29 (by rfl) (by rfl))⟩,
  ⟨11127, .support (SupportBatch40.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok29 (by rfl) (by rfl))⟩,
  ⟨11128, .support (SupportBatch40.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok29 (by rfl) (by rfl))⟩,
  ⟨11129, .support (SupportBatch40.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok29 (by rfl) (by rfl))⟩,
  ⟨11130, .positive (stress1Chunk_sound StressBatch2.ok7 11130 (by decide))⟩,
  ⟨11131, .support (SupportBatch40.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok30 (by rfl) (by rfl))⟩,
  ⟨11139, .support (SupportBatch40.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok32 (by rfl) (by rfl))⟩,
  ⟨11140, .support (SupportBatch40.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok32 (by rfl) (by rfl))⟩,
  ⟨11141, .support (SupportBatch40.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok32 (by rfl) (by rfl))⟩,
  ⟨11142, .support (SupportBatch40.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok32 (by rfl) (by rfl))⟩,
  ⟨11143, .support (SupportBatch40.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok33 (by rfl) (by rfl))⟩,
  ⟨11146, .support (SupportBatch40.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok33 (by rfl) (by rfl))⟩,
  ⟨11147, .support (SupportBatch40.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok34 (by rfl) (by rfl))⟩,
  ⟨11148, .support (SupportBatch40.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok34 (by rfl) (by rfl))⟩,
  ⟨11150, .support (SupportBatch40.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block186.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block186.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes186
