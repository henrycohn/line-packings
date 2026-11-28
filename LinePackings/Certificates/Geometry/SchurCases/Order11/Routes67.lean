module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block67
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch22

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes67
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨11062, .support (SupportBatch22.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok17 (by rfl) (by rfl))⟩,
  ⟨11063, .support (SupportBatch22.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok17 (by rfl) (by rfl))⟩,
  ⟨11064, .support (SupportBatch22.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok17 (by rfl) (by rfl))⟩,
  ⟨11066, .support (SupportBatch22.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok18 (by rfl) (by rfl))⟩,
  ⟨11067, .support (SupportBatch22.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok18 (by rfl) (by rfl))⟩,
  ⟨11069, .support (SupportBatch22.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok18 (by rfl) (by rfl))⟩,
  ⟨11070, .support (SupportBatch22.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok18 (by rfl) (by rfl))⟩,
  ⟨11071, .support (SupportBatch22.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok19 (by rfl) (by rfl))⟩,
  ⟨11072, .support (SupportBatch22.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok19 (by rfl) (by rfl))⟩,
  ⟨11073, .positive (stress1Chunk_sound StressBatch1.ok10 11073 (by decide))⟩,
  ⟨11074, .positive (stress1Chunk_sound StressBatch1.ok10 11074 (by decide))⟩,
  ⟨11075, .support (SupportBatch22.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok19 (by rfl) (by rfl))⟩,
  ⟨11076, .support (SupportBatch22.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok19 (by rfl) (by rfl))⟩,
  ⟨11077, .support (SupportBatch22.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok20 (by rfl) (by rfl))⟩,
  ⟨11078, .support (SupportBatch22.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok20 (by rfl) (by rfl))⟩,
  ⟨11079, .support (SupportBatch22.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok20 (by rfl) (by rfl))⟩,
  ⟨11080, .support (SupportBatch22.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok20 (by rfl) (by rfl))⟩,
  ⟨11082, .support (SupportBatch22.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok21 (by rfl) (by rfl))⟩,
  ⟨11083, .support (SupportBatch22.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok21 (by rfl) (by rfl))⟩,
  ⟨11085, .support (SupportBatch22.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok21 (by rfl) (by rfl))⟩,
  ⟨11086, .support (SupportBatch22.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok21 (by rfl) (by rfl))⟩,
  ⟨11087, .support (SupportBatch22.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok22 (by rfl) (by rfl))⟩,
  ⟨11090, .support (SupportBatch22.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok22 (by rfl) (by rfl))⟩,
  ⟨11091, .support (SupportBatch22.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok22 (by rfl) (by rfl))⟩,
  ⟨11092, .support (SupportBatch22.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok22 (by rfl) (by rfl))⟩,
  ⟨11093, .support (SupportBatch22.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok23 (by rfl) (by rfl))⟩,
  ⟨11094, .support (SupportBatch22.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok23 (by rfl) (by rfl))⟩,
  ⟨11096, .support (SupportBatch22.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok23 (by rfl) (by rfl))⟩,
  ⟨11097, .support (SupportBatch22.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok24 (by rfl) (by rfl))⟩,
  ⟨11098, .support (SupportBatch22.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok24 (by rfl) (by rfl))⟩,
  ⟨11099, .support (SupportBatch22.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok24 (by rfl) (by rfl))⟩,
  ⟨11101, .support (SupportBatch22.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok25 (by rfl) (by rfl))⟩,
  ⟨11102, .support (SupportBatch22.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok25 (by rfl) (by rfl))⟩,
  ⟨11103, .positive (stress1Chunk_sound StressBatch1.ok10 11103 (by decide))⟩,
  ⟨11104, .support (SupportBatch22.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok25 (by rfl) (by rfl))⟩,
  ⟨11105, .support (SupportBatch22.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok25 (by rfl) (by rfl))⟩,
  ⟨11106, .positive (stress1Chunk_sound StressBatch1.ok10 11106 (by decide))⟩,
  ⟨11107, .support (SupportBatch22.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok26 (by rfl) (by rfl))⟩,
  ⟨11109, .support (SupportBatch22.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok26 (by rfl) (by rfl))⟩,
  ⟨11110, .support (SupportBatch22.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok26 (by rfl) (by rfl))⟩,
  ⟨11111, .support (SupportBatch22.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok26 (by rfl) (by rfl))⟩,
  ⟨11112, .support (SupportBatch22.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok27 (by rfl) (by rfl))⟩,
  ⟨11113, .support (SupportBatch22.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok27 (by rfl) (by rfl))⟩,
  ⟨11114, .positive (stress1Chunk_sound StressBatch1.ok10 11114 (by decide))⟩,
  ⟨11115, .support (SupportBatch22.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok27 (by rfl) (by rfl))⟩,
  ⟨11117, .support (SupportBatch22.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok27 (by rfl) (by rfl))⟩,
  ⟨11118, .support (SupportBatch22.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok28 (by rfl) (by rfl))⟩,
  ⟨11119, .support (SupportBatch22.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok28 (by rfl) (by rfl))⟩,
  ⟨11120, .support (SupportBatch22.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok28 (by rfl) (by rfl))⟩,
  ⟨11121, .support (SupportBatch22.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok28 (by rfl) (by rfl))⟩,
  ⟨11122, .support (SupportBatch22.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok29 (by rfl) (by rfl))⟩,
  ⟨11125, .support (SupportBatch22.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok29 (by rfl) (by rfl))⟩,
  ⟨11127, .support (SupportBatch22.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok29 (by rfl) (by rfl))⟩,
  ⟨11129, .support (SupportBatch22.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok30 (by rfl) (by rfl))⟩,
  ⟨11131, .support (SupportBatch22.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok30 (by rfl) (by rfl))⟩,
  ⟨11132, .support (SupportBatch22.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok30 (by rfl) (by rfl))⟩,
  ⟨11134, .support (SupportBatch22.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok31 (by rfl) (by rfl))⟩,
  ⟨11135, .support (SupportBatch22.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok31 (by rfl) (by rfl))⟩,
  ⟨11136, .support (SupportBatch22.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok31 (by rfl) (by rfl))⟩,
  ⟨11137, .positive (stress1Chunk_sound StressBatch1.ok11 11137 (by decide))⟩,
  ⟨11138, .support (SupportBatch22.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok31 (by rfl) (by rfl))⟩,
  ⟨11139, .support (SupportBatch22.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok32 (by rfl) (by rfl))⟩,
  ⟨11140, .positive (stress1Chunk_sound StressBatch1.ok11 11140 (by decide))⟩,
  ⟨11141, .support (SupportBatch22.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok32 (by rfl) (by rfl))⟩,
  ⟨11142, .support (SupportBatch22.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok32 (by rfl) (by rfl))⟩,
  ⟨11143, .support (SupportBatch22.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok32 (by rfl) (by rfl))⟩,
  ⟨11144, .support (SupportBatch22.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok33 (by rfl) (by rfl))⟩,
  ⟨11145, .support (SupportBatch22.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok33 (by rfl) (by rfl))⟩,
  ⟨11147, .support (SupportBatch22.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok33 (by rfl) (by rfl))⟩,
  ⟨11148, .support (SupportBatch22.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok33 (by rfl) (by rfl))⟩,
  ⟨11149, .support (SupportBatch22.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok34 (by rfl) (by rfl))⟩,
  ⟨11150, .support (SupportBatch22.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok34 (by rfl) (by rfl))⟩,
  ⟨11151, .support (SupportBatch22.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok34 (by rfl) (by rfl))⟩,
  ⟨11152, .support (SupportBatch22.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok34 (by rfl) (by rfl))⟩,
  ⟨11154, .support (SupportBatch22.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok35 (by rfl) (by rfl))⟩,
  ⟨11155, .support (SupportBatch22.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block67.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block67.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes67
