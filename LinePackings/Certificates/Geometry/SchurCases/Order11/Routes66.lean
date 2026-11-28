module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block66
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch22

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes66
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨10996, .support (SupportBatch22.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok2 (by rfl) (by rfl))⟩,
  ⟨10997, .support (SupportBatch22.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok3 (by rfl) (by rfl))⟩,
  ⟨10998, .support (SupportBatch22.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok3 (by rfl) (by rfl))⟩,
  ⟨10999, .positive (stress1Chunk_sound StressBatch1.ok10 10999 (by decide))⟩,
  ⟨11000, .support (SupportBatch22.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok3 (by rfl) (by rfl))⟩,
  ⟨11001, .support (SupportBatch22.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok3 (by rfl) (by rfl))⟩,
  ⟨11003, .support (SupportBatch22.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok4 (by rfl) (by rfl))⟩,
  ⟨11004, .support (SupportBatch22.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok4 (by rfl) (by rfl))⟩,
  ⟨11005, .support (SupportBatch22.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok4 (by rfl) (by rfl))⟩,
  ⟨11006, .positive (stress1Chunk_sound StressBatch1.ok10 11006 (by decide))⟩,
  ⟨11007, .support (SupportBatch22.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok4 (by rfl) (by rfl))⟩,
  ⟨11008, .support (SupportBatch22.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok5 (by rfl) (by rfl))⟩,
  ⟨11009, .support (SupportBatch22.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok5 (by rfl) (by rfl))⟩,
  ⟨11010, .support (SupportBatch22.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok5 (by rfl) (by rfl))⟩,
  ⟨11011, .support (SupportBatch22.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok5 (by rfl) (by rfl))⟩,
  ⟨11012, .support (SupportBatch22.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok6 (by rfl) (by rfl))⟩,
  ⟨11013, .support (SupportBatch22.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok6 (by rfl) (by rfl))⟩,
  ⟨11014, .support (SupportBatch22.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok6 (by rfl) (by rfl))⟩,
  ⟨11015, .support (SupportBatch22.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok6 (by rfl) (by rfl))⟩,
  ⟨11016, .support (SupportBatch22.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok7 (by rfl) (by rfl))⟩,
  ⟨11018, .support (SupportBatch22.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok7 (by rfl) (by rfl))⟩,
  ⟨11019, .support (SupportBatch22.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok7 (by rfl) (by rfl))⟩,
  ⟨11020, .support (SupportBatch22.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok7 (by rfl) (by rfl))⟩,
  ⟨11021, .support (SupportBatch22.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok8 (by rfl) (by rfl))⟩,
  ⟨11022, .support (SupportBatch22.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok8 (by rfl) (by rfl))⟩,
  ⟨11023, .support (SupportBatch22.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok8 (by rfl) (by rfl))⟩,
  ⟨11024, .support (SupportBatch22.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok8 (by rfl) (by rfl))⟩,
  ⟨11025, .support (SupportBatch22.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok9 (by rfl) (by rfl))⟩,
  ⟨11026, .support (SupportBatch22.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok9 (by rfl) (by rfl))⟩,
  ⟨11027, .support (SupportBatch22.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok9 (by rfl) (by rfl))⟩,
  ⟨11028, .positive (stress1Chunk_sound StressBatch1.ok10 11028 (by decide))⟩,
  ⟨11029, .support (SupportBatch22.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok9 (by rfl) (by rfl))⟩,
  ⟨11030, .support (SupportBatch22.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok10 (by rfl) (by rfl))⟩,
  ⟨11031, .positive (stress1Chunk_sound StressBatch1.ok10 11031 (by decide))⟩,
  ⟨11032, .support (SupportBatch22.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok10 (by rfl) (by rfl))⟩,
  ⟨11034, .support (SupportBatch22.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok10 (by rfl) (by rfl))⟩,
  ⟨11035, .support (SupportBatch22.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok10 (by rfl) (by rfl))⟩,
  ⟨11036, .support (SupportBatch22.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok11 (by rfl) (by rfl))⟩,
  ⟨11037, .support (SupportBatch22.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok11 (by rfl) (by rfl))⟩,
  ⟨11038, .support (SupportBatch22.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok11 (by rfl) (by rfl))⟩,
  ⟨11039, .support (SupportBatch22.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok11 (by rfl) (by rfl))⟩,
  ⟨11040, .support (SupportBatch22.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok12 (by rfl) (by rfl))⟩,
  ⟨11041, .support (SupportBatch22.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok12 (by rfl) (by rfl))⟩,
  ⟨11042, .support (SupportBatch22.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok12 (by rfl) (by rfl))⟩,
  ⟨11043, .positive (stress1Chunk_sound StressBatch1.ok10 11043 (by decide))⟩,
  ⟨11044, .support (SupportBatch22.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok12 (by rfl) (by rfl))⟩,
  ⟨11045, .support (SupportBatch22.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok13 (by rfl) (by rfl))⟩,
  ⟨11046, .support (SupportBatch22.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok13 (by rfl) (by rfl))⟩,
  ⟨11047, .support (SupportBatch22.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok13 (by rfl) (by rfl))⟩,
  ⟨11048, .support (SupportBatch22.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok13 (by rfl) (by rfl))⟩,
  ⟨11049, .support (SupportBatch22.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok14 (by rfl) (by rfl))⟩,
  ⟨11050, .support (SupportBatch22.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok14 (by rfl) (by rfl))⟩,
  ⟨11052, .support (SupportBatch22.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok14 (by rfl) (by rfl))⟩,
  ⟨11053, .support (SupportBatch22.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok15 (by rfl) (by rfl))⟩,
  ⟨11054, .support (SupportBatch22.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok15 (by rfl) (by rfl))⟩,
  ⟨11055, .support (SupportBatch22.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok15 (by rfl) (by rfl))⟩,
  ⟨11056, .support (SupportBatch22.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok15 (by rfl) (by rfl))⟩,
  ⟨11057, .support (SupportBatch22.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok16 (by rfl) (by rfl))⟩,
  ⟨11058, .support (SupportBatch22.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok16 (by rfl) (by rfl))⟩,
  ⟨11059, .support (SupportBatch22.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok16 (by rfl) (by rfl))⟩,
  ⟨11060, .support (SupportBatch22.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok16 (by rfl) (by rfl))⟩,
  ⟨11061, .support (SupportBatch22.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok17 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block66.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block66.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes66
