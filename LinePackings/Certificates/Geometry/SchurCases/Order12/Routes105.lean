module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block105
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch25

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes105
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7043, .support (SupportBatch25.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok5 (by rfl) (by rfl))⟩,
  ⟨7044, .support (SupportBatch25.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok6 (by rfl) (by rfl))⟩,
  ⟨7045, .support (SupportBatch25.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok6 (by rfl) (by rfl))⟩,
  ⟨7046, .support (SupportBatch25.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok6 (by rfl) (by rfl))⟩,
  ⟨7047, .support (SupportBatch25.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok6 (by rfl) (by rfl))⟩,
  ⟨7048, .support (SupportBatch25.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok7 (by rfl) (by rfl))⟩,
  ⟨7049, .support (SupportBatch25.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok7 (by rfl) (by rfl))⟩,
  ⟨7050, .support (SupportBatch25.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok7 (by rfl) (by rfl))⟩,
  ⟨7051, .support (SupportBatch25.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok7 (by rfl) (by rfl))⟩,
  ⟨7052, .support (SupportBatch25.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok8 (by rfl) (by rfl))⟩,
  ⟨7053, .support (SupportBatch25.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok8 (by rfl) (by rfl))⟩,
  ⟨7054, .support (SupportBatch25.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok8 (by rfl) (by rfl))⟩,
  ⟨7055, .positive (stress1Chunk_sound StressBatch1.ok12 7055 (by decide))⟩,
  ⟨7056, .support (SupportBatch25.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok8 (by rfl) (by rfl))⟩,
  ⟨7057, .support (SupportBatch25.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok9 (by rfl) (by rfl))⟩,
  ⟨7058, .support (SupportBatch25.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok9 (by rfl) (by rfl))⟩,
  ⟨7059, .support (SupportBatch25.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok9 (by rfl) (by rfl))⟩,
  ⟨7060, .support (SupportBatch25.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok9 (by rfl) (by rfl))⟩,
  ⟨7061, .support (SupportBatch25.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok10 (by rfl) (by rfl))⟩,
  ⟨7062, .support (SupportBatch25.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok10 (by rfl) (by rfl))⟩,
  ⟨7064, .positive (stress1Chunk_sound StressBatch1.ok12 7064 (by decide))⟩,
  ⟨7065, .support (SupportBatch25.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok10 (by rfl) (by rfl))⟩,
  ⟨7066, .support (SupportBatch25.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok10 (by rfl) (by rfl))⟩,
  ⟨7067, .support (SupportBatch25.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok11 (by rfl) (by rfl))⟩,
  ⟨7068, .positive (stress1Chunk_sound StressBatch1.ok12 7068 (by decide))⟩,
  ⟨7069, .support (SupportBatch25.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok11 (by rfl) (by rfl))⟩,
  ⟨7070, .support (SupportBatch25.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok11 (by rfl) (by rfl))⟩,
  ⟨7071, .support (SupportBatch25.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok11 (by rfl) (by rfl))⟩,
  ⟨7072, .support (SupportBatch25.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok12 (by rfl) (by rfl))⟩,
  ⟨7073, .support (SupportBatch25.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok12 (by rfl) (by rfl))⟩,
  ⟨7074, .support (SupportBatch25.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok12 (by rfl) (by rfl))⟩,
  ⟨7075, .support (SupportBatch25.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok12 (by rfl) (by rfl))⟩,
  ⟨7076, .support (SupportBatch25.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok13 (by rfl) (by rfl))⟩,
  ⟨7077, .support (SupportBatch25.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok13 (by rfl) (by rfl))⟩,
  ⟨7081, .support (SupportBatch25.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok13 (by rfl) (by rfl))⟩,
  ⟨7082, .support (SupportBatch25.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok13 (by rfl) (by rfl))⟩,
  ⟨7084, .support (SupportBatch25.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok14 (by rfl) (by rfl))⟩,
  ⟨7085, .support (SupportBatch25.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok14 (by rfl) (by rfl))⟩,
  ⟨7086, .support (SupportBatch25.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok14 (by rfl) (by rfl))⟩,
  ⟨7087, .support (SupportBatch25.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok14 (by rfl) (by rfl))⟩,
  ⟨7088, .support (SupportBatch25.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok15 (by rfl) (by rfl))⟩,
  ⟨7089, .support (SupportBatch25.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok15 (by rfl) (by rfl))⟩,
  ⟨7091, .support (SupportBatch25.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok15 (by rfl) (by rfl))⟩,
  ⟨7096, .support (SupportBatch25.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok15 (by rfl) (by rfl))⟩,
  ⟨7097, .support (SupportBatch25.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok16 (by rfl) (by rfl))⟩,
  ⟨7098, .support (SupportBatch25.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok16 (by rfl) (by rfl))⟩,
  ⟨7099, .support (SupportBatch25.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok16 (by rfl) (by rfl))⟩,
  ⟨7100, .support (SupportBatch25.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok16 (by rfl) (by rfl))⟩,
  ⟨7101, .support (SupportBatch25.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok17 (by rfl) (by rfl))⟩,
  ⟨7102, .support (SupportBatch25.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok17 (by rfl) (by rfl))⟩,
  ⟨7103, .support (SupportBatch25.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok17 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block105.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block105.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes105
