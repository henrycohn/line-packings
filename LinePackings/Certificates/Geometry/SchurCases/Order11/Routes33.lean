module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block33
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch12

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes33
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨5904, .support (SupportBatch12.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok5 (by rfl) (by rfl))⟩,
  ⟨5906, .support (SupportBatch12.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok6 (by rfl) (by rfl))⟩,
  ⟨5908, .support (SupportBatch12.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok6 (by rfl) (by rfl))⟩,
  ⟨5909, .support (SupportBatch12.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok6 (by rfl) (by rfl))⟩,
  ⟨5921, .support (SupportBatch12.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok6 (by rfl) (by rfl))⟩,
  ⟨5925, .support (SupportBatch12.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok7 (by rfl) (by rfl))⟩,
  ⟨5927, .support (SupportBatch12.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok7 (by rfl) (by rfl))⟩,
  ⟨5929, .support (SupportBatch12.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok7 (by rfl) (by rfl))⟩,
  ⟨5930, .support (SupportBatch12.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok7 (by rfl) (by rfl))⟩,
  ⟨5931, .support (SupportBatch12.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok8 (by rfl) (by rfl))⟩,
  ⟨5933, .support (SupportBatch12.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok8 (by rfl) (by rfl))⟩,
  ⟨5935, .support (SupportBatch12.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok8 (by rfl) (by rfl))⟩,
  ⟨5936, .support (SupportBatch12.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok8 (by rfl) (by rfl))⟩,
  ⟨5938, .support (SupportBatch12.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok9 (by rfl) (by rfl))⟩,
  ⟨5940, .support (SupportBatch12.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok9 (by rfl) (by rfl))⟩,
  ⟨5941, .support (SupportBatch12.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok9 (by rfl) (by rfl))⟩,
  ⟨5942, .support (SupportBatch12.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok9 (by rfl) (by rfl))⟩,
  ⟨5943, .support (SupportBatch12.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok10 (by rfl) (by rfl))⟩,
  ⟨5944, .support (SupportBatch12.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok10 (by rfl) (by rfl))⟩,
  ⟨5945, .support (SupportBatch12.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok10 (by rfl) (by rfl))⟩,
  ⟨5982, .support (SupportBatch12.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok10 (by rfl) (by rfl))⟩,
  ⟨6032, .support (SupportBatch12.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok11 (by rfl) (by rfl))⟩,
  ⟨6034, .support (SupportBatch12.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok11 (by rfl) (by rfl))⟩,
  ⟨6035, .support (SupportBatch12.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok11 (by rfl) (by rfl))⟩,
  ⟨6036, .support (SupportBatch12.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok11 (by rfl) (by rfl))⟩,
  ⟨6038, .support (SupportBatch12.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok12 (by rfl) (by rfl))⟩,
  ⟨6041, .support (SupportBatch12.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok12 (by rfl) (by rfl))⟩,
  ⟨6046, .support (SupportBatch12.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok12 (by rfl) (by rfl))⟩,
  ⟨6047, .support (SupportBatch12.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok13 (by rfl) (by rfl))⟩,
  ⟨6048, .support (SupportBatch12.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok13 (by rfl) (by rfl))⟩,
  ⟨6049, .support (SupportBatch12.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok13 (by rfl) (by rfl))⟩,
  ⟨6050, .support (SupportBatch12.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok13 (by rfl) (by rfl))⟩,
  ⟨6055, .support (SupportBatch12.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok14 (by rfl) (by rfl))⟩,
  ⟨6062, .support (SupportBatch12.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok14 (by rfl) (by rfl))⟩,
  ⟨6063, .support (SupportBatch12.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok14 (by rfl) (by rfl))⟩,
  ⟨6064, .support (SupportBatch12.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok14 (by rfl) (by rfl))⟩,
  ⟨6066, .support (SupportBatch12.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok15 (by rfl) (by rfl))⟩,
  ⟨6068, .support (SupportBatch12.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok15 (by rfl) (by rfl))⟩,
  ⟨6071, .support (SupportBatch12.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok15 (by rfl) (by rfl))⟩,
  ⟨6074, .support (SupportBatch12.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok15 (by rfl) (by rfl))⟩,
  ⟨6078, .support (SupportBatch12.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok16 (by rfl) (by rfl))⟩,
  ⟨6079, .support (SupportBatch12.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok16 (by rfl) (by rfl))⟩,
  ⟨6080, .support (SupportBatch12.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok16 (by rfl) (by rfl))⟩,
  ⟨6081, .support (SupportBatch12.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok16 (by rfl) (by rfl))⟩,
  ⟨6082, .support (SupportBatch12.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok17 (by rfl) (by rfl))⟩,
  ⟨6083, .support (SupportBatch12.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok17 (by rfl) (by rfl))⟩,
  ⟨6085, .support (SupportBatch12.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok17 (by rfl) (by rfl))⟩,
  ⟨6086, .support (SupportBatch12.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok17 (by rfl) (by rfl))⟩,
  ⟨6088, .support (SupportBatch12.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok18 (by rfl) (by rfl))⟩,
  ⟨6089, .support (SupportBatch12.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block33.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block33.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes33
