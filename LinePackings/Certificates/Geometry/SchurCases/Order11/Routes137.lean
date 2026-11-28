module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block137
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch42

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes137
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨18868, .support (SupportBatch42.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok6 (by rfl) (by rfl))⟩,
  ⟨18872, .support (SupportBatch42.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok6 (by rfl) (by rfl))⟩,
  ⟨18894, .support (SupportBatch42.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok7 (by rfl) (by rfl))⟩,
  ⟨18895, .support (SupportBatch42.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok7 (by rfl) (by rfl))⟩,
  ⟨18897, .support (SupportBatch42.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok7 (by rfl) (by rfl))⟩,
  ⟨18898, .support (SupportBatch42.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok7 (by rfl) (by rfl))⟩,
  ⟨18900, .support (SupportBatch42.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok8 (by rfl) (by rfl))⟩,
  ⟨18901, .support (SupportBatch42.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok8 (by rfl) (by rfl))⟩,
  ⟨18904, .support (SupportBatch42.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok8 (by rfl) (by rfl))⟩,
  ⟨18906, .support (SupportBatch42.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok9 (by rfl) (by rfl))⟩,
  ⟨18909, .support (SupportBatch42.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok9 (by rfl) (by rfl))⟩,
  ⟨18915, .support (SupportBatch42.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok9 (by rfl) (by rfl))⟩,
  ⟨18917, .support (SupportBatch42.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok9 (by rfl) (by rfl))⟩,
  ⟨18918, .support (SupportBatch42.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok10 (by rfl) (by rfl))⟩,
  ⟨18921, .support (SupportBatch42.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok10 (by rfl) (by rfl))⟩,
  ⟨18923, .support (SupportBatch42.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok10 (by rfl) (by rfl))⟩,
  ⟨18925, .support (SupportBatch42.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok10 (by rfl) (by rfl))⟩,
  ⟨18927, .support (SupportBatch42.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok11 (by rfl) (by rfl))⟩,
  ⟨18928, .support (SupportBatch42.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok11 (by rfl) (by rfl))⟩,
  ⟨18932, .support (SupportBatch42.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok11 (by rfl) (by rfl))⟩,
  ⟨18939, .support (SupportBatch42.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok11 (by rfl) (by rfl))⟩,
  ⟨18940, .support (SupportBatch42.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok12 (by rfl) (by rfl))⟩,
  ⟨18941, .support (SupportBatch42.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok12 (by rfl) (by rfl))⟩,
  ⟨18945, .support (SupportBatch42.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok12 (by rfl) (by rfl))⟩,
  ⟨18947, .support (SupportBatch42.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok12 (by rfl) (by rfl))⟩,
  ⟨18948, .support (SupportBatch42.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok13 (by rfl) (by rfl))⟩,
  ⟨18949, .support (SupportBatch42.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok13 (by rfl) (by rfl))⟩,
  ⟨18951, .support (SupportBatch42.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok13 (by rfl) (by rfl))⟩,
  ⟨18968, .support (SupportBatch42.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok13 (by rfl) (by rfl))⟩,
  ⟨18976, .support (SupportBatch42.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok14 (by rfl) (by rfl))⟩,
  ⟨18988, .support (SupportBatch42.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok14 (by rfl) (by rfl))⟩,
  ⟨18989, .support (SupportBatch42.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok14 (by rfl) (by rfl))⟩,
  ⟨18991, .support (SupportBatch42.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok14 (by rfl) (by rfl))⟩,
  ⟨18993, .support (SupportBatch42.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok15 (by rfl) (by rfl))⟩,
  ⟨18994, .support (SupportBatch42.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok15 (by rfl) (by rfl))⟩,
  ⟨18995, .support (SupportBatch42.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok15 (by rfl) (by rfl))⟩,
  ⟨18998, .support (SupportBatch42.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok16 (by rfl) (by rfl))⟩,
  ⟨18999, .support (SupportBatch42.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok16 (by rfl) (by rfl))⟩,
  ⟨19000, .support (SupportBatch42.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok16 (by rfl) (by rfl))⟩,
  ⟨19001, .support (SupportBatch42.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok17 (by rfl) (by rfl))⟩,
  ⟨19003, .support (SupportBatch42.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok17 (by rfl) (by rfl))⟩,
  ⟨19005, .support (SupportBatch42.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok17 (by rfl) (by rfl))⟩,
  ⟨19006, .support (SupportBatch42.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok17 (by rfl) (by rfl))⟩,
  ⟨19008, .support (SupportBatch42.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block137.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block137.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes137
