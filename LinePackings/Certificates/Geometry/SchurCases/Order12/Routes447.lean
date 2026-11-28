module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block447
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch88

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes447
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨26990, .support (SupportBatch88.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok6 (by rfl) (by rfl))⟩,
  ⟨26992, .support (SupportBatch88.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok7 (by rfl) (by rfl))⟩,
  ⟨26999, .support (SupportBatch88.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok7 (by rfl) (by rfl))⟩,
  ⟨27000, .support (SupportBatch88.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok7 (by rfl) (by rfl))⟩,
  ⟨27005, .support (SupportBatch88.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok8 (by rfl) (by rfl))⟩,
  ⟨27006, .support (SupportBatch88.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok8 (by rfl) (by rfl))⟩,
  ⟨27010, .support (SupportBatch88.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok8 (by rfl) (by rfl))⟩,
  ⟨27011, .support (SupportBatch88.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok9 (by rfl) (by rfl))⟩,
  ⟨27012, .support (SupportBatch88.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok9 (by rfl) (by rfl))⟩,
  ⟨27013, .support (SupportBatch88.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok9 (by rfl) (by rfl))⟩,
  ⟨27015, .support (SupportBatch88.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok10 (by rfl) (by rfl))⟩,
  ⟨27016, .support (SupportBatch88.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok10 (by rfl) (by rfl))⟩,
  ⟨27017, .support (SupportBatch88.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok10 (by rfl) (by rfl))⟩,
  ⟨27018, .support (SupportBatch88.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok10 (by rfl) (by rfl))⟩,
  ⟨27019, .support (SupportBatch88.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok11 (by rfl) (by rfl))⟩,
  ⟨27021, .support (SupportBatch88.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok11 (by rfl) (by rfl))⟩,
  ⟨27022, .support (SupportBatch88.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok11 (by rfl) (by rfl))⟩,
  ⟨27023, .support (SupportBatch88.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok12 (by rfl) (by rfl))⟩,
  ⟨27026, .support (SupportBatch88.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok12 (by rfl) (by rfl))⟩,
  ⟨27027, .support (SupportBatch88.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok12 (by rfl) (by rfl))⟩,
  ⟨27028, .support (SupportBatch88.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok13 (by rfl) (by rfl))⟩,
  ⟨27030, .support (SupportBatch88.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok13 (by rfl) (by rfl))⟩,
  ⟨27032, .support (SupportBatch88.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok14 (by rfl) (by rfl))⟩,
  ⟨27037, .support (SupportBatch88.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok15 (by rfl) (by rfl))⟩,
  ⟨27042, .support (SupportBatch88.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok15 (by rfl) (by rfl))⟩,
  ⟨27063, .support (SupportBatch88.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok17 (by rfl) (by rfl))⟩,
  ⟨27067, .support (SupportBatch88.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok17 (by rfl) (by rfl))⟩,
  ⟨27068, .support (SupportBatch88.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok18 (by rfl) (by rfl))⟩,
  ⟨27069, .support (SupportBatch88.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok18 (by rfl) (by rfl))⟩,
  ⟨27071, .support (SupportBatch88.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok18 (by rfl) (by rfl))⟩,
  ⟨27076, .support (SupportBatch88.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok19 (by rfl) (by rfl))⟩,
  ⟨27077, .support (SupportBatch88.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok19 (by rfl) (by rfl))⟩,
  ⟨27078, .support (SupportBatch88.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok19 (by rfl) (by rfl))⟩,
  ⟨27080, .support (SupportBatch88.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok20 (by rfl) (by rfl))⟩,
  ⟨27081, .support (SupportBatch88.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok20 (by rfl) (by rfl))⟩,
  ⟨27088, .support (SupportBatch88.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok21 (by rfl) (by rfl))⟩,
  ⟨27089, .support (SupportBatch88.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok21 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block447.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block447.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes447
