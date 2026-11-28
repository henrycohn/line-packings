module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block453
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch89

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes453
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨27368, .support (SupportBatch89.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok6 (by rfl) (by rfl))⟩,
  ⟨27369, .support (SupportBatch89.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok6 (by rfl) (by rfl))⟩,
  ⟨27371, .support (SupportBatch89.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok6 (by rfl) (by rfl))⟩,
  ⟨27372, .support (SupportBatch89.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok6 (by rfl) (by rfl))⟩,
  ⟨27382, .support (SupportBatch89.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok7 (by rfl) (by rfl))⟩,
  ⟨27395, .support (SupportBatch89.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok7 (by rfl) (by rfl))⟩,
  ⟨27396, .support (SupportBatch89.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok7 (by rfl) (by rfl))⟩,
  ⟨27398, .support (SupportBatch89.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok7 (by rfl) (by rfl))⟩,
  ⟨27404, .support (SupportBatch89.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok8 (by rfl) (by rfl))⟩,
  ⟨27405, .support (SupportBatch89.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok8 (by rfl) (by rfl))⟩,
  ⟨27406, .support (SupportBatch89.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok8 (by rfl) (by rfl))⟩,
  ⟨27414, .support (SupportBatch89.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok8 (by rfl) (by rfl))⟩,
  ⟨27415, .support (SupportBatch89.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok9 (by rfl) (by rfl))⟩,
  ⟨27416, .support (SupportBatch89.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok9 (by rfl) (by rfl))⟩,
  ⟨27421, .support (SupportBatch89.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok9 (by rfl) (by rfl))⟩,
  ⟨27423, .support (SupportBatch89.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block453.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block453.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes453
