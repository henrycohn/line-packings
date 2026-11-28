module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block456
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch89
public import LinePackings.Certificates.Cases.Order12.SupportBatch90

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes456
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨27609, .support (SupportBatch89.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok27 (by rfl) (by rfl))⟩,
  ⟨27611, .support (SupportBatch89.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok27 (by rfl) (by rfl))⟩,
  ⟨27612, .support (SupportBatch89.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok28 (by rfl) (by rfl))⟩,
  ⟨27618, .support (SupportBatch89.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok28 (by rfl) (by rfl))⟩,
  ⟨27624, .support (SupportBatch89.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok28 (by rfl) (by rfl))⟩,
  ⟨27625, .support (SupportBatch89.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok28 (by rfl) (by rfl))⟩,
  ⟨27626, .support (SupportBatch89.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok29 (by rfl) (by rfl))⟩,
  ⟨27627, .support (SupportBatch89.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok29 (by rfl) (by rfl))⟩,
  ⟨27628, .support (SupportBatch89.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok29 (by rfl) (by rfl))⟩,
  ⟨27632, .support (SupportBatch89.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok29 (by rfl) (by rfl))⟩,
  ⟨27657, .support (SupportBatch89.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok32 (by rfl) (by rfl))⟩,
  ⟨27661, .support (SupportBatch89.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok33 (by rfl) (by rfl))⟩,
  ⟨27663, .support (SupportBatch89.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok33 (by rfl) (by rfl))⟩,
  ⟨27664, .support (SupportBatch89.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok34 (by rfl) (by rfl))⟩,
  ⟨27691, .support (SupportBatch90.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch90.ok1 (by rfl) (by rfl))⟩,
  ⟨27724, .support (SupportBatch90.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok8 (by rfl) (by rfl))⟩,
  ⟨27733, .support (SupportBatch90.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok8 (by rfl) (by rfl))⟩,
  ⟨27742, .support (SupportBatch90.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch90.ok9 (by rfl) (by rfl))⟩,
  ⟨27754, .support (SupportBatch90.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch90.ok10 (by rfl) (by rfl))⟩,
  ⟨27755, .support (SupportBatch90.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch90.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block456.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block456.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes456
