module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block448
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch88

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes448
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨27091, .support (SupportBatch88.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok22 (by rfl) (by rfl))⟩,
  ⟨27093, .support (SupportBatch88.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok22 (by rfl) (by rfl))⟩,
  ⟨27094, .support (SupportBatch88.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok22 (by rfl) (by rfl))⟩,
  ⟨27099, .support (SupportBatch88.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok23 (by rfl) (by rfl))⟩,
  ⟨27101, .support (SupportBatch88.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok23 (by rfl) (by rfl))⟩,
  ⟨27105, .support (SupportBatch88.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok23 (by rfl) (by rfl))⟩,
  ⟨27109, .support (SupportBatch88.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok24 (by rfl) (by rfl))⟩,
  ⟨27110, .support (SupportBatch88.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok24 (by rfl) (by rfl))⟩,
  ⟨27111, .support (SupportBatch88.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok24 (by rfl) (by rfl))⟩,
  ⟨27113, .support (SupportBatch88.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok24 (by rfl) (by rfl))⟩,
  ⟨27114, .support (SupportBatch88.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok25 (by rfl) (by rfl))⟩,
  ⟨27116, .support (SupportBatch88.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok25 (by rfl) (by rfl))⟩,
  ⟨27117, .support (SupportBatch88.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok25 (by rfl) (by rfl))⟩,
  ⟨27118, .support (SupportBatch88.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok25 (by rfl) (by rfl))⟩,
  ⟨27119, .support (SupportBatch88.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok26 (by rfl) (by rfl))⟩,
  ⟨27120, .support (SupportBatch88.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok26 (by rfl) (by rfl))⟩,
  ⟨27123, .support (SupportBatch88.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok27 (by rfl) (by rfl))⟩,
  ⟨27124, .support (SupportBatch88.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok27 (by rfl) (by rfl))⟩,
  ⟨27125, .support (SupportBatch88.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok27 (by rfl) (by rfl))⟩,
  ⟨27131, .support (SupportBatch88.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok28 (by rfl) (by rfl))⟩,
  ⟨27145, .support (SupportBatch88.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok31 (by rfl) (by rfl))⟩,
  ⟨27147, .support (SupportBatch88.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok31 (by rfl) (by rfl))⟩,
  ⟨27148, .support (SupportBatch88.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok31 (by rfl) (by rfl))⟩,
  ⟨27149, .support (SupportBatch88.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok31 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block448.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block448.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes448
