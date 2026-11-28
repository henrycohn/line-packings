module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block455
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch89

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes455
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨27466, .support (SupportBatch89.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok16 (by rfl) (by rfl))⟩,
  ⟨27470, .support (SupportBatch89.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok16 (by rfl) (by rfl))⟩,
  ⟨27471, .support (SupportBatch89.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok16 (by rfl) (by rfl))⟩,
  ⟨27474, .support (SupportBatch89.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok16 (by rfl) (by rfl))⟩,
  ⟨27482, .support (SupportBatch89.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok17 (by rfl) (by rfl))⟩,
  ⟨27582, .support (SupportBatch89.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok24 (by rfl) (by rfl))⟩,
  ⟨27586, .support (SupportBatch89.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok24 (by rfl) (by rfl))⟩,
  ⟨27588, .support (SupportBatch89.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok25 (by rfl) (by rfl))⟩,
  ⟨27589, .support (SupportBatch89.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok25 (by rfl) (by rfl))⟩,
  ⟨27590, .support (SupportBatch89.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok25 (by rfl) (by rfl))⟩,
  ⟨27599, .support (SupportBatch89.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok25 (by rfl) (by rfl))⟩,
  ⟨27600, .support (SupportBatch89.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok26 (by rfl) (by rfl))⟩,
  ⟨27601, .support (SupportBatch89.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok26 (by rfl) (by rfl))⟩,
  ⟨27603, .support (SupportBatch89.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch89.ok26 (by rfl) (by rfl))⟩,
  ⟨27604, .support (SupportBatch89.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch89.ok26 (by rfl) (by rfl))⟩,
  ⟨27605, .support (SupportBatch89.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch89.ok27 (by rfl) (by rfl))⟩,
  ⟨27608, .support (SupportBatch89.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch89.ok27 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block455.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block455.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes455
