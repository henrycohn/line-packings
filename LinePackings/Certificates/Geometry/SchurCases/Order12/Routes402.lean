module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block402
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch78
public import LinePackings.Certificates.Cases.Order12.SupportBatch79

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes402
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22410, .support (SupportBatch78.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok24 (by rfl) (by rfl))⟩,
  ⟨22415, .support (SupportBatch78.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok24 (by rfl) (by rfl))⟩,
  ⟨22419, .support (SupportBatch78.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok24 (by rfl) (by rfl))⟩,
  ⟨22428, .support (SupportBatch78.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok25 (by rfl) (by rfl))⟩,
  ⟨22429, .support (SupportBatch78.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok25 (by rfl) (by rfl))⟩,
  ⟨22465, .support (SupportBatch78.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok25 (by rfl) (by rfl))⟩,
  ⟨22467, .support (SupportBatch78.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok25 (by rfl) (by rfl))⟩,
  ⟨22468, .support (SupportBatch78.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok26 (by rfl) (by rfl))⟩,
  ⟨22469, .support (SupportBatch78.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok26 (by rfl) (by rfl))⟩,
  ⟨22471, .support (SupportBatch78.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok26 (by rfl) (by rfl))⟩,
  ⟨22472, .support (SupportBatch78.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok26 (by rfl) (by rfl))⟩,
  ⟨22474, .support (SupportBatch79.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch79.ok0 (by rfl) (by rfl))⟩,
  ⟨22475, .support (SupportBatch79.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch79.ok0 (by rfl) (by rfl))⟩,
  ⟨22480, .support (SupportBatch79.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch79.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block402.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block402.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes402
