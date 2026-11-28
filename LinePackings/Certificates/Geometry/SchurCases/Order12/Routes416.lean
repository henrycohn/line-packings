module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block416
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch81
public import LinePackings.Certificates.Cases.Order12.SupportBatch82

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes416
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23356, .support (SupportBatch81.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok23 (by rfl) (by rfl))⟩,
  ⟨23380, .support (SupportBatch81.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok24 (by rfl) (by rfl))⟩,
  ⟨23392, .support (SupportBatch81.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok24 (by rfl) (by rfl))⟩,
  ⟨23397, .support (SupportBatch81.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok24 (by rfl) (by rfl))⟩,
  ⟨23398, .support (SupportBatch81.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok24 (by rfl) (by rfl))⟩,
  ⟨23400, .support (SupportBatch81.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok25 (by rfl) (by rfl))⟩,
  ⟨23402, .support (SupportBatch81.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok25 (by rfl) (by rfl))⟩,
  ⟨23403, .support (SupportBatch81.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok25 (by rfl) (by rfl))⟩,
  ⟨23410, .support (SupportBatch81.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok25 (by rfl) (by rfl))⟩,
  ⟨23412, .support (SupportBatch81.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok26 (by rfl) (by rfl))⟩,
  ⟨23414, .support (SupportBatch81.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok26 (by rfl) (by rfl))⟩,
  ⟨23418, .support (SupportBatch81.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok26 (by rfl) (by rfl))⟩,
  ⟨23421, .support (SupportBatch81.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok26 (by rfl) (by rfl))⟩,
  ⟨23422, .support (SupportBatch81.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok27 (by rfl) (by rfl))⟩,
  ⟨23423, .support (SupportBatch82.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok0 (by rfl) (by rfl))⟩,
  ⟨23425, .support (SupportBatch82.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok0 (by rfl) (by rfl))⟩,
  ⟨23426, .support (SupportBatch82.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok0 (by rfl) (by rfl))⟩,
  ⟨23427, .support (SupportBatch82.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block416.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block416.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes416
