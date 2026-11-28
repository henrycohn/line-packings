module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block414
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch81

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes414
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23248, .support (SupportBatch81.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok15 (by rfl) (by rfl))⟩,
  ⟨23249, .support (SupportBatch81.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok15 (by rfl) (by rfl))⟩,
  ⟨23250, .support (SupportBatch81.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok15 (by rfl) (by rfl))⟩,
  ⟨23251, .support (SupportBatch81.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok15 (by rfl) (by rfl))⟩,
  ⟨23257, .support (SupportBatch81.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok16 (by rfl) (by rfl))⟩,
  ⟨23260, .support (SupportBatch81.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok16 (by rfl) (by rfl))⟩,
  ⟨23265, .support (SupportBatch81.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok16 (by rfl) (by rfl))⟩,
  ⟨23268, .support (SupportBatch81.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok16 (by rfl) (by rfl))⟩,
  ⟨23269, .support (SupportBatch81.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok17 (by rfl) (by rfl))⟩,
  ⟨23275, .support (SupportBatch81.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok17 (by rfl) (by rfl))⟩,
  ⟨23277, .support (SupportBatch81.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok17 (by rfl) (by rfl))⟩,
  ⟨23280, .support (SupportBatch81.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok17 (by rfl) (by rfl))⟩,
  ⟨23281, .support (SupportBatch81.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok18 (by rfl) (by rfl))⟩,
  ⟨23284, .support (SupportBatch81.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok18 (by rfl) (by rfl))⟩,
  ⟨23304, .support (SupportBatch81.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block414.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block414.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes414
