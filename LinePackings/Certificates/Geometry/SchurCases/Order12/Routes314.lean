module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block314
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch64

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes314
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18309, .support (SupportBatch64.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok18 (by rfl) (by rfl))⟩,
  ⟨18311, .support (SupportBatch64.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok18 (by rfl) (by rfl))⟩,
  ⟨18312, .support (SupportBatch64.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok18 (by rfl) (by rfl))⟩,
  ⟨18314, .support (SupportBatch64.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok19 (by rfl) (by rfl))⟩,
  ⟨18315, .support (SupportBatch64.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok19 (by rfl) (by rfl))⟩,
  ⟨18316, .support (SupportBatch64.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok19 (by rfl) (by rfl))⟩,
  ⟨18319, .support (SupportBatch64.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok19 (by rfl) (by rfl))⟩,
  ⟨18320, .support (SupportBatch64.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok20 (by rfl) (by rfl))⟩,
  ⟨18322, .support (SupportBatch64.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok20 (by rfl) (by rfl))⟩,
  ⟨18323, .support (SupportBatch64.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok20 (by rfl) (by rfl))⟩,
  ⟨18324, .support (SupportBatch64.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok20 (by rfl) (by rfl))⟩,
  ⟨18325, .support (SupportBatch64.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok21 (by rfl) (by rfl))⟩,
  ⟨18328, .support (SupportBatch64.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok21 (by rfl) (by rfl))⟩,
  ⟨18330, .support (SupportBatch64.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch64.ok21 (by rfl) (by rfl))⟩,
  ⟨18334, .support (SupportBatch64.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch64.ok21 (by rfl) (by rfl))⟩,
  ⟨18336, .support (SupportBatch64.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch64.ok22 (by rfl) (by rfl))⟩,
  ⟨18343, .support (SupportBatch64.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch64.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block314.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block314.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes314
