module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block328
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch66

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes328
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18717, .support (SupportBatch66.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok18 (by rfl) (by rfl))⟩,
  ⟨18721, .support (SupportBatch66.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok19 (by rfl) (by rfl))⟩,
  ⟨18730, .support (SupportBatch66.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok20 (by rfl) (by rfl))⟩,
  ⟨18735, .support (SupportBatch66.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok20 (by rfl) (by rfl))⟩,
  ⟨18738, .support (SupportBatch66.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok20 (by rfl) (by rfl))⟩,
  ⟨18750, .support (SupportBatch66.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok21 (by rfl) (by rfl))⟩,
  ⟨18751, .support (SupportBatch66.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok21 (by rfl) (by rfl))⟩,
  ⟨18752, .support (SupportBatch66.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok21 (by rfl) (by rfl))⟩,
  ⟨18753, .support (SupportBatch66.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok22 (by rfl) (by rfl))⟩,
  ⟨18754, .support (SupportBatch66.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok22 (by rfl) (by rfl))⟩,
  ⟨18756, .support (SupportBatch66.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok22 (by rfl) (by rfl))⟩,
  ⟨18757, .support (SupportBatch66.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok22 (by rfl) (by rfl))⟩,
  ⟨18758, .support (SupportBatch66.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok23 (by rfl) (by rfl))⟩,
  ⟨18759, .support (SupportBatch66.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok23 (by rfl) (by rfl))⟩,
  ⟨18760, .support (SupportBatch66.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok23 (by rfl) (by rfl))⟩,
  ⟨18762, .support (SupportBatch66.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok23 (by rfl) (by rfl))⟩,
  ⟨18765, .support (SupportBatch66.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok24 (by rfl) (by rfl))⟩,
  ⟨18766, .support (SupportBatch66.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok24 (by rfl) (by rfl))⟩,
  ⟨18767, .support (SupportBatch66.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok24 (by rfl) (by rfl))⟩,
  ⟨18768, .support (SupportBatch66.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok24 (by rfl) (by rfl))⟩,
  ⟨18769, .support (SupportBatch66.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok25 (by rfl) (by rfl))⟩,
  ⟨18770, .support (SupportBatch66.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok25 (by rfl) (by rfl))⟩,
  ⟨18771, .support (SupportBatch66.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok25 (by rfl) (by rfl))⟩,
  ⟨18772, .support (SupportBatch66.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok25 (by rfl) (by rfl))⟩,
  ⟨18773, .support (SupportBatch66.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok26 (by rfl) (by rfl))⟩,
  ⟨18774, .support (SupportBatch66.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch66.ok26 (by rfl) (by rfl))⟩,
  ⟨18775, .support (SupportBatch66.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch66.ok26 (by rfl) (by rfl))⟩,
  ⟨18776, .support (SupportBatch66.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch66.ok26 (by rfl) (by rfl))⟩,
  ⟨18777, .support (SupportBatch66.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch66.ok27 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block328.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block328.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes328
