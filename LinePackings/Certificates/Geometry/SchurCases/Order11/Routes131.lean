module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block131
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch40

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes131
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨17737, .support (SupportBatch40.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok17 (by rfl) (by rfl))⟩,
  ⟨17739, .support (SupportBatch40.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok17 (by rfl) (by rfl))⟩,
  ⟨17741, .support (SupportBatch40.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok17 (by rfl) (by rfl))⟩,
  ⟨17743, .support (SupportBatch40.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok18 (by rfl) (by rfl))⟩,
  ⟨17747, .support (SupportBatch40.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok19 (by rfl) (by rfl))⟩,
  ⟨17751, .support (SupportBatch40.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok19 (by rfl) (by rfl))⟩,
  ⟨17752, .support (SupportBatch40.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok20 (by rfl) (by rfl))⟩,
  ⟨17755, .support (SupportBatch40.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok20 (by rfl) (by rfl))⟩,
  ⟨17756, .support (SupportBatch40.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok20 (by rfl) (by rfl))⟩,
  ⟨17761, .support (SupportBatch40.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok21 (by rfl) (by rfl))⟩,
  ⟨17763, .support (SupportBatch40.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok21 (by rfl) (by rfl))⟩,
  ⟨17765, .support (SupportBatch40.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok21 (by rfl) (by rfl))⟩,
  ⟨17767, .support (SupportBatch40.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok21 (by rfl) (by rfl))⟩,
  ⟨17768, .support (SupportBatch40.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok22 (by rfl) (by rfl))⟩,
  ⟨17769, .support (SupportBatch40.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok22 (by rfl) (by rfl))⟩,
  ⟨17770, .support (SupportBatch40.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok22 (by rfl) (by rfl))⟩,
  ⟨17772, .support (SupportBatch40.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok22 (by rfl) (by rfl))⟩,
  ⟨17773, .support (SupportBatch40.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok23 (by rfl) (by rfl))⟩,
  ⟨17774, .support (SupportBatch40.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok23 (by rfl) (by rfl))⟩,
  ⟨17775, .support (SupportBatch40.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok23 (by rfl) (by rfl))⟩,
  ⟨17776, .support (SupportBatch40.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok23 (by rfl) (by rfl))⟩,
  ⟨17777, .support (SupportBatch40.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok24 (by rfl) (by rfl))⟩,
  ⟨17778, .support (SupportBatch40.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok24 (by rfl) (by rfl))⟩,
  ⟨17779, .support (SupportBatch40.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok24 (by rfl) (by rfl))⟩,
  ⟨17781, .support (SupportBatch40.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok24 (by rfl) (by rfl))⟩,
  ⟨17782, .support (SupportBatch40.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok25 (by rfl) (by rfl))⟩,
  ⟨17784, .support (SupportBatch40.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok25 (by rfl) (by rfl))⟩,
  ⟨17785, .support (SupportBatch40.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok25 (by rfl) (by rfl))⟩,
  ⟨17786, .support (SupportBatch40.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok25 (by rfl) (by rfl))⟩,
  ⟨17788, .support (SupportBatch40.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok26 (by rfl) (by rfl))⟩,
  ⟨17791, .support (SupportBatch40.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok26 (by rfl) (by rfl))⟩,
  ⟨17793, .support (SupportBatch40.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok26 (by rfl) (by rfl))⟩,
  ⟨17797, .support (SupportBatch40.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok26 (by rfl) (by rfl))⟩,
  ⟨17799, .support (SupportBatch40.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok27 (by rfl) (by rfl))⟩,
  ⟨17800, .support (SupportBatch40.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok27 (by rfl) (by rfl))⟩,
  ⟨17801, .support (SupportBatch40.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok27 (by rfl) (by rfl))⟩,
  ⟨17808, .support (SupportBatch40.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok27 (by rfl) (by rfl))⟩,
  ⟨17809, .support (SupportBatch40.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok28 (by rfl) (by rfl))⟩,
  ⟨17816, .support (SupportBatch40.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok28 (by rfl) (by rfl))⟩,
  ⟨17818, .support (SupportBatch40.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok28 (by rfl) (by rfl))⟩,
  ⟨17822, .support (SupportBatch40.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok29 (by rfl) (by rfl))⟩,
  ⟨17824, .support (SupportBatch40.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok29 (by rfl) (by rfl))⟩,
  ⟨17827, .support (SupportBatch40.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok29 (by rfl) (by rfl))⟩,
  ⟨17828, .support (SupportBatch40.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block131.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block131.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes131
