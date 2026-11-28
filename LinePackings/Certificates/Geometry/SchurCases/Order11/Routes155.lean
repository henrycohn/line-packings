module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block155
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch46

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes155
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨22847, .support (SupportBatch46.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok16 (by rfl) (by rfl))⟩,
  ⟨22866, .support (SupportBatch46.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok17 (by rfl) (by rfl))⟩,
  ⟨22869, .support (SupportBatch46.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok17 (by rfl) (by rfl))⟩,
  ⟨22872, .support (SupportBatch46.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok17 (by rfl) (by rfl))⟩,
  ⟨22910, .support (SupportBatch46.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok18 (by rfl) (by rfl))⟩,
  ⟨22921, .support (SupportBatch46.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok18 (by rfl) (by rfl))⟩,
  ⟨22922, .support (SupportBatch46.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok18 (by rfl) (by rfl))⟩,
  ⟨22923, .support (SupportBatch46.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok18 (by rfl) (by rfl))⟩,
  ⟨22930, .support (SupportBatch46.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok19 (by rfl) (by rfl))⟩,
  ⟨22932, .support (SupportBatch46.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok19 (by rfl) (by rfl))⟩,
  ⟨22933, .support (SupportBatch46.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok19 (by rfl) (by rfl))⟩,
  ⟨22935, .support (SupportBatch46.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok20 (by rfl) (by rfl))⟩,
  ⟨22936, .support (SupportBatch46.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok20 (by rfl) (by rfl))⟩,
  ⟨22937, .support (SupportBatch46.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok20 (by rfl) (by rfl))⟩,
  ⟨22940, .support (SupportBatch46.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok20 (by rfl) (by rfl))⟩,
  ⟨22942, .support (SupportBatch46.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok21 (by rfl) (by rfl))⟩,
  ⟨22943, .support (SupportBatch46.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok21 (by rfl) (by rfl))⟩,
  ⟨22944, .support (SupportBatch46.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok21 (by rfl) (by rfl))⟩,
  ⟨22945, .support (SupportBatch46.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok21 (by rfl) (by rfl))⟩,
  ⟨22947, .support (SupportBatch46.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok22 (by rfl) (by rfl))⟩,
  ⟨22948, .support (SupportBatch46.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok22 (by rfl) (by rfl))⟩,
  ⟨22949, .support (SupportBatch46.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok22 (by rfl) (by rfl))⟩,
  ⟨22956, .support (SupportBatch46.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok23 (by rfl) (by rfl))⟩,
  ⟨22957, .support (SupportBatch46.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok23 (by rfl) (by rfl))⟩,
  ⟨22959, .support (SupportBatch46.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok23 (by rfl) (by rfl))⟩,
  ⟨22960, .support (SupportBatch46.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok23 (by rfl) (by rfl))⟩,
  ⟨22961, .support (SupportBatch46.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok24 (by rfl) (by rfl))⟩,
  ⟨22965, .support (SupportBatch46.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok24 (by rfl) (by rfl))⟩,
  ⟨22966, .support (SupportBatch46.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok24 (by rfl) (by rfl))⟩,
  ⟨22967, .support (SupportBatch46.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok24 (by rfl) (by rfl))⟩,
  ⟨22968, .support (SupportBatch46.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok25 (by rfl) (by rfl))⟩,
  ⟨22969, .support (SupportBatch46.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok25 (by rfl) (by rfl))⟩,
  ⟨22970, .support (SupportBatch46.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok25 (by rfl) (by rfl))⟩,
  ⟨22971, .support (SupportBatch46.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok25 (by rfl) (by rfl))⟩,
  ⟨22972, .support (SupportBatch46.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok26 (by rfl) (by rfl))⟩,
  ⟨22973, .support (SupportBatch46.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok26 (by rfl) (by rfl))⟩,
  ⟨22974, .support (SupportBatch46.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok26 (by rfl) (by rfl))⟩,
  ⟨22975, .support (SupportBatch46.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok26 (by rfl) (by rfl))⟩,
  ⟨22976, .support (SupportBatch46.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok27 (by rfl) (by rfl))⟩,
  ⟨22977, .support (SupportBatch46.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok27 (by rfl) (by rfl))⟩,
  ⟨22978, .support (SupportBatch46.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok27 (by rfl) (by rfl))⟩,
  ⟨22979, .support (SupportBatch46.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok27 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block155.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block155.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes155
