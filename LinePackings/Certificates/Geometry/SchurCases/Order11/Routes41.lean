module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block41
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch14

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes41
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨7589, .support (SupportBatch14.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok24 (by rfl) (by rfl))⟩,
  ⟨7591, .support (SupportBatch14.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok24 (by rfl) (by rfl))⟩,
  ⟨7592, .support (SupportBatch14.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok25 (by rfl) (by rfl))⟩,
  ⟨7593, .support (SupportBatch14.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok25 (by rfl) (by rfl))⟩,
  ⟨7595, .support (SupportBatch14.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok25 (by rfl) (by rfl))⟩,
  ⟨7596, .support (SupportBatch14.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok25 (by rfl) (by rfl))⟩,
  ⟨7597, .support (SupportBatch14.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok26 (by rfl) (by rfl))⟩,
  ⟨7598, .support (SupportBatch14.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok26 (by rfl) (by rfl))⟩,
  ⟨7599, .support (SupportBatch14.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok26 (by rfl) (by rfl))⟩,
  ⟨7601, .support (SupportBatch14.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok26 (by rfl) (by rfl))⟩,
  ⟨7603, .support (SupportBatch14.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok27 (by rfl) (by rfl))⟩,
  ⟨7606, .support (SupportBatch14.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok27 (by rfl) (by rfl))⟩,
  ⟨7608, .support (SupportBatch14.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok27 (by rfl) (by rfl))⟩,
  ⟨7613, .support (SupportBatch14.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok27 (by rfl) (by rfl))⟩,
  ⟨7615, .support (SupportBatch14.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok28 (by rfl) (by rfl))⟩,
  ⟨7617, .support (SupportBatch14.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok28 (by rfl) (by rfl))⟩,
  ⟨7618, .support (SupportBatch14.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok28 (by rfl) (by rfl))⟩,
  ⟨7619, .support (SupportBatch14.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok28 (by rfl) (by rfl))⟩,
  ⟨7620, .support (SupportBatch14.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok29 (by rfl) (by rfl))⟩,
  ⟨7621, .support (SupportBatch14.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok29 (by rfl) (by rfl))⟩,
  ⟨7622, .support (SupportBatch14.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok29 (by rfl) (by rfl))⟩,
  ⟨7624, .support (SupportBatch14.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok29 (by rfl) (by rfl))⟩,
  ⟨7625, .support (SupportBatch14.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok30 (by rfl) (by rfl))⟩,
  ⟨7626, .support (SupportBatch14.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok30 (by rfl) (by rfl))⟩,
  ⟨7627, .support (SupportBatch14.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok30 (by rfl) (by rfl))⟩,
  ⟨7628, .support (SupportBatch14.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok30 (by rfl) (by rfl))⟩,
  ⟨7629, .support (SupportBatch14.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok31 (by rfl) (by rfl))⟩,
  ⟨7630, .support (SupportBatch14.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok31 (by rfl) (by rfl))⟩,
  ⟨7632, .support (SupportBatch14.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok31 (by rfl) (by rfl))⟩,
  ⟨7633, .support (SupportBatch14.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok31 (by rfl) (by rfl))⟩,
  ⟨7639, .support (SupportBatch14.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok32 (by rfl) (by rfl))⟩,
  ⟨7640, .support (SupportBatch14.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok32 (by rfl) (by rfl))⟩,
  ⟨7642, .support (SupportBatch14.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok32 (by rfl) (by rfl))⟩,
  ⟨7643, .support (SupportBatch14.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok32 (by rfl) (by rfl))⟩,
  ⟨7644, .support (SupportBatch14.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok33 (by rfl) (by rfl))⟩,
  ⟨7645, .support (SupportBatch14.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok33 (by rfl) (by rfl))⟩,
  ⟨7646, .support (SupportBatch14.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok33 (by rfl) (by rfl))⟩,
  ⟨7647, .support (SupportBatch14.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok33 (by rfl) (by rfl))⟩,
  ⟨7649, .support (SupportBatch14.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok34 (by rfl) (by rfl))⟩,
  ⟨7651, .support (SupportBatch14.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok34 (by rfl) (by rfl))⟩,
  ⟨7652, .support (SupportBatch14.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok34 (by rfl) (by rfl))⟩,
  ⟨7653, .support (SupportBatch14.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok34 (by rfl) (by rfl))⟩,
  ⟨7654, .support (SupportBatch14.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok35 (by rfl) (by rfl))⟩,
  ⟨7655, .support (SupportBatch14.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block41.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block41.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes41
