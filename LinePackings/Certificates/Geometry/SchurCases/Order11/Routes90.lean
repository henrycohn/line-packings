module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block90
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch29

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes90
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨14135, .support (SupportBatch29.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok18 (by rfl) (by rfl))⟩,
  ⟨14137, .support (SupportBatch29.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok18 (by rfl) (by rfl))⟩,
  ⟨14138, .support (SupportBatch29.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok18 (by rfl) (by rfl))⟩,
  ⟨14140, .support (SupportBatch29.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok19 (by rfl) (by rfl))⟩,
  ⟨14141, .support (SupportBatch29.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok19 (by rfl) (by rfl))⟩,
  ⟨14142, .support (SupportBatch29.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok19 (by rfl) (by rfl))⟩,
  ⟨14143, .support (SupportBatch29.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok19 (by rfl) (by rfl))⟩,
  ⟨14145, .support (SupportBatch29.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok20 (by rfl) (by rfl))⟩,
  ⟨14166, .support (SupportBatch29.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok20 (by rfl) (by rfl))⟩,
  ⟨14168, .support (SupportBatch29.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok20 (by rfl) (by rfl))⟩,
  ⟨14172, .support (SupportBatch29.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok21 (by rfl) (by rfl))⟩,
  ⟨14186, .support (SupportBatch29.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok21 (by rfl) (by rfl))⟩,
  ⟨14187, .support (SupportBatch29.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok21 (by rfl) (by rfl))⟩,
  ⟨14188, .positive (stress1Chunk_sound StressBatch2.ok2 14188 (by decide))⟩,
  ⟨14193, .support (SupportBatch29.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok21 (by rfl) (by rfl))⟩,
  ⟨14194, .support (SupportBatch29.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok22 (by rfl) (by rfl))⟩,
  ⟨14196, .support (SupportBatch29.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok22 (by rfl) (by rfl))⟩,
  ⟨14197, .support (SupportBatch29.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok22 (by rfl) (by rfl))⟩,
  ⟨14199, .support (SupportBatch29.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok22 (by rfl) (by rfl))⟩,
  ⟨14200, .support (SupportBatch29.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok23 (by rfl) (by rfl))⟩,
  ⟨14202, .support (SupportBatch29.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok23 (by rfl) (by rfl))⟩,
  ⟨14204, .support (SupportBatch29.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok23 (by rfl) (by rfl))⟩,
  ⟨14215, .support (SupportBatch29.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok24 (by rfl) (by rfl))⟩,
  ⟨14218, .support (SupportBatch29.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok24 (by rfl) (by rfl))⟩,
  ⟨14224, .support (SupportBatch29.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok24 (by rfl) (by rfl))⟩,
  ⟨14225, .support (SupportBatch29.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok25 (by rfl) (by rfl))⟩,
  ⟨14227, .support (SupportBatch29.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok25 (by rfl) (by rfl))⟩,
  ⟨14229, .support (SupportBatch29.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok25 (by rfl) (by rfl))⟩,
  ⟨14231, .support (SupportBatch29.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok25 (by rfl) (by rfl))⟩,
  ⟨14232, .support (SupportBatch29.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok26 (by rfl) (by rfl))⟩,
  ⟨14234, .support (SupportBatch29.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok26 (by rfl) (by rfl))⟩,
  ⟨14235, .support (SupportBatch29.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok26 (by rfl) (by rfl))⟩,
  ⟨14238, .support (SupportBatch29.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok27 (by rfl) (by rfl))⟩,
  ⟨14239, .support (SupportBatch29.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok27 (by rfl) (by rfl))⟩,
  ⟨14240, .support (SupportBatch29.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok27 (by rfl) (by rfl))⟩,
  ⟨14242, .support (SupportBatch29.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok27 (by rfl) (by rfl))⟩,
  ⟨14246, .support (SupportBatch29.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok28 (by rfl) (by rfl))⟩,
  ⟨14248, .support (SupportBatch29.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok28 (by rfl) (by rfl))⟩,
  ⟨14249, .support (SupportBatch29.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok28 (by rfl) (by rfl))⟩,
  ⟨14250, .support (SupportBatch29.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok28 (by rfl) (by rfl))⟩,
  ⟨14251, .support (SupportBatch29.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok29 (by rfl) (by rfl))⟩,
  ⟨14253, .support (SupportBatch29.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok29 (by rfl) (by rfl))⟩,
  ⟨14254, .support (SupportBatch29.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok29 (by rfl) (by rfl))⟩,
  ⟨14255, .support (SupportBatch29.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok29 (by rfl) (by rfl))⟩,
  ⟨14260, .support (SupportBatch29.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok30 (by rfl) (by rfl))⟩,
  ⟨14261, .support (SupportBatch29.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok30 (by rfl) (by rfl))⟩,
  ⟨14262, .support (SupportBatch29.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok30 (by rfl) (by rfl))⟩,
  ⟨14265, .support (SupportBatch29.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok30 (by rfl) (by rfl))⟩,
  ⟨14266, .support (SupportBatch29.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok31 (by rfl) (by rfl))⟩,
  ⟨14272, .support (SupportBatch29.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok31 (by rfl) (by rfl))⟩,
  ⟨14273, .support (SupportBatch29.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok31 (by rfl) (by rfl))⟩,
  ⟨14274, .support (SupportBatch29.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok31 (by rfl) (by rfl))⟩,
  ⟨14276, .support (SupportBatch29.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok32 (by rfl) (by rfl))⟩,
  ⟨14281, .support (SupportBatch29.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok32 (by rfl) (by rfl))⟩,
  ⟨14283, .support (SupportBatch29.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok32 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block90.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block90.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes90
