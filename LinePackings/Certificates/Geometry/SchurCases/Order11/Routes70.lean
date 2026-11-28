module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block70
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch23

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes70
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨11300, .support (SupportBatch23.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok15 (by rfl) (by rfl))⟩,
  ⟨11301, .support (SupportBatch23.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok15 (by rfl) (by rfl))⟩,
  ⟨11302, .support (SupportBatch23.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok16 (by rfl) (by rfl))⟩,
  ⟨11303, .support (SupportBatch23.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok16 (by rfl) (by rfl))⟩,
  ⟨11304, .support (SupportBatch23.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok16 (by rfl) (by rfl))⟩,
  ⟨11305, .support (SupportBatch23.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok16 (by rfl) (by rfl))⟩,
  ⟨11308, .support (SupportBatch23.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok17 (by rfl) (by rfl))⟩,
  ⟨11309, .support (SupportBatch23.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok17 (by rfl) (by rfl))⟩,
  ⟨11310, .support (SupportBatch23.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok17 (by rfl) (by rfl))⟩,
  ⟨11311, .support (SupportBatch23.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok17 (by rfl) (by rfl))⟩,
  ⟨11312, .support (SupportBatch23.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok18 (by rfl) (by rfl))⟩,
  ⟨11313, .support (SupportBatch23.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok18 (by rfl) (by rfl))⟩,
  ⟨11314, .support (SupportBatch23.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok18 (by rfl) (by rfl))⟩,
  ⟨11315, .support (SupportBatch23.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok18 (by rfl) (by rfl))⟩,
  ⟨11316, .support (SupportBatch23.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok19 (by rfl) (by rfl))⟩,
  ⟨11317, .support (SupportBatch23.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok19 (by rfl) (by rfl))⟩,
  ⟨11318, .support (SupportBatch23.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok19 (by rfl) (by rfl))⟩,
  ⟨11321, .support (SupportBatch23.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok19 (by rfl) (by rfl))⟩,
  ⟨11324, .support (SupportBatch23.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok20 (by rfl) (by rfl))⟩,
  ⟨11325, .support (SupportBatch23.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok20 (by rfl) (by rfl))⟩,
  ⟨11326, .support (SupportBatch23.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok20 (by rfl) (by rfl))⟩,
  ⟨11330, .support (SupportBatch23.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok20 (by rfl) (by rfl))⟩,
  ⟨11332, .support (SupportBatch23.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok21 (by rfl) (by rfl))⟩,
  ⟨11334, .support (SupportBatch23.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok21 (by rfl) (by rfl))⟩,
  ⟨11335, .support (SupportBatch23.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok21 (by rfl) (by rfl))⟩,
  ⟨11336, .support (SupportBatch23.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok21 (by rfl) (by rfl))⟩,
  ⟨11340, .support (SupportBatch23.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok22 (by rfl) (by rfl))⟩,
  ⟨11341, .support (SupportBatch23.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok22 (by rfl) (by rfl))⟩,
  ⟨11342, .support (SupportBatch23.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok22 (by rfl) (by rfl))⟩,
  ⟨11346, .support (SupportBatch23.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok23 (by rfl) (by rfl))⟩,
  ⟨11347, .support (SupportBatch23.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok23 (by rfl) (by rfl))⟩,
  ⟨11349, .support (SupportBatch23.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok23 (by rfl) (by rfl))⟩,
  ⟨11350, .support (SupportBatch23.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok24 (by rfl) (by rfl))⟩,
  ⟨11351, .support (SupportBatch23.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok24 (by rfl) (by rfl))⟩,
  ⟨11355, .support (SupportBatch23.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok24 (by rfl) (by rfl))⟩,
  ⟨11358, .support (SupportBatch23.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok24 (by rfl) (by rfl))⟩,
  ⟨11359, .support (SupportBatch23.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok25 (by rfl) (by rfl))⟩,
  ⟨11360, .positive (stress1Chunk_sound StressBatch1.ok11 11360 (by decide))⟩,
  ⟨11361, .support (SupportBatch23.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok25 (by rfl) (by rfl))⟩,
  ⟨11362, .support (SupportBatch23.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok25 (by rfl) (by rfl))⟩,
  ⟨11363, .support (SupportBatch23.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok25 (by rfl) (by rfl))⟩,
  ⟨11364, .support (SupportBatch23.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok26 (by rfl) (by rfl))⟩,
  ⟨11367, .support (SupportBatch23.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok26 (by rfl) (by rfl))⟩,
  ⟨11368, .support (SupportBatch23.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok26 (by rfl) (by rfl))⟩,
  ⟨11372, .support (SupportBatch23.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok27 (by rfl) (by rfl))⟩,
  ⟨11373, .support (SupportBatch23.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok27 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block70.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block70.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes70
