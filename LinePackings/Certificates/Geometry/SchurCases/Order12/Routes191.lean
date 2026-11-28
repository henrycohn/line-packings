module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block191
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch41

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes191
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11318, .support (SupportBatch41.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok15 (by rfl) (by rfl))⟩,
  ⟨11319, .support (SupportBatch41.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok15 (by rfl) (by rfl))⟩,
  ⟨11320, .support (SupportBatch41.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok16 (by rfl) (by rfl))⟩,
  ⟨11325, .support (SupportBatch41.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok16 (by rfl) (by rfl))⟩,
  ⟨11328, .support (SupportBatch41.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok16 (by rfl) (by rfl))⟩,
  ⟨11329, .support (SupportBatch41.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok17 (by rfl) (by rfl))⟩,
  ⟨11330, .support (SupportBatch41.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok17 (by rfl) (by rfl))⟩,
  ⟨11331, .support (SupportBatch41.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok17 (by rfl) (by rfl))⟩,
  ⟨11332, .support (SupportBatch41.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok17 (by rfl) (by rfl))⟩,
  ⟨11333, .support (SupportBatch41.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok18 (by rfl) (by rfl))⟩,
  ⟨11334, .support (SupportBatch41.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok18 (by rfl) (by rfl))⟩,
  ⟨11335, .support (SupportBatch41.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok18 (by rfl) (by rfl))⟩,
  ⟨11336, .support (SupportBatch41.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok18 (by rfl) (by rfl))⟩,
  ⟨11345, .support (SupportBatch41.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok19 (by rfl) (by rfl))⟩,
  ⟨11346, .support (SupportBatch41.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok19 (by rfl) (by rfl))⟩,
  ⟨11354, .support (SupportBatch41.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok20 (by rfl) (by rfl))⟩,
  ⟨11361, .support (SupportBatch41.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok21 (by rfl) (by rfl))⟩,
  ⟨11362, .support (SupportBatch41.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok22 (by rfl) (by rfl))⟩,
  ⟨11363, .support (SupportBatch41.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok22 (by rfl) (by rfl))⟩,
  ⟨11364, .support (SupportBatch41.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok22 (by rfl) (by rfl))⟩,
  ⟨11365, .support (SupportBatch41.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok22 (by rfl) (by rfl))⟩,
  ⟨11366, .support (SupportBatch41.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok23 (by rfl) (by rfl))⟩,
  ⟨11367, .support (SupportBatch41.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok23 (by rfl) (by rfl))⟩,
  ⟨11368, .support (SupportBatch41.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok23 (by rfl) (by rfl))⟩,
  ⟨11369, .support (SupportBatch41.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok23 (by rfl) (by rfl))⟩,
  ⟨11370, .support (SupportBatch41.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok24 (by rfl) (by rfl))⟩,
  ⟨11371, .support (SupportBatch41.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok24 (by rfl) (by rfl))⟩,
  ⟨11372, .support (SupportBatch41.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok24 (by rfl) (by rfl))⟩,
  ⟨11373, .support (SupportBatch41.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok24 (by rfl) (by rfl))⟩,
  ⟨11374, .support (SupportBatch41.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok25 (by rfl) (by rfl))⟩,
  ⟨11375, .support (SupportBatch41.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok25 (by rfl) (by rfl))⟩,
  ⟨11376, .support (SupportBatch41.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok25 (by rfl) (by rfl))⟩,
  ⟨11377, .support (SupportBatch41.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok25 (by rfl) (by rfl))⟩,
  ⟨11378, .support (SupportBatch41.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok26 (by rfl) (by rfl))⟩,
  ⟨11379, .support (SupportBatch41.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok26 (by rfl) (by rfl))⟩,
  ⟨11380, .support (SupportBatch41.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok26 (by rfl) (by rfl))⟩,
  ⟨11381, .support (SupportBatch41.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok26 (by rfl) (by rfl))⟩,
  ⟨11382, .support (SupportBatch41.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok27 (by rfl) (by rfl))⟩,
  ⟨11383, .support (SupportBatch41.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok27 (by rfl) (by rfl))⟩,
  ⟨11386, .support (SupportBatch41.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok28 (by rfl) (by rfl))⟩,
  ⟨11396, .support (SupportBatch41.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok30 (by rfl) (by rfl))⟩,
  ⟨11397, .support (SupportBatch41.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok30 (by rfl) (by rfl))⟩,
  ⟨11398, .support (SupportBatch41.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok30 (by rfl) (by rfl))⟩,
  ⟨11399, .support (SupportBatch41.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok30 (by rfl) (by rfl))⟩,
  ⟨11400, .support (SupportBatch41.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok31 (by rfl) (by rfl))⟩,
  ⟨11401, .support (SupportBatch41.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok31 (by rfl) (by rfl))⟩,
  ⟨11402, .support (SupportBatch41.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok31 (by rfl) (by rfl))⟩,
  ⟨11403, .support (SupportBatch41.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok31 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block191.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block191.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes191
