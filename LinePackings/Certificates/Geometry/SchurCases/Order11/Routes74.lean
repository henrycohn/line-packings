module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block74
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch24

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes74
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨11594, .support (SupportBatch24.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok13 (by rfl) (by rfl))⟩,
  ⟨11595, .support (SupportBatch24.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok13 (by rfl) (by rfl))⟩,
  ⟨11596, .support (SupportBatch24.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok13 (by rfl) (by rfl))⟩,
  ⟨11599, .support (SupportBatch24.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok14 (by rfl) (by rfl))⟩,
  ⟨11601, .support (SupportBatch24.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok14 (by rfl) (by rfl))⟩,
  ⟨11602, .support (SupportBatch24.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok14 (by rfl) (by rfl))⟩,
  ⟨11603, .support (SupportBatch24.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok14 (by rfl) (by rfl))⟩,
  ⟨11606, .support (SupportBatch24.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok15 (by rfl) (by rfl))⟩,
  ⟨11607, .support (SupportBatch24.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok15 (by rfl) (by rfl))⟩,
  ⟨11610, .support (SupportBatch24.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok15 (by rfl) (by rfl))⟩,
  ⟨11614, .support (SupportBatch24.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok15 (by rfl) (by rfl))⟩,
  ⟨11617, .support (SupportBatch24.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok16 (by rfl) (by rfl))⟩,
  ⟨11618, .support (SupportBatch24.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok16 (by rfl) (by rfl))⟩,
  ⟨11620, .support (SupportBatch24.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok16 (by rfl) (by rfl))⟩,
  ⟨11621, .support (SupportBatch24.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok16 (by rfl) (by rfl))⟩,
  ⟨11622, .support (SupportBatch24.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok17 (by rfl) (by rfl))⟩,
  ⟨11623, .support (SupportBatch24.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok17 (by rfl) (by rfl))⟩,
  ⟨11624, .support (SupportBatch24.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok17 (by rfl) (by rfl))⟩,
  ⟨11625, .support (SupportBatch24.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok17 (by rfl) (by rfl))⟩,
  ⟨11626, .support (SupportBatch24.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok18 (by rfl) (by rfl))⟩,
  ⟨11627, .support (SupportBatch24.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok18 (by rfl) (by rfl))⟩,
  ⟨11628, .support (SupportBatch24.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok18 (by rfl) (by rfl))⟩,
  ⟨11629, .support (SupportBatch24.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok18 (by rfl) (by rfl))⟩,
  ⟨11630, .support (SupportBatch24.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok19 (by rfl) (by rfl))⟩,
  ⟨11631, .support (SupportBatch24.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok19 (by rfl) (by rfl))⟩,
  ⟨11632, .support (SupportBatch24.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok19 (by rfl) (by rfl))⟩,
  ⟨11633, .support (SupportBatch24.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok19 (by rfl) (by rfl))⟩,
  ⟨11634, .support (SupportBatch24.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok20 (by rfl) (by rfl))⟩,
  ⟨11635, .support (SupportBatch24.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok20 (by rfl) (by rfl))⟩,
  ⟨11636, .support (SupportBatch24.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok20 (by rfl) (by rfl))⟩,
  ⟨11637, .support (SupportBatch24.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok20 (by rfl) (by rfl))⟩,
  ⟨11638, .support (SupportBatch24.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok21 (by rfl) (by rfl))⟩,
  ⟨11641, .support (SupportBatch24.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok21 (by rfl) (by rfl))⟩,
  ⟨11643, .support (SupportBatch24.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok21 (by rfl) (by rfl))⟩,
  ⟨11644, .support (SupportBatch24.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok21 (by rfl) (by rfl))⟩,
  ⟨11645, .support (SupportBatch24.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok22 (by rfl) (by rfl))⟩,
  ⟨11648, .support (SupportBatch24.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok22 (by rfl) (by rfl))⟩,
  ⟨11649, .support (SupportBatch24.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok22 (by rfl) (by rfl))⟩,
  ⟨11650, .support (SupportBatch24.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok22 (by rfl) (by rfl))⟩,
  ⟨11651, .support (SupportBatch24.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok23 (by rfl) (by rfl))⟩,
  ⟨11652, .support (SupportBatch24.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok23 (by rfl) (by rfl))⟩,
  ⟨11653, .support (SupportBatch24.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok23 (by rfl) (by rfl))⟩,
  ⟨11655, .support (SupportBatch24.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok23 (by rfl) (by rfl))⟩,
  ⟨11656, .support (SupportBatch24.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok24 (by rfl) (by rfl))⟩,
  ⟨11657, .support (SupportBatch24.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok24 (by rfl) (by rfl))⟩,
  ⟨11658, .support (SupportBatch24.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok24 (by rfl) (by rfl))⟩,
  ⟨11659, .support (SupportBatch24.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok24 (by rfl) (by rfl))⟩,
  ⟨11660, .positive (stress1Chunk_sound StressBatch1.ok11 11660 (by decide))⟩,
  ⟨11662, .support (SupportBatch24.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok25 (by rfl) (by rfl))⟩,
  ⟨11666, .support (SupportBatch24.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok25 (by rfl) (by rfl))⟩,
  ⟨11670, .support (SupportBatch24.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok25 (by rfl) (by rfl))⟩,
  ⟨11671, .support (SupportBatch24.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok25 (by rfl) (by rfl))⟩,
  ⟨11672, .support (SupportBatch24.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok26 (by rfl) (by rfl))⟩,
  ⟨11677, .support (SupportBatch24.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok26 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block74.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block74.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes74
