module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block195
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch42

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes195
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11546, .support (SupportBatch42.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok12 (by rfl) (by rfl))⟩,
  ⟨11548, .support (SupportBatch42.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok12 (by rfl) (by rfl))⟩,
  ⟨11549, .support (SupportBatch42.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok13 (by rfl) (by rfl))⟩,
  ⟨11550, .positive (stress1Chunk_sound StressBatch2.ok8 11550 (by decide))⟩,
  ⟨11551, .support (SupportBatch42.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok13 (by rfl) (by rfl))⟩,
  ⟨11552, .support (SupportBatch42.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok13 (by rfl) (by rfl))⟩,
  ⟨11553, .support (SupportBatch42.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok13 (by rfl) (by rfl))⟩,
  ⟨11554, .support (SupportBatch42.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok14 (by rfl) (by rfl))⟩,
  ⟨11555, .support (SupportBatch42.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok14 (by rfl) (by rfl))⟩,
  ⟨11556, .positive (stress1Chunk_sound StressBatch2.ok8 11556 (by decide))⟩,
  ⟨11558, .support (SupportBatch42.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok14 (by rfl) (by rfl))⟩,
  ⟨11559, .support (SupportBatch42.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok14 (by rfl) (by rfl))⟩,
  ⟨11560, .support (SupportBatch42.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok15 (by rfl) (by rfl))⟩,
  ⟨11561, .support (SupportBatch42.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok15 (by rfl) (by rfl))⟩,
  ⟨11562, .support (SupportBatch42.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok15 (by rfl) (by rfl))⟩,
  ⟨11563, .support (SupportBatch42.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok15 (by rfl) (by rfl))⟩,
  ⟨11564, .support (SupportBatch42.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok16 (by rfl) (by rfl))⟩,
  ⟨11566, .support (SupportBatch42.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok16 (by rfl) (by rfl))⟩,
  ⟨11567, .support (SupportBatch42.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok16 (by rfl) (by rfl))⟩,
  ⟨11568, .support (SupportBatch42.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok16 (by rfl) (by rfl))⟩,
  ⟨11569, .support (SupportBatch42.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok17 (by rfl) (by rfl))⟩,
  ⟨11570, .support (SupportBatch42.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok17 (by rfl) (by rfl))⟩,
  ⟨11571, .support (SupportBatch42.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok17 (by rfl) (by rfl))⟩,
  ⟨11572, .support (SupportBatch42.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok17 (by rfl) (by rfl))⟩,
  ⟨11573, .support (SupportBatch42.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok18 (by rfl) (by rfl))⟩,
  ⟨11574, .support (SupportBatch42.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok18 (by rfl) (by rfl))⟩,
  ⟨11575, .support (SupportBatch42.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok18 (by rfl) (by rfl))⟩,
  ⟨11576, .support (SupportBatch42.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok18 (by rfl) (by rfl))⟩,
  ⟨11578, .support (SupportBatch42.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok19 (by rfl) (by rfl))⟩,
  ⟨11579, .support (SupportBatch42.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok19 (by rfl) (by rfl))⟩,
  ⟨11580, .support (SupportBatch42.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok19 (by rfl) (by rfl))⟩,
  ⟨11581, .support (SupportBatch42.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok19 (by rfl) (by rfl))⟩,
  ⟨11582, .support (SupportBatch42.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok20 (by rfl) (by rfl))⟩,
  ⟨11583, .support (SupportBatch42.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok20 (by rfl) (by rfl))⟩,
  ⟨11584, .support (SupportBatch42.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok20 (by rfl) (by rfl))⟩,
  ⟨11585, .support (SupportBatch42.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok20 (by rfl) (by rfl))⟩,
  ⟨11586, .support (SupportBatch42.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok21 (by rfl) (by rfl))⟩,
  ⟨11587, .support (SupportBatch42.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok21 (by rfl) (by rfl))⟩,
  ⟨11588, .support (SupportBatch42.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok21 (by rfl) (by rfl))⟩,
  ⟨11589, .support (SupportBatch42.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok21 (by rfl) (by rfl))⟩,
  ⟨11590, .support (SupportBatch42.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok22 (by rfl) (by rfl))⟩,
  ⟨11591, .support (SupportBatch42.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok22 (by rfl) (by rfl))⟩,
  ⟨11592, .support (SupportBatch42.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok22 (by rfl) (by rfl))⟩,
  ⟨11593, .support (SupportBatch42.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok22 (by rfl) (by rfl))⟩,
  ⟨11594, .support (SupportBatch42.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok23 (by rfl) (by rfl))⟩,
  ⟨11595, .support (SupportBatch42.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok23 (by rfl) (by rfl))⟩,
  ⟨11596, .support (SupportBatch42.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok23 (by rfl) (by rfl))⟩,
  ⟨11597, .support (SupportBatch42.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok23 (by rfl) (by rfl))⟩,
  ⟨11598, .support (SupportBatch42.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok24 (by rfl) (by rfl))⟩,
  ⟨11599, .support (SupportBatch42.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok24 (by rfl) (by rfl))⟩,
  ⟨11600, .positive (stress1Chunk_sound StressBatch2.ok8 11600 (by decide))⟩,
  ⟨11601, .support (SupportBatch42.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok24 (by rfl) (by rfl))⟩,
  ⟨11602, .support (SupportBatch42.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok24 (by rfl) (by rfl))⟩,
  ⟨11603, .support (SupportBatch42.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok25 (by rfl) (by rfl))⟩,
  ⟨11604, .support (SupportBatch42.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok25 (by rfl) (by rfl))⟩,
  ⟨11605, .support (SupportBatch42.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok25 (by rfl) (by rfl))⟩,
  ⟨11606, .support (SupportBatch42.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok25 (by rfl) (by rfl))⟩,
  ⟨11607, .support (SupportBatch42.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok26 (by rfl) (by rfl))⟩,
  ⟨11608, .support (SupportBatch42.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok26 (by rfl) (by rfl))⟩,
  ⟨11609, .support (SupportBatch42.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok26 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block195.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block195.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes195
