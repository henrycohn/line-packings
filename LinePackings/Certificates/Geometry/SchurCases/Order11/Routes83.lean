module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block83
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch27

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes83
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨13252, .support (SupportBatch27.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok14 (by rfl) (by rfl))⟩,
  ⟨13256, .support (SupportBatch27.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok14 (by rfl) (by rfl))⟩,
  ⟨13264, .positive (stress1Chunk_sound StressBatch2.ok0 13264 (by decide))⟩,
  ⟨13265, .support (SupportBatch27.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok14 (by rfl) (by rfl))⟩,
  ⟨13270, .support (SupportBatch27.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok15 (by rfl) (by rfl))⟩,
  ⟨13271, .support (SupportBatch27.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok15 (by rfl) (by rfl))⟩,
  ⟨13275, .support (SupportBatch27.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok16 (by rfl) (by rfl))⟩,
  ⟨13277, .positive (stress1Chunk_sound StressBatch2.ok0 13277 (by decide))⟩,
  ⟨13278, .support (SupportBatch27.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok16 (by rfl) (by rfl))⟩,
  ⟨13280, .support (SupportBatch27.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok16 (by rfl) (by rfl))⟩,
  ⟨13281, .support (SupportBatch27.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok17 (by rfl) (by rfl))⟩,
  ⟨13283, .support (SupportBatch27.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok17 (by rfl) (by rfl))⟩,
  ⟨13287, .support (SupportBatch27.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok17 (by rfl) (by rfl))⟩,
  ⟨13311, .support (SupportBatch27.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok17 (by rfl) (by rfl))⟩,
  ⟨13322, .support (SupportBatch27.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok18 (by rfl) (by rfl))⟩,
  ⟨13328, .support (SupportBatch27.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok18 (by rfl) (by rfl))⟩,
  ⟨13330, .support (SupportBatch27.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok18 (by rfl) (by rfl))⟩,
  ⟨13347, .support (SupportBatch27.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok19 (by rfl) (by rfl))⟩,
  ⟨13349, .support (SupportBatch27.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok19 (by rfl) (by rfl))⟩,
  ⟨13350, .positive (stress1Chunk_sound StressBatch2.ok0 13350 (by decide))⟩,
  ⟨13352, .support (SupportBatch27.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok19 (by rfl) (by rfl))⟩,
  ⟨13353, .support (SupportBatch27.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok19 (by rfl) (by rfl))⟩,
  ⟨13361, .support (SupportBatch27.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok20 (by rfl) (by rfl))⟩,
  ⟨13363, .support (SupportBatch27.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok20 (by rfl) (by rfl))⟩,
  ⟨13367, .support (SupportBatch27.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok21 (by rfl) (by rfl))⟩,
  ⟨13372, .positive (stress1Chunk_sound StressBatch2.ok0 13372 (by decide))⟩,
  ⟨13373, .positive (stress1Chunk_sound StressBatch2.ok0 13373 (by decide))⟩,
  ⟨13374, .support (SupportBatch27.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok21 (by rfl) (by rfl))⟩,
  ⟨13375, .support (SupportBatch27.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok21 (by rfl) (by rfl))⟩,
  ⟨13377, .support (SupportBatch27.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok22 (by rfl) (by rfl))⟩,
  ⟨13380, .support (SupportBatch27.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok22 (by rfl) (by rfl))⟩,
  ⟨13384, .support (SupportBatch27.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok22 (by rfl) (by rfl))⟩,
  ⟨13385, .positive (stress1Chunk_sound StressBatch2.ok0 13385 (by decide))⟩,
  ⟨13386, .support (SupportBatch27.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok23 (by rfl) (by rfl))⟩,
  ⟨13391, .support (SupportBatch27.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok23 (by rfl) (by rfl))⟩,
  ⟨13396, .support (SupportBatch27.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok23 (by rfl) (by rfl))⟩,
  ⟨13398, .support (SupportBatch27.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok23 (by rfl) (by rfl))⟩,
  ⟨13399, .support (SupportBatch27.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok24 (by rfl) (by rfl))⟩,
  ⟨13403, .support (SupportBatch27.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok24 (by rfl) (by rfl))⟩,
  ⟨13408, .support (SupportBatch27.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok24 (by rfl) (by rfl))⟩,
  ⟨13417, .support (SupportBatch27.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok25 (by rfl) (by rfl))⟩,
  ⟨13420, .support (SupportBatch27.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok25 (by rfl) (by rfl))⟩,
  ⟨13437, .support (SupportBatch27.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok26 (by rfl) (by rfl))⟩,
  ⟨13438, .support (SupportBatch27.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok26 (by rfl) (by rfl))⟩,
  ⟨13439, .support (SupportBatch27.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok26 (by rfl) (by rfl))⟩,
  ⟨13440, .support (SupportBatch27.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok27 (by rfl) (by rfl))⟩,
  ⟨13442, .support (SupportBatch27.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok27 (by rfl) (by rfl))⟩,
  ⟨13443, .support (SupportBatch27.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok27 (by rfl) (by rfl))⟩,
  ⟨13444, .support (SupportBatch27.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok27 (by rfl) (by rfl))⟩,
  ⟨13445, .support (SupportBatch27.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok28 (by rfl) (by rfl))⟩,
  ⟨13446, .support (SupportBatch27.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok28 (by rfl) (by rfl))⟩,
  ⟨13450, .support (SupportBatch27.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok28 (by rfl) (by rfl))⟩,
  ⟨13451, .support (SupportBatch27.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok28 (by rfl) (by rfl))⟩,
  ⟨13452, .support (SupportBatch27.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok29 (by rfl) (by rfl))⟩,
  ⟨13454, .support (SupportBatch27.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok29 (by rfl) (by rfl))⟩,
  ⟨13455, .support (SupportBatch27.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok29 (by rfl) (by rfl))⟩,
  ⟨13456, .support (SupportBatch27.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok29 (by rfl) (by rfl))⟩,
  ⟨13463, .support (SupportBatch27.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok30 (by rfl) (by rfl))⟩,
  ⟨13464, .support (SupportBatch27.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok30 (by rfl) (by rfl))⟩,
  ⟨13465, .support (SupportBatch27.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok30 (by rfl) (by rfl))⟩,
  ⟨13467, .support (SupportBatch27.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok31 (by rfl) (by rfl))⟩,
  ⟨13470, .positive (stress1Chunk_sound StressBatch2.ok1 13470 (by decide))⟩]

theorem accepted : ∀ r ∈ Block83.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block83.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes83
