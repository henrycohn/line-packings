module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block134
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch41

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes134
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨18230, .support (SupportBatch41.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok12 (by rfl) (by rfl))⟩,
  ⟨18231, .support (SupportBatch41.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok13 (by rfl) (by rfl))⟩,
  ⟨18241, .support (SupportBatch41.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok13 (by rfl) (by rfl))⟩,
  ⟨18243, .support (SupportBatch41.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok13 (by rfl) (by rfl))⟩,
  ⟨18249, .support (SupportBatch41.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok14 (by rfl) (by rfl))⟩,
  ⟨18250, .support (SupportBatch41.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok14 (by rfl) (by rfl))⟩,
  ⟨18251, .support (SupportBatch41.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok14 (by rfl) (by rfl))⟩,
  ⟨18254, .support (SupportBatch41.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok14 (by rfl) (by rfl))⟩,
  ⟨18257, .support (SupportBatch41.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok15 (by rfl) (by rfl))⟩,
  ⟨18261, .support (SupportBatch41.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok15 (by rfl) (by rfl))⟩,
  ⟨18268, .support (SupportBatch41.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok15 (by rfl) (by rfl))⟩,
  ⟨18279, .support (SupportBatch41.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok16 (by rfl) (by rfl))⟩,
  ⟨18280, .support (SupportBatch41.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok16 (by rfl) (by rfl))⟩,
  ⟨18281, .support (SupportBatch41.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok16 (by rfl) (by rfl))⟩,
  ⟨18283, .support (SupportBatch41.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok16 (by rfl) (by rfl))⟩,
  ⟨18286, .support (SupportBatch41.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok17 (by rfl) (by rfl))⟩,
  ⟨18287, .support (SupportBatch41.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok17 (by rfl) (by rfl))⟩,
  ⟨18290, .support (SupportBatch41.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok17 (by rfl) (by rfl))⟩,
  ⟨18291, .support (SupportBatch41.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok18 (by rfl) (by rfl))⟩,
  ⟨18292, .support (SupportBatch41.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok18 (by rfl) (by rfl))⟩,
  ⟨18293, .support (SupportBatch41.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok18 (by rfl) (by rfl))⟩,
  ⟨18294, .support (SupportBatch41.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok18 (by rfl) (by rfl))⟩,
  ⟨18310, .support (SupportBatch41.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok19 (by rfl) (by rfl))⟩,
  ⟨18313, .support (SupportBatch41.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok19 (by rfl) (by rfl))⟩,
  ⟨18314, .support (SupportBatch41.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok19 (by rfl) (by rfl))⟩,
  ⟨18315, .support (SupportBatch41.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok20 (by rfl) (by rfl))⟩,
  ⟨18316, .support (SupportBatch41.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok20 (by rfl) (by rfl))⟩,
  ⟨18318, .support (SupportBatch41.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok20 (by rfl) (by rfl))⟩,
  ⟨18320, .support (SupportBatch41.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok20 (by rfl) (by rfl))⟩,
  ⟨18322, .support (SupportBatch41.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok21 (by rfl) (by rfl))⟩,
  ⟨18323, .support (SupportBatch41.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok21 (by rfl) (by rfl))⟩,
  ⟨18326, .support (SupportBatch41.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok21 (by rfl) (by rfl))⟩,
  ⟨18334, .support (SupportBatch41.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok21 (by rfl) (by rfl))⟩,
  ⟨18345, .support (SupportBatch41.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok22 (by rfl) (by rfl))⟩,
  ⟨18357, .support (SupportBatch41.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok22 (by rfl) (by rfl))⟩,
  ⟨18358, .support (SupportBatch41.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok22 (by rfl) (by rfl))⟩,
  ⟨18366, .support (SupportBatch41.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok23 (by rfl) (by rfl))⟩,
  ⟨18370, .positive (stress1Chunk_sound StressBatch2.ok6 18370 (by decide))⟩,
  ⟨18390, .support (SupportBatch41.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok23 (by rfl) (by rfl))⟩,
  ⟨18391, .support (SupportBatch41.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok23 (by rfl) (by rfl))⟩,
  ⟨18393, .support (SupportBatch41.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok23 (by rfl) (by rfl))⟩,
  ⟨18394, .positive (stress1Chunk_sound StressBatch2.ok6 18394 (by decide))⟩,
  ⟨18395, .support (SupportBatch41.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok24 (by rfl) (by rfl))⟩,
  ⟨18396, .support (SupportBatch41.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok24 (by rfl) (by rfl))⟩,
  ⟨18397, .support (SupportBatch41.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok24 (by rfl) (by rfl))⟩,
  ⟨18400, .support (SupportBatch41.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok24 (by rfl) (by rfl))⟩,
  ⟨18401, .support (SupportBatch41.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok25 (by rfl) (by rfl))⟩,
  ⟨18402, .support (SupportBatch41.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok25 (by rfl) (by rfl))⟩,
  ⟨18403, .support (SupportBatch41.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok25 (by rfl) (by rfl))⟩,
  ⟨18404, .support (SupportBatch41.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok25 (by rfl) (by rfl))⟩,
  ⟨18405, .support (SupportBatch41.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok26 (by rfl) (by rfl))⟩,
  ⟨18406, .support (SupportBatch41.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok26 (by rfl) (by rfl))⟩,
  ⟨18407, .support (SupportBatch41.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok26 (by rfl) (by rfl))⟩,
  ⟨18408, .support (SupportBatch41.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok26 (by rfl) (by rfl))⟩,
  ⟨18411, .support (SupportBatch41.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok27 (by rfl) (by rfl))⟩,
  ⟨18412, .support (SupportBatch41.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok27 (by rfl) (by rfl))⟩,
  ⟨18413, .support (SupportBatch41.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok27 (by rfl) (by rfl))⟩,
  ⟨18416, .support (SupportBatch41.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok27 (by rfl) (by rfl))⟩,
  ⟨18419, .support (SupportBatch41.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok28 (by rfl) (by rfl))⟩,
  ⟨18422, .support (SupportBatch41.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok28 (by rfl) (by rfl))⟩,
  ⟨18423, .support (SupportBatch41.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok28 (by rfl) (by rfl))⟩,
  ⟨18424, .support (SupportBatch41.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok28 (by rfl) (by rfl))⟩,
  ⟨18425, .support (SupportBatch41.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok29 (by rfl) (by rfl))⟩,
  ⟨18426, .support (SupportBatch41.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok29 (by rfl) (by rfl))⟩,
  ⟨18427, .support (SupportBatch41.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok29 (by rfl) (by rfl))⟩,
  ⟨18428, .support (SupportBatch41.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok29 (by rfl) (by rfl))⟩,
  ⟨18430, .support (SupportBatch41.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok30 (by rfl) (by rfl))⟩,
  ⟨18431, .support (SupportBatch41.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok30 (by rfl) (by rfl))⟩,
  ⟨18433, .support (SupportBatch41.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok30 (by rfl) (by rfl))⟩,
  ⟨18438, .support (SupportBatch41.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok30 (by rfl) (by rfl))⟩,
  ⟨18441, .support (SupportBatch41.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok31 (by rfl) (by rfl))⟩,
  ⟨18442, .support (SupportBatch41.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok31 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block134.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block134.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes134
