module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block16
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch4

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes16
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨1248, .support (SupportBatch4.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok18 (by rfl) (by rfl))⟩,
  ⟨1249, .support (SupportBatch4.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok18 (by rfl) (by rfl))⟩,
  ⟨1252, .support (SupportBatch4.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok18 (by rfl) (by rfl))⟩,
  ⟨1255, .support (SupportBatch4.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok19 (by rfl) (by rfl))⟩,
  ⟨1256, .support (SupportBatch4.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok19 (by rfl) (by rfl))⟩,
  ⟨1257, .support (SupportBatch4.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok19 (by rfl) (by rfl))⟩,
  ⟨1259, .support (SupportBatch4.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok20 (by rfl) (by rfl))⟩,
  ⟨1260, .support (SupportBatch4.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok20 (by rfl) (by rfl))⟩,
  ⟨1262, .support (SupportBatch4.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok20 (by rfl) (by rfl))⟩,
  ⟨1264, .support (SupportBatch4.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok20 (by rfl) (by rfl))⟩,
  ⟨1266, .support (SupportBatch4.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok21 (by rfl) (by rfl))⟩,
  ⟨1268, .support (SupportBatch4.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok21 (by rfl) (by rfl))⟩,
  ⟨1269, .support (SupportBatch4.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok21 (by rfl) (by rfl))⟩,
  ⟨1271, .support (SupportBatch4.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok21 (by rfl) (by rfl))⟩,
  ⟨1272, .support (SupportBatch4.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok22 (by rfl) (by rfl))⟩,
  ⟨1273, .support (SupportBatch4.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok22 (by rfl) (by rfl))⟩,
  ⟨1274, .support (SupportBatch4.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok22 (by rfl) (by rfl))⟩,
  ⟨1279, .support (SupportBatch4.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok22 (by rfl) (by rfl))⟩,
  ⟨1281, .support (SupportBatch4.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok23 (by rfl) (by rfl))⟩,
  ⟨1284, .support (SupportBatch4.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok23 (by rfl) (by rfl))⟩,
  ⟨1285, .support (SupportBatch4.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok23 (by rfl) (by rfl))⟩,
  ⟨1286, .support (SupportBatch4.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok23 (by rfl) (by rfl))⟩,
  ⟨1288, .support (SupportBatch4.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok24 (by rfl) (by rfl))⟩,
  ⟨1293, .support (SupportBatch4.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok24 (by rfl) (by rfl))⟩,
  ⟨1294, .support (SupportBatch4.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok24 (by rfl) (by rfl))⟩,
  ⟨1303, .support (SupportBatch4.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok26 (by rfl) (by rfl))⟩,
  ⟨1306, .support (SupportBatch4.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok27 (by rfl) (by rfl))⟩,
  ⟨1307, .support (SupportBatch4.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok27 (by rfl) (by rfl))⟩,
  ⟨1312, .support (SupportBatch4.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok27 (by rfl) (by rfl))⟩,
  ⟨1319, .support (SupportBatch4.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok28 (by rfl) (by rfl))⟩,
  ⟨1322, .support (SupportBatch4.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok28 (by rfl) (by rfl))⟩,
  ⟨1323, .support (SupportBatch4.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok28 (by rfl) (by rfl))⟩,
  ⟨1328, .support (SupportBatch4.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok29 (by rfl) (by rfl))⟩,
  ⟨1354, .support (SupportBatch4.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok29 (by rfl) (by rfl))⟩,
  ⟨1362, .support (SupportBatch4.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok29 (by rfl) (by rfl))⟩,
  ⟨1363, .support (SupportBatch4.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok30 (by rfl) (by rfl))⟩,
  ⟨1364, .positive (stress1Chunk_sound StressBatch0.ok5 1364 (by decide))⟩,
  ⟨1365, .positive (stress1Chunk_sound StressBatch0.ok6 1365 (by decide))⟩,
  ⟨1366, .positive (stress1Chunk_sound StressBatch0.ok6 1366 (by decide))⟩,
  ⟨1367, .positive (stress1Chunk_sound StressBatch0.ok6 1367 (by decide))⟩,
  ⟨1369, .support (SupportBatch4.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok30 (by rfl) (by rfl))⟩,
  ⟨1370, .support (SupportBatch4.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok30 (by rfl) (by rfl))⟩,
  ⟨1371, .support (SupportBatch4.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok30 (by rfl) (by rfl))⟩,
  ⟨1372, .support (SupportBatch4.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok31 (by rfl) (by rfl))⟩,
  ⟨1374, .positive (stress1Chunk_sound StressBatch0.ok6 1374 (by decide))⟩,
  ⟨1375, .support (SupportBatch4.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok31 (by rfl) (by rfl))⟩,
  ⟨1376, .support (SupportBatch4.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok31 (by rfl) (by rfl))⟩,
  ⟨1377, .support (SupportBatch4.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok32 (by rfl) (by rfl))⟩,
  ⟨1378, .support (SupportBatch4.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok32 (by rfl) (by rfl))⟩,
  ⟨1379, .positive (stress1Chunk_sound StressBatch0.ok6 1379 (by decide))⟩,
  ⟨1380, .support (SupportBatch4.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok32 (by rfl) (by rfl))⟩,
  ⟨1383, .positive (stress1Chunk_sound StressBatch0.ok6 1383 (by decide))⟩,
  ⟨1385, .support (SupportBatch4.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok33 (by rfl) (by rfl))⟩,
  ⟨1391, .support (SupportBatch4.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok34 (by rfl) (by rfl))⟩,
  ⟨1417, .positive (stress1Chunk_sound StressBatch0.ok6 1417 (by decide))⟩,
  ⟨1418, .positive (stress1Chunk_sound StressBatch0.ok6 1418 (by decide))⟩,
  ⟨1419, .support (SupportBatch4.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok34 (by rfl) (by rfl))⟩,
  ⟨1420, .positive (stress1Chunk_sound StressBatch0.ok6 1420 (by decide))⟩,
  ⟨1422, .positive (stress1Chunk_sound StressBatch0.ok6 1422 (by decide))⟩,
  ⟨1423, .positive (stress1Chunk_sound StressBatch0.ok6 1423 (by decide))⟩,
  ⟨1424, .support (SupportBatch4.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok35 (by rfl) (by rfl))⟩,
  ⟨1425, .positive (stress1Chunk_sound StressBatch0.ok6 1425 (by decide))⟩,
  ⟨1426, .positive (stress1Chunk_sound StressBatch0.ok6 1426 (by decide))⟩,
  ⟨1427, .support (SupportBatch4.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok35 (by rfl) (by rfl))⟩,
  ⟨1428, .positive (stress1Chunk_sound StressBatch0.ok6 1428 (by decide))⟩,
  ⟨1429, .positive (stress1Chunk_sound StressBatch0.ok6 1429 (by decide))⟩,
  ⟨1430, .support (SupportBatch4.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok35 (by rfl) (by rfl))⟩,
  ⟨1431, .positive (stress1Chunk_sound StressBatch0.ok6 1431 (by decide))⟩]

theorem accepted : ∀ r ∈ Block16.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block16.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes16
