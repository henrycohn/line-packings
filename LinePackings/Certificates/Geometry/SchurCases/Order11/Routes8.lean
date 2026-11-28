module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block8
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes8
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨1230, .support (SupportBatch3.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok3 (by rfl) (by rfl))⟩,
  ⟨1232, .support (SupportBatch3.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok3 (by rfl) (by rfl))⟩,
  ⟨1234, .support (SupportBatch3.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok3 (by rfl) (by rfl))⟩,
  ⟨1237, .support (SupportBatch3.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok3 (by rfl) (by rfl))⟩,
  ⟨1239, .support (SupportBatch3.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok4 (by rfl) (by rfl))⟩,
  ⟨1240, .support (SupportBatch3.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok4 (by rfl) (by rfl))⟩,
  ⟨1242, .support (SupportBatch3.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok4 (by rfl) (by rfl))⟩,
  ⟨1244, .support (SupportBatch3.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok4 (by rfl) (by rfl))⟩,
  ⟨1256, .support (SupportBatch3.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok5 (by rfl) (by rfl))⟩,
  ⟨1261, .support (SupportBatch3.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok5 (by rfl) (by rfl))⟩,
  ⟨1265, .support (SupportBatch3.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok5 (by rfl) (by rfl))⟩,
  ⟨1270, .support (SupportBatch3.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok5 (by rfl) (by rfl))⟩,
  ⟨1273, .support (SupportBatch3.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok6 (by rfl) (by rfl))⟩,
  ⟨1274, .support (SupportBatch3.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok6 (by rfl) (by rfl))⟩,
  ⟨1276, .support (SupportBatch3.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok6 (by rfl) (by rfl))⟩,
  ⟨1279, .support (SupportBatch3.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok6 (by rfl) (by rfl))⟩,
  ⟨1296, .support (SupportBatch3.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok7 (by rfl) (by rfl))⟩,
  ⟨1300, .support (SupportBatch3.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok7 (by rfl) (by rfl))⟩,
  ⟨1306, .support (SupportBatch3.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok7 (by rfl) (by rfl))⟩,
  ⟨1307, .support (SupportBatch3.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok8 (by rfl) (by rfl))⟩,
  ⟨1308, .support (SupportBatch3.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok8 (by rfl) (by rfl))⟩,
  ⟨1309, .support (SupportBatch3.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok8 (by rfl) (by rfl))⟩,
  ⟨1317, .support (SupportBatch3.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok8 (by rfl) (by rfl))⟩,
  ⟨1325, .support (SupportBatch3.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok9 (by rfl) (by rfl))⟩,
  ⟨1326, .support (SupportBatch3.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok9 (by rfl) (by rfl))⟩,
  ⟨1327, .support (SupportBatch3.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok9 (by rfl) (by rfl))⟩,
  ⟨1329, .support (SupportBatch3.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok9 (by rfl) (by rfl))⟩,
  ⟨1330, .support (SupportBatch3.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok10 (by rfl) (by rfl))⟩,
  ⟨1333, .support (SupportBatch3.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok10 (by rfl) (by rfl))⟩,
  ⟨1342, .support (SupportBatch3.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok10 (by rfl) (by rfl))⟩,
  ⟨1345, .support (SupportBatch3.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok10 (by rfl) (by rfl))⟩,
  ⟨1346, .support (SupportBatch3.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok11 (by rfl) (by rfl))⟩,
  ⟨1349, .support (SupportBatch3.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok11 (by rfl) (by rfl))⟩,
  ⟨1351, .support (SupportBatch3.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok11 (by rfl) (by rfl))⟩,
  ⟨1352, .support (SupportBatch3.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok11 (by rfl) (by rfl))⟩,
  ⟨1353, .support (SupportBatch3.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok12 (by rfl) (by rfl))⟩,
  ⟨1358, .support (SupportBatch3.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok12 (by rfl) (by rfl))⟩,
  ⟨1360, .support (SupportBatch3.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok12 (by rfl) (by rfl))⟩,
  ⟨1366, .support (SupportBatch3.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok12 (by rfl) (by rfl))⟩,
  ⟨1374, .support (SupportBatch3.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok13 (by rfl) (by rfl))⟩,
  ⟨1400, .support (SupportBatch3.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok13 (by rfl) (by rfl))⟩,
  ⟨1405, .support (SupportBatch3.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok13 (by rfl) (by rfl))⟩,
  ⟨1408, .support (SupportBatch3.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok13 (by rfl) (by rfl))⟩,
  ⟨1409, .support (SupportBatch3.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok14 (by rfl) (by rfl))⟩,
  ⟨1413, .support (SupportBatch3.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok14 (by rfl) (by rfl))⟩,
  ⟨1415, .support (SupportBatch3.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok14 (by rfl) (by rfl))⟩,
  ⟨1416, .support (SupportBatch3.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok14 (by rfl) (by rfl))⟩,
  ⟨1417, .support (SupportBatch3.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok15 (by rfl) (by rfl))⟩,
  ⟨1418, .support (SupportBatch3.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok15 (by rfl) (by rfl))⟩,
  ⟨1419, .support (SupportBatch3.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok15 (by rfl) (by rfl))⟩,
  ⟨1421, .support (SupportBatch3.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok16 (by rfl) (by rfl))⟩,
  ⟨1422, .support (SupportBatch3.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok16 (by rfl) (by rfl))⟩,
  ⟨1423, .support (SupportBatch3.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok16 (by rfl) (by rfl))⟩,
  ⟨1424, .support (SupportBatch3.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok16 (by rfl) (by rfl))⟩,
  ⟨1425, .support (SupportBatch3.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok17 (by rfl) (by rfl))⟩,
  ⟨1426, .support (SupportBatch3.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok17 (by rfl) (by rfl))⟩,
  ⟨1427, .support (SupportBatch3.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok17 (by rfl) (by rfl))⟩,
  ⟨1428, .support (SupportBatch3.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok17 (by rfl) (by rfl))⟩,
  ⟨1430, .support (SupportBatch3.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok18 (by rfl) (by rfl))⟩,
  ⟨1433, .support (SupportBatch3.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok18 (by rfl) (by rfl))⟩,
  ⟨1437, .support (SupportBatch3.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok18 (by rfl) (by rfl))⟩,
  ⟨1445, .support (SupportBatch3.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok19 (by rfl) (by rfl))⟩,
  ⟨1447, .support (SupportBatch3.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok19 (by rfl) (by rfl))⟩,
  ⟨1450, .support (SupportBatch3.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok19 (by rfl) (by rfl))⟩,
  ⟨1451, .support (SupportBatch3.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok19 (by rfl) (by rfl))⟩,
  ⟨1454, .support (SupportBatch3.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok20 (by rfl) (by rfl))⟩,
  ⟨1456, .support (SupportBatch3.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok20 (by rfl) (by rfl))⟩,
  ⟨1458, .support (SupportBatch3.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok20 (by rfl) (by rfl))⟩,
  ⟨1459, .support (SupportBatch3.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok20 (by rfl) (by rfl))⟩,
  ⟨1460, .support (SupportBatch3.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok21 (by rfl) (by rfl))⟩,
  ⟨1461, .support (SupportBatch3.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok21 (by rfl) (by rfl))⟩,
  ⟨1462, .support (SupportBatch3.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok21 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block8.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block8.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes8
