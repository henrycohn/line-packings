module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block9
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes9
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨1463, .support (SupportBatch3.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok21 (by rfl) (by rfl))⟩,
  ⟨1467, .support (SupportBatch3.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok22 (by rfl) (by rfl))⟩,
  ⟨1472, .support (SupportBatch3.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok22 (by rfl) (by rfl))⟩,
  ⟨1473, .support (SupportBatch3.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok22 (by rfl) (by rfl))⟩,
  ⟨1474, .support (SupportBatch3.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok22 (by rfl) (by rfl))⟩,
  ⟨1478, .support (SupportBatch3.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok23 (by rfl) (by rfl))⟩,
  ⟨1479, .support (SupportBatch3.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok23 (by rfl) (by rfl))⟩,
  ⟨1481, .support (SupportBatch3.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok23 (by rfl) (by rfl))⟩,
  ⟨1483, .support (SupportBatch3.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok23 (by rfl) (by rfl))⟩,
  ⟨1484, .support (SupportBatch3.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok24 (by rfl) (by rfl))⟩,
  ⟨1489, .support (SupportBatch3.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok24 (by rfl) (by rfl))⟩,
  ⟨1491, .support (SupportBatch3.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok24 (by rfl) (by rfl))⟩,
  ⟨1492, .support (SupportBatch3.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok24 (by rfl) (by rfl))⟩,
  ⟨1496, .support (SupportBatch3.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok25 (by rfl) (by rfl))⟩,
  ⟨1500, .support (SupportBatch3.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok25 (by rfl) (by rfl))⟩,
  ⟨1504, .support (SupportBatch3.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok26 (by rfl) (by rfl))⟩,
  ⟨1506, .support (SupportBatch3.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok26 (by rfl) (by rfl))⟩,
  ⟨1508, .support (SupportBatch3.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok26 (by rfl) (by rfl))⟩,
  ⟨1511, .support (SupportBatch3.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok27 (by rfl) (by rfl))⟩,
  ⟨1513, .support (SupportBatch3.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok27 (by rfl) (by rfl))⟩,
  ⟨1517, .support (SupportBatch3.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok27 (by rfl) (by rfl))⟩,
  ⟨1519, .support (SupportBatch3.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok28 (by rfl) (by rfl))⟩,
  ⟨1520, .support (SupportBatch3.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok28 (by rfl) (by rfl))⟩,
  ⟨1521, .support (SupportBatch3.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok28 (by rfl) (by rfl))⟩,
  ⟨1522, .support (SupportBatch3.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok28 (by rfl) (by rfl))⟩,
  ⟨1523, .support (SupportBatch3.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok29 (by rfl) (by rfl))⟩,
  ⟨1525, .support (SupportBatch3.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok29 (by rfl) (by rfl))⟩,
  ⟨1526, .support (SupportBatch3.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok29 (by rfl) (by rfl))⟩,
  ⟨1528, .support (SupportBatch3.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok29 (by rfl) (by rfl))⟩,
  ⟨1535, .support (SupportBatch3.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok30 (by rfl) (by rfl))⟩,
  ⟨1542, .support (SupportBatch3.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok30 (by rfl) (by rfl))⟩,
  ⟨1543, .support (SupportBatch3.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok30 (by rfl) (by rfl))⟩,
  ⟨1544, .support (SupportBatch3.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok30 (by rfl) (by rfl))⟩,
  ⟨1546, .support (SupportBatch3.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok31 (by rfl) (by rfl))⟩,
  ⟨1547, .support (SupportBatch3.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok31 (by rfl) (by rfl))⟩,
  ⟨1548, .support (SupportBatch3.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok31 (by rfl) (by rfl))⟩,
  ⟨1551, .support (SupportBatch3.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok32 (by rfl) (by rfl))⟩,
  ⟨1552, .support (SupportBatch3.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok32 (by rfl) (by rfl))⟩,
  ⟨1553, .support (SupportBatch3.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok32 (by rfl) (by rfl))⟩,
  ⟨1554, .support (SupportBatch3.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok32 (by rfl) (by rfl))⟩,
  ⟨1555, .support (SupportBatch3.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok33 (by rfl) (by rfl))⟩,
  ⟨1556, .support (SupportBatch3.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok33 (by rfl) (by rfl))⟩,
  ⟨1561, .support (SupportBatch3.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok33 (by rfl) (by rfl))⟩,
  ⟨1566, .support (SupportBatch3.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok33 (by rfl) (by rfl))⟩,
  ⟨1569, .support (SupportBatch3.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok34 (by rfl) (by rfl))⟩,
  ⟨1574, .support (SupportBatch3.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok34 (by rfl) (by rfl))⟩,
  ⟨1575, .support (SupportBatch3.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok34 (by rfl) (by rfl))⟩,
  ⟨1581, .support (SupportBatch3.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok34 (by rfl) (by rfl))⟩,
  ⟨1583, .support (SupportBatch3.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok35 (by rfl) (by rfl))⟩,
  ⟨1592, .support (SupportBatch3.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok35 (by rfl) (by rfl))⟩,
  ⟨1593, .support (SupportBatch3.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok36 (by rfl) (by rfl))⟩,
  ⟨1597, .support (SupportBatch3.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok36 (by rfl) (by rfl))⟩,
  ⟨1600, .support (SupportBatch3.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok36 (by rfl) (by rfl))⟩,
  ⟨1605, .support (SupportBatch3.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok36 (by rfl) (by rfl))⟩,
  ⟨1626, .support (SupportBatch3.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok37 (by rfl) (by rfl))⟩,
  ⟨1642, .support (SupportBatch3.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok37 (by rfl) (by rfl))⟩,
  ⟨1643, .support (SupportBatch3.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok37 (by rfl) (by rfl))⟩,
  ⟨1650, .support (SupportBatch3.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok37 (by rfl) (by rfl))⟩,
  ⟨1652, .support (SupportBatch3.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok38 (by rfl) (by rfl))⟩,
  ⟨1657, .support (SupportBatch3.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok38 (by rfl) (by rfl))⟩,
  ⟨1663, .support (SupportBatch3.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok38 (by rfl) (by rfl))⟩,
  ⟨1681, .support (SupportBatch3.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok38 (by rfl) (by rfl))⟩,
  ⟨1691, .support (SupportBatch3.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok39 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block9.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block9.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes9
