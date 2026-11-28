module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block18
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch5

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes18
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨1550, .support (SupportBatch5.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok2 (by rfl) (by rfl))⟩,
  ⟨1551, .support (SupportBatch5.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok2 (by rfl) (by rfl))⟩,
  ⟨1552, .support (SupportBatch5.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok2 (by rfl) (by rfl))⟩,
  ⟨1553, .positive (stress1Chunk_sound StressBatch0.ok9 1553 (by decide))⟩,
  ⟨1554, .support (SupportBatch5.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok3 (by rfl) (by rfl))⟩,
  ⟨1555, .positive (stress1Chunk_sound StressBatch0.ok9 1555 (by decide))⟩,
  ⟨1556, .support (SupportBatch5.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok3 (by rfl) (by rfl))⟩,
  ⟨1557, .support (SupportBatch5.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok3 (by rfl) (by rfl))⟩,
  ⟨1558, .positive (stress1Chunk_sound StressBatch0.ok9 1558 (by decide))⟩,
  ⟨1559, .positive (stress1Chunk_sound StressBatch0.ok9 1559 (by decide))⟩,
  ⟨1560, .support (SupportBatch5.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok3 (by rfl) (by rfl))⟩,
  ⟨1561, .support (SupportBatch5.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok4 (by rfl) (by rfl))⟩,
  ⟨1562, .support (SupportBatch5.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok4 (by rfl) (by rfl))⟩,
  ⟨1563, .positive (stress1Chunk_sound StressBatch0.ok9 1563 (by decide))⟩,
  ⟨1564, .positive (stress1Chunk_sound StressBatch0.ok9 1564 (by decide))⟩,
  ⟨1565, .support (SupportBatch5.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok4 (by rfl) (by rfl))⟩,
  ⟨1566, .positive (stress1Chunk_sound StressBatch0.ok9 1566 (by decide))⟩,
  ⟨1567, .support (SupportBatch5.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok4 (by rfl) (by rfl))⟩,
  ⟨1568, .support (SupportBatch5.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok5 (by rfl) (by rfl))⟩,
  ⟨1569, .support (SupportBatch5.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok5 (by rfl) (by rfl))⟩,
  ⟨1570, .support (SupportBatch5.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok5 (by rfl) (by rfl))⟩,
  ⟨1571, .support (SupportBatch5.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok5 (by rfl) (by rfl))⟩,
  ⟨1572, .support (SupportBatch5.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok6 (by rfl) (by rfl))⟩,
  ⟨1573, .support (SupportBatch5.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok6 (by rfl) (by rfl))⟩,
  ⟨1574, .support (SupportBatch5.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok6 (by rfl) (by rfl))⟩,
  ⟨1575, .support (SupportBatch5.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok6 (by rfl) (by rfl))⟩,
  ⟨1576, .support (SupportBatch5.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok7 (by rfl) (by rfl))⟩,
  ⟨1577, .positive (stress1Chunk_sound StressBatch0.ok9 1577 (by decide))⟩,
  ⟨1578, .support (SupportBatch5.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok7 (by rfl) (by rfl))⟩,
  ⟨1579, .positive (stress1Chunk_sound StressBatch0.ok9 1579 (by decide))⟩,
  ⟨1580, .support (SupportBatch5.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok7 (by rfl) (by rfl))⟩,
  ⟨1581, .support (SupportBatch5.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok7 (by rfl) (by rfl))⟩,
  ⟨1585, .positive (stress1Chunk_sound StressBatch0.ok9 1585 (by decide))⟩,
  ⟨1591, .support (SupportBatch5.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok8 (by rfl) (by rfl))⟩,
  ⟨1593, .support (SupportBatch5.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok8 (by rfl) (by rfl))⟩,
  ⟨1594, .support (SupportBatch5.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok8 (by rfl) (by rfl))⟩,
  ⟨1595, .support (SupportBatch5.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok8 (by rfl) (by rfl))⟩,
  ⟨1600, .support (SupportBatch5.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok9 (by rfl) (by rfl))⟩,
  ⟨1603, .positive (stress1Chunk_sound StressBatch0.ok10 1603 (by decide))⟩,
  ⟨1604, .support (SupportBatch5.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok9 (by rfl) (by rfl))⟩,
  ⟨1605, .support (SupportBatch5.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok9 (by rfl) (by rfl))⟩,
  ⟨1606, .support (SupportBatch5.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok9 (by rfl) (by rfl))⟩,
  ⟨1607, .positive (stress1Chunk_sound StressBatch0.ok10 1607 (by decide))⟩,
  ⟨1608, .support (SupportBatch5.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok10 (by rfl) (by rfl))⟩,
  ⟨1609, .support (SupportBatch5.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok10 (by rfl) (by rfl))⟩,
  ⟨1610, .support (SupportBatch5.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok10 (by rfl) (by rfl))⟩,
  ⟨1611, .positive (stress1Chunk_sound StressBatch0.ok10 1611 (by decide))⟩,
  ⟨1612, .support (SupportBatch5.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok10 (by rfl) (by rfl))⟩,
  ⟨1613, .positive (stress1Chunk_sound StressBatch0.ok10 1613 (by decide))⟩,
  ⟨1615, .support (SupportBatch5.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok11 (by rfl) (by rfl))⟩,
  ⟨1616, .support (SupportBatch5.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok11 (by rfl) (by rfl))⟩,
  ⟨1617, .support (SupportBatch5.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok11 (by rfl) (by rfl))⟩,
  ⟨1621, .support (SupportBatch5.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok11 (by rfl) (by rfl))⟩,
  ⟨1622, .support (SupportBatch5.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok12 (by rfl) (by rfl))⟩,
  ⟨1624, .positive (stress1Chunk_sound StressBatch0.ok10 1624 (by decide))⟩,
  ⟨1625, .support (SupportBatch5.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok12 (by rfl) (by rfl))⟩,
  ⟨1626, .support (SupportBatch5.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok12 (by rfl) (by rfl))⟩,
  ⟨1627, .support (SupportBatch5.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok12 (by rfl) (by rfl))⟩,
  ⟨1628, .support (SupportBatch5.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok13 (by rfl) (by rfl))⟩,
  ⟨1629, .positive (stress1Chunk_sound StressBatch0.ok10 1629 (by decide))⟩,
  ⟨1630, .support (SupportBatch5.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok13 (by rfl) (by rfl))⟩,
  ⟨1631, .support (SupportBatch5.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok13 (by rfl) (by rfl))⟩,
  ⟨1632, .support (SupportBatch5.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok13 (by rfl) (by rfl))⟩,
  ⟨1633, .positive (stress1Chunk_sound StressBatch0.ok10 1633 (by decide))⟩,
  ⟨1634, .support (SupportBatch5.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok14 (by rfl) (by rfl))⟩,
  ⟨1635, .support (SupportBatch5.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok14 (by rfl) (by rfl))⟩,
  ⟨1636, .positive (stress1Chunk_sound StressBatch0.ok10 1636 (by decide))⟩,
  ⟨1637, .support (SupportBatch5.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok14 (by rfl) (by rfl))⟩,
  ⟨1642, .support (SupportBatch5.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok14 (by rfl) (by rfl))⟩,
  ⟨1643, .support (SupportBatch5.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok15 (by rfl) (by rfl))⟩,
  ⟨1644, .support (SupportBatch5.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok15 (by rfl) (by rfl))⟩,
  ⟨1645, .support (SupportBatch5.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok15 (by rfl) (by rfl))⟩,
  ⟨1646, .support (SupportBatch5.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok15 (by rfl) (by rfl))⟩,
  ⟨1647, .support (SupportBatch5.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok16 (by rfl) (by rfl))⟩,
  ⟨1648, .positive (stress1Chunk_sound StressBatch0.ok10 1648 (by decide))⟩,
  ⟨1649, .support (SupportBatch5.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok16 (by rfl) (by rfl))⟩,
  ⟨1650, .support (SupportBatch5.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok16 (by rfl) (by rfl))⟩,
  ⟨1651, .positive (stress1Chunk_sound StressBatch0.ok10 1651 (by decide))⟩,
  ⟨1652, .support (SupportBatch5.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok16 (by rfl) (by rfl))⟩,
  ⟨1653, .support (SupportBatch5.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok17 (by rfl) (by rfl))⟩,
  ⟨1654, .positive (stress1Chunk_sound StressBatch0.ok10 1654 (by decide))⟩,
  ⟨1655, .positive (stress1Chunk_sound StressBatch0.ok10 1655 (by decide))⟩,
  ⟨1656, .support (SupportBatch5.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok17 (by rfl) (by rfl))⟩,
  ⟨1657, .support (SupportBatch5.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok17 (by rfl) (by rfl))⟩,
  ⟨1658, .support (SupportBatch5.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok17 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block18.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block18.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes18
