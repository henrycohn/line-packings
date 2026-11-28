module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block19
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch5

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes19
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨1659, .support (SupportBatch5.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok18 (by rfl) (by rfl))⟩,
  ⟨1660, .positive (stress1Chunk_sound StressBatch0.ok10 1660 (by decide))⟩,
  ⟨1661, .support (SupportBatch5.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok18 (by rfl) (by rfl))⟩,
  ⟨1662, .positive (stress1Chunk_sound StressBatch0.ok10 1662 (by decide))⟩,
  ⟨1663, .positive (stress1Chunk_sound StressBatch0.ok10 1663 (by decide))⟩,
  ⟨1664, .support (SupportBatch5.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok18 (by rfl) (by rfl))⟩,
  ⟨1665, .positive (stress1Chunk_sound StressBatch0.ok10 1665 (by decide))⟩,
  ⟨1666, .positive (stress1Chunk_sound StressBatch0.ok10 1666 (by decide))⟩,
  ⟨1667, .positive (stress1Chunk_sound StressBatch0.ok11 1667 (by decide))⟩,
  ⟨1668, .support (SupportBatch5.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok18 (by rfl) (by rfl))⟩,
  ⟨1669, .positive (stress1Chunk_sound StressBatch0.ok11 1669 (by decide))⟩,
  ⟨1670, .support (SupportBatch5.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok19 (by rfl) (by rfl))⟩,
  ⟨1671, .support (SupportBatch5.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok19 (by rfl) (by rfl))⟩,
  ⟨1672, .positive (stress1Chunk_sound StressBatch0.ok11 1672 (by decide))⟩,
  ⟨1673, .positive (stress1Chunk_sound StressBatch0.ok11 1673 (by decide))⟩,
  ⟨1674, .support (SupportBatch5.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok19 (by rfl) (by rfl))⟩,
  ⟨1675, .positive (stress1Chunk_sound StressBatch0.ok11 1675 (by decide))⟩,
  ⟨1676, .support (SupportBatch5.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok19 (by rfl) (by rfl))⟩,
  ⟨1677, .positive (stress1Chunk_sound StressBatch0.ok11 1677 (by decide))⟩,
  ⟨1678, .positive (stress1Chunk_sound StressBatch0.ok11 1678 (by decide))⟩,
  ⟨1679, .support (SupportBatch5.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok20 (by rfl) (by rfl))⟩,
  ⟨1680, .support (SupportBatch5.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok20 (by rfl) (by rfl))⟩,
  ⟨1681, .support (SupportBatch5.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok20 (by rfl) (by rfl))⟩,
  ⟨1682, .support (SupportBatch5.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok20 (by rfl) (by rfl))⟩,
  ⟨1683, .support (SupportBatch5.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok21 (by rfl) (by rfl))⟩,
  ⟨1684, .support (SupportBatch5.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok21 (by rfl) (by rfl))⟩,
  ⟨1685, .support (SupportBatch5.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok21 (by rfl) (by rfl))⟩,
  ⟨1686, .positive (stress1Chunk_sound StressBatch0.ok11 1686 (by decide))⟩,
  ⟨1687, .support (SupportBatch5.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok21 (by rfl) (by rfl))⟩,
  ⟨1688, .support (SupportBatch5.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok22 (by rfl) (by rfl))⟩,
  ⟨1689, .support (SupportBatch5.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok22 (by rfl) (by rfl))⟩,
  ⟨1690, .positive (stress1Chunk_sound StressBatch0.ok11 1690 (by decide))⟩,
  ⟨1691, .support (SupportBatch5.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok22 (by rfl) (by rfl))⟩,
  ⟨1692, .support (SupportBatch5.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok22 (by rfl) (by rfl))⟩,
  ⟨1693, .support (SupportBatch5.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok23 (by rfl) (by rfl))⟩,
  ⟨1694, .support (SupportBatch5.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok23 (by rfl) (by rfl))⟩,
  ⟨1695, .support (SupportBatch5.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok23 (by rfl) (by rfl))⟩,
  ⟨1696, .support (SupportBatch5.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok23 (by rfl) (by rfl))⟩,
  ⟨1697, .support (SupportBatch5.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok24 (by rfl) (by rfl))⟩,
  ⟨1698, .support (SupportBatch5.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok24 (by rfl) (by rfl))⟩,
  ⟨1699, .support (SupportBatch5.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok24 (by rfl) (by rfl))⟩,
  ⟨1700, .support (SupportBatch5.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok24 (by rfl) (by rfl))⟩,
  ⟨1701, .positive (stress1Chunk_sound StressBatch0.ok11 1701 (by decide))⟩,
  ⟨1702, .positive (stress1Chunk_sound StressBatch0.ok11 1702 (by decide))⟩,
  ⟨1703, .support (SupportBatch5.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok25 (by rfl) (by rfl))⟩,
  ⟨1704, .positive (stress1Chunk_sound StressBatch0.ok11 1704 (by decide))⟩,
  ⟨1705, .support (SupportBatch5.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok25 (by rfl) (by rfl))⟩,
  ⟨1706, .support (SupportBatch5.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok25 (by rfl) (by rfl))⟩,
  ⟨1707, .support (SupportBatch5.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok25 (by rfl) (by rfl))⟩,
  ⟨1708, .support (SupportBatch5.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok26 (by rfl) (by rfl))⟩,
  ⟨1709, .support (SupportBatch5.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok26 (by rfl) (by rfl))⟩,
  ⟨1710, .support (SupportBatch5.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok26 (by rfl) (by rfl))⟩,
  ⟨1711, .support (SupportBatch5.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok26 (by rfl) (by rfl))⟩,
  ⟨1712, .support (SupportBatch5.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok27 (by rfl) (by rfl))⟩,
  ⟨1713, .support (SupportBatch5.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok27 (by rfl) (by rfl))⟩,
  ⟨1714, .support (SupportBatch5.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok27 (by rfl) (by rfl))⟩,
  ⟨1715, .support (SupportBatch5.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok27 (by rfl) (by rfl))⟩,
  ⟨1716, .positive (stress1Chunk_sound StressBatch0.ok11 1716 (by decide))⟩,
  ⟨1717, .support (SupportBatch5.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok28 (by rfl) (by rfl))⟩,
  ⟨1718, .support (SupportBatch5.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok28 (by rfl) (by rfl))⟩,
  ⟨1719, .support (SupportBatch5.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok28 (by rfl) (by rfl))⟩,
  ⟨1720, .support (SupportBatch5.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok28 (by rfl) (by rfl))⟩,
  ⟨1721, .support (SupportBatch5.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok29 (by rfl) (by rfl))⟩,
  ⟨1722, .support (SupportBatch5.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok29 (by rfl) (by rfl))⟩,
  ⟨1723, .support (SupportBatch5.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok29 (by rfl) (by rfl))⟩,
  ⟨1724, .positive (stress1Chunk_sound StressBatch0.ok11 1724 (by decide))⟩,
  ⟨1725, .positive (stress1Chunk_sound StressBatch0.ok11 1725 (by decide))⟩,
  ⟨1726, .support (SupportBatch5.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok29 (by rfl) (by rfl))⟩,
  ⟨1727, .support (SupportBatch5.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok30 (by rfl) (by rfl))⟩,
  ⟨1728, .support (SupportBatch5.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok30 (by rfl) (by rfl))⟩,
  ⟨1729, .positive (stress1Chunk_sound StressBatch0.ok11 1729 (by decide))⟩,
  ⟨1730, .support (SupportBatch5.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok30 (by rfl) (by rfl))⟩,
  ⟨1731, .positive (stress1Chunk_sound StressBatch0.ok11 1731 (by decide))⟩,
  ⟨1732, .support (SupportBatch5.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok30 (by rfl) (by rfl))⟩,
  ⟨1733, .positive (stress1Chunk_sound StressBatch0.ok11 1733 (by decide))⟩,
  ⟨1734, .positive (stress1Chunk_sound StressBatch0.ok11 1734 (by decide))⟩,
  ⟨1735, .positive (stress1Chunk_sound StressBatch0.ok11 1735 (by decide))⟩,
  ⟨1736, .support (SupportBatch5.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok31 (by rfl) (by rfl))⟩,
  ⟨1737, .positive (stress1Chunk_sound StressBatch0.ok12 1737 (by decide))⟩,
  ⟨1738, .support (SupportBatch5.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok31 (by rfl) (by rfl))⟩,
  ⟨1739, .support (SupportBatch5.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok31 (by rfl) (by rfl))⟩,
  ⟨1740, .support (SupportBatch5.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok31 (by rfl) (by rfl))⟩,
  ⟨1741, .support (SupportBatch5.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok32 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block19.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block19.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes19
