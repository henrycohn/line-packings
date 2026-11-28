module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block20
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch5

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes20
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨1742, .positive (stress1Chunk_sound StressBatch0.ok12 1742 (by decide))⟩,
  ⟨1743, .positive (stress1Chunk_sound StressBatch0.ok12 1743 (by decide))⟩,
  ⟨1744, .support (SupportBatch5.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok32 (by rfl) (by rfl))⟩,
  ⟨1745, .positive (stress1Chunk_sound StressBatch0.ok12 1745 (by decide))⟩,
  ⟨1746, .support (SupportBatch5.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok32 (by rfl) (by rfl))⟩,
  ⟨1747, .support (SupportBatch5.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok32 (by rfl) (by rfl))⟩,
  ⟨1748, .support (SupportBatch5.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok33 (by rfl) (by rfl))⟩,
  ⟨1749, .support (SupportBatch5.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok33 (by rfl) (by rfl))⟩,
  ⟨1750, .support (SupportBatch5.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok33 (by rfl) (by rfl))⟩,
  ⟨1751, .positive (stress1Chunk_sound StressBatch0.ok12 1751 (by decide))⟩,
  ⟨1752, .positive (stress1Chunk_sound StressBatch0.ok12 1752 (by decide))⟩,
  ⟨1753, .support (SupportBatch5.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok33 (by rfl) (by rfl))⟩,
  ⟨1755, .positive (stress1Chunk_sound StressBatch0.ok12 1755 (by decide))⟩,
  ⟨1756, .positive (stress1Chunk_sound StressBatch0.ok12 1756 (by decide))⟩,
  ⟨1757, .positive (stress1Chunk_sound StressBatch0.ok12 1757 (by decide))⟩,
  ⟨1758, .support (SupportBatch5.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok34 (by rfl) (by rfl))⟩,
  ⟨1759, .support (SupportBatch5.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok34 (by rfl) (by rfl))⟩,
  ⟨1760, .support (SupportBatch5.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok34 (by rfl) (by rfl))⟩,
  ⟨1761, .support (SupportBatch5.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok34 (by rfl) (by rfl))⟩,
  ⟨1762, .support (SupportBatch5.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok35 (by rfl) (by rfl))⟩,
  ⟨1763, .support (SupportBatch5.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok35 (by rfl) (by rfl))⟩,
  ⟨1764, .support (SupportBatch5.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok35 (by rfl) (by rfl))⟩,
  ⟨1765, .support (SupportBatch5.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok35 (by rfl) (by rfl))⟩,
  ⟨1766, .support (SupportBatch5.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok36 (by rfl) (by rfl))⟩,
  ⟨1767, .support (SupportBatch5.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok36 (by rfl) (by rfl))⟩,
  ⟨1768, .support (SupportBatch5.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok36 (by rfl) (by rfl))⟩,
  ⟨1769, .support (SupportBatch5.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok36 (by rfl) (by rfl))⟩,
  ⟨1770, .positive (stress1Chunk_sound StressBatch0.ok12 1770 (by decide))⟩,
  ⟨1771, .support (SupportBatch5.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok37 (by rfl) (by rfl))⟩,
  ⟨1772, .support (SupportBatch5.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok37 (by rfl) (by rfl))⟩,
  ⟨1773, .positive (stress1Chunk_sound StressBatch0.ok12 1773 (by decide))⟩,
  ⟨1774, .positive (stress1Chunk_sound StressBatch0.ok12 1774 (by decide))⟩,
  ⟨1775, .positive (stress1Chunk_sound StressBatch0.ok12 1775 (by decide))⟩,
  ⟨1776, .support (SupportBatch5.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok37 (by rfl) (by rfl))⟩,
  ⟨1777, .positive (stress1Chunk_sound StressBatch0.ok12 1777 (by decide))⟩,
  ⟨1778, .support (SupportBatch5.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok37 (by rfl) (by rfl))⟩,
  ⟨1779, .support (SupportBatch5.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok38 (by rfl) (by rfl))⟩,
  ⟨1780, .positive (stress1Chunk_sound StressBatch0.ok12 1780 (by decide))⟩,
  ⟨1781, .support (SupportBatch5.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok38 (by rfl) (by rfl))⟩,
  ⟨1782, .positive (stress1Chunk_sound StressBatch0.ok12 1782 (by decide))⟩,
  ⟨1783, .positive (stress1Chunk_sound StressBatch0.ok12 1783 (by decide))⟩,
  ⟨1784, .positive (stress1Chunk_sound StressBatch0.ok12 1784 (by decide))⟩,
  ⟨1785, .positive (stress1Chunk_sound StressBatch0.ok12 1785 (by decide))⟩,
  ⟨1786, .support (SupportBatch5.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok38 (by rfl) (by rfl))⟩,
  ⟨1787, .positive (stress1Chunk_sound StressBatch0.ok12 1787 (by decide))⟩,
  ⟨1788, .support (SupportBatch5.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok38 (by rfl) (by rfl))⟩,
  ⟨1789, .support (SupportBatch5.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok39 (by rfl) (by rfl))⟩,
  ⟨1791, .support (SupportBatch5.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok39 (by rfl) (by rfl))⟩,
  ⟨1793, .support (SupportBatch5.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok39 (by rfl) (by rfl))⟩,
  ⟨1794, .support (SupportBatch5.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok39 (by rfl) (by rfl))⟩,
  ⟨1795, .support (SupportBatch5.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok40 (by rfl) (by rfl))⟩,
  ⟨1796, .support (SupportBatch5.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok40 (by rfl) (by rfl))⟩,
  ⟨1797, .support (SupportBatch5.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok40 (by rfl) (by rfl))⟩,
  ⟨1798, .support (SupportBatch5.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok40 (by rfl) (by rfl))⟩,
  ⟨1799, .support (SupportBatch5.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok41 (by rfl) (by rfl))⟩,
  ⟨1800, .support (SupportBatch5.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok41 (by rfl) (by rfl))⟩,
  ⟨1801, .support (SupportBatch5.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok41 (by rfl) (by rfl))⟩,
  ⟨1802, .support (SupportBatch5.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok41 (by rfl) (by rfl))⟩,
  ⟨1803, .support (SupportBatch5.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok42 (by rfl) (by rfl))⟩,
  ⟨1804, .support (SupportBatch5.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok42 (by rfl) (by rfl))⟩,
  ⟨1805, .support (SupportBatch5.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok42 (by rfl) (by rfl))⟩,
  ⟨1806, .support (SupportBatch5.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok42 (by rfl) (by rfl))⟩,
  ⟨1807, .support (SupportBatch5.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok43 (by rfl) (by rfl))⟩,
  ⟨1808, .support (SupportBatch5.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok43 (by rfl) (by rfl))⟩,
  ⟨1809, .support (SupportBatch5.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok43 (by rfl) (by rfl))⟩,
  ⟨1810, .support (SupportBatch5.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok43 (by rfl) (by rfl))⟩,
  ⟨1811, .support (SupportBatch5.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok44 (by rfl) (by rfl))⟩,
  ⟨1812, .support (SupportBatch5.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok44 (by rfl) (by rfl))⟩,
  ⟨1813, .support (SupportBatch5.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok44 (by rfl) (by rfl))⟩,
  ⟨1814, .support (SupportBatch5.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok44 (by rfl) (by rfl))⟩,
  ⟨1815, .support (SupportBatch5.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok45 (by rfl) (by rfl))⟩,
  ⟨1816, .support (SupportBatch5.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok45 (by rfl) (by rfl))⟩,
  ⟨1817, .support (SupportBatch5.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok45 (by rfl) (by rfl))⟩,
  ⟨1818, .support (SupportBatch5.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok45 (by rfl) (by rfl))⟩,
  ⟨1819, .support (SupportBatch5.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok46 (by rfl) (by rfl))⟩,
  ⟨1820, .support (SupportBatch5.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok46 (by rfl) (by rfl))⟩,
  ⟨1821, .support (SupportBatch5.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok46 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block20.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block20.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes20
